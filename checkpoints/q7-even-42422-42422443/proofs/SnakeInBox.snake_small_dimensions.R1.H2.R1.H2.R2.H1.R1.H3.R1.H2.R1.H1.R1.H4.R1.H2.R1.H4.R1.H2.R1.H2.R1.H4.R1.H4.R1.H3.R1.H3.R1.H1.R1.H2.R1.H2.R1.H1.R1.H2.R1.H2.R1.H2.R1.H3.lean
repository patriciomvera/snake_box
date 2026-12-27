import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30372 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 1144039658134208556) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 15235072038) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194319) (lf 127554087092256) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 138550947823621) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 8855364999165921312826) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038389123694614) (lf 6493974566855176880140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 114361960628286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1144040758250029158) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 9371954909019137376334) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 882783598598979598) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 6241624077) (lf 1080981568917209174) (lf 6241624077) (lf 6241624077)) (node (lf 1026930679425286276) (lf 1022420478901846028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 104463671476246) (lf 136905372803303) (lf 136905372803303)) (lf 3342673))) (node (node (node (lf 1335443) (lf 16912728199) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 8486340039101441851438) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434573) (lf 1022435875286089788) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 120957419880486) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961448974183116652550) (lf 1035941173053407310) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 8855464078357723643962) (lf 1466515) (lf 1466515)) (node (lf 8120901719) (lf 101164465455116) (lf 8120901719) (lf 8120901719)) (node (lf 13872496542763149099064) (lf 13288325190) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410071) (lf 139654889250942) (lf 3825410071) (lf 3825410071)) (node (lf 2072765) (lf 1135032464785047638) (lf 2072765) (lf 2072765)) (node (lf 843875) (lf 6936696429023057936404) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 855771900802187414) (lf 1117019162029260902) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023109831) (lf 15234875406) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579047833768) (lf 8117414153830718210074) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375457))) (node (node (node (lf 1171591) (lf 136348368306220) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 1135024765519183918) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898670224) (lf 15235416144) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 104465953177656) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 16443023509) (lf 138552290164812) (lf 16443023509) (lf 16443023509)) (node (lf 1117012018962432152) (lf 8560172032700990390284) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 139104597410012)) (node (node (lf 14563942553) (lf 927837191353778222) (lf 14563942553) (lf 14563942553)) (node (lf 1144019321196232862) (lf 1135033564967780448) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003056068993060733092) (lf 846758100114833428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178801)) (node (node (lf 2617548835) (lf 1035930175722176556) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1022405086678351898) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 8117315077937450762272) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 1187973) (lf 138550142418951) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 9372026949020989390894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973254165) (lf 78074720927756) (lf 5973254165) (lf 5973254165)) (node (lf 991349) (lf 108864268189756) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 1117018060839911524) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1117018059967332428) (lf 1515577) (lf 1515577)) (node (lf 16913268957) (lf 7674566188674247294990) (lf 16913268957) (lf 16913268957)) (lf 3162371)) (node (node (lf 6241394715) (lf 138550948642874) (lf 6241394715) (lf 6241394715)) (node (lf 103366442483872) (lf 1135039062928654438) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870067985174806694) (lf 84672461881366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 15369314469) (lf 1008923970718318636) (lf 15369314469) (lf 15369314469)) (node (lf 1695947) (lf 1044959918857977888) (lf 1695947) (lf 1695947)) (node (lf 16175177957) (lf 8117423164328507850784) (lf 16175177957) (lf 16175177957)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912539653) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144040757645852716) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 1022435874480783408) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 103365099356196) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 1144016568994218042) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 8412679170193105797178) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 8117288045344570212364) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 12751454270) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 138554572316784) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 9371981930616901648462) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944727638820388896) (lf 118756785979406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162391)) (node (node (lf 88521357615255) (lf 1026943870946803808) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687899719) (lf 1022431474018287628) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 120956346138646) (lf 136904835915945) (lf 136904835915945)) (lf 3473749))) (node (node (node (lf 106501) (lf 113258757996588) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9371783754641110941742) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 990896378270679102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 7231970450385677025328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124972175) (lf 1117005966346223694) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416606373) (lf 8855473085556978401338) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769417) (lf 7969840193544191967244) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238745) (lf 13959413840) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972893717) (lf 10603823148) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 1135033564296691798) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 720657310548230164) (lf 1859779) (lf 1859779)) (lf 3326245)) (node (node (lf 1318945) (lf 1144046257351671920) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 846758100450377748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 8117423161029972967450) (lf 1007725) (lf 1007725)) (lf 3375461))) (node (node (node (lf 139271) (lf 139646903238700) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 9150593962542034059310) (lf 33538124849165) (lf 33538124849165)) (node (lf 712787) (lf 14496325720) (lf 712787) (lf 712787)) (node (lf 2007267) (lf 120958627840056) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 138552827486294) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476094877844) (lf 1035945568885194828) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14832722075) (lf 8560262104693537964044) (lf 14832722075) (lf 14832722075)) (lf 1139544861982818492)) (node (node (lf 3959644179) (lf 1080959578684653614) (lf 3959644179) (lf 3959644179)) (node (lf 12819308721) (lf 9372026976508780085344) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798918) (lf 8117423157731438084116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 12013838499) (lf 1144016568389681196) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1022408385615937568) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 7969786161343779700768) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 1253521) (lf 963872583899070522) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 927843783054819386) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262711205908) (lf 7010429357724455305228) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2040053) (lf 8117540273311982485564) (lf 2040053) (lf 2040053))) (node (node (lf 7674638256168252850316) (lf 138553767026788) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515689) (lf 1117019159478976588) (lf 1515689) (lf 1515689)) (node (lf 69825364418639) (lf 91268994875406) (lf 69825364418639) (lf 69825364418639)) (lf 3449251)) (node (node (lf 4093861901) (lf 136350046027852) (lf 4093861901) (lf 4093861901)) (node (lf 13624713411) (lf 1144052859253276774) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 7674566193072293806102) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 6912598055) (lf 138552827101228) (lf 6912598055) (lf 6912598055)) (node (lf 51132727140421) (lf 1022413883442593828) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 7305793446681575456800) (lf 7584211047) (lf 7584211047)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 123155906617440) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 138555109081132) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967695) (lf 1022435875017654328) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 101166210285606) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 16912056325) (lf 1155085) (lf 1155085)) (node (lf 132503030849681) (lf 1135024766324490298) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108004270019068102) (lf 90169349013516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 936856480941473860) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1144046255808168048) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295844155546) (lf 1135043459364618318) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622460577) (lf 5903633724897170210836) (lf 123709622460577) (lf 123709622460577)) (lf 3293463)) (node (node (lf 105014166282391) (lf 138553498779744) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821732469624815622) (lf 15234859020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 8117288053041151606810) (lf 136904835899593) (lf 136904835899593)) (lf 3473751))) (node (node (node (lf 1155205) (lf 123154362794028) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 138550142664750) (lf 3959775243) (lf 3959775243)) (node (lf 132506252353743) (lf 13154148420) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 108863462883376) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113811198697611) (lf 1144027564110495822) (lf 113811198697611) (lf 113811198697611)) (node (lf 12013838485) (lf 9150666026733141884986) (lf 12013838485) (lf 12013838485)) (node (lf 123709622509721) (lf 103363488743436) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521933528) (lf 14496284760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893333) (lf 125354929586220) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 91269397528596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941)) (node (node (lf 123705863954585) (lf 837765192095219756) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436416071) (lf 1022418280549646358) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 8560262112390119358490) (lf 909387) (lf 909387)) (lf 3506533))) (node (node (node (lf 335889) (lf 963865986829303854) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 9150611976940543574062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 127558583386206) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7674701321951836094524) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1080987063388209157) (lf 5436088337) (lf 5436088337)) (node (lf 3825623063) (lf 1144031961552699468) (lf 3825623063) (lf 3825623063)) (node (lf 120960373571738) (lf 9396011020) (lf 120960373571738) (lf 120960373571738)) (lf 14093884496544902398014)) (node (node (lf 10671579275) (lf 102265185206330) (lf 10671579275) (lf 10671579275)) (node (lf 12685090977) (lf 1135033565236215908) (lf 12685090977) (lf 12685090977)) (node (lf 135805324288199) (lf 8560172037099036901396) (lf 135805324288199) (lf 135805324288199)) (lf 3309881)) (node (node (lf 8338730055520019054755) (lf 136347495530540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1022420480244023328) (lf 14564335817) (lf 14564335817)) (node (lf 1071986468854513834) (lf 101165807632416) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3457393))) (node (node (node (lf 1646745) (lf 1008908580172857402) (lf 1646745) (lf 1646745)) (node (lf 131403384938639) (lf 1035930175722324026) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775721031) (lf 81373255860236) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 990895278423507004) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1080990363332509798) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 138554572144716) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 7674674275065304383502) (lf 53332690051153) (lf 53332690051153)) (lf 3178761)) (node (node (lf 4093911061) (lf 1008919576832639054) (lf 4093911061) (lf 4093911061)) (node (lf 8338874188302428700867) (lf 1144052860461236344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 91269531746326) (lf 66527500738633) (lf 66527500738633)) (lf 3440973)) (node (node (lf 127005338427555) (lf 1080987063388209196) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947140) (lf 1044959919126413348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 108862389141536) (lf 8523735143) (lf 8523735143)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 131951999639664) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 7600896323561772761134) (lf 15637749927) (lf 15637749927)) (node (lf 1071971074416623758) (lf 1022424880169648188) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992432) (lf 855775194974240806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174300680324) (lf 139646433067015) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9150593969139103825978) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 7674638245168773726220) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466164312) (lf 127556503011396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963857191877664902) (lf 1144050653720461432) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124077) (lf 8855446079352376918102) (lf 4094124077) (lf 4094124077)) (node (lf 123709823778976) (lf 6936669407425293664276) (lf 123709823778976) (lf 123709823778976)) (lf 3178785)) (node (node (lf 105014032031887) (lf 1117018062517633124) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 1022420479036063758) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 96767358402586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342681))) (node (node (node (lf 122887) (lf 131948911886341) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 8486430111093989425198) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 15235334214) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 11811930160) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 1026938371845161046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416491669) (lf 9372062984415078187066) (lf 12416491669) (lf 12416491669)) (node (lf 136904298930329) (lf 855760901323079692) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121530463204868280) (lf 15570108510) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805780629) (lf 16912728108) (lf 10805780629) (lf 10805780629)) (node (lf 105015911243935) (lf 8855464099248444571744) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132901) (lf 101165002326036) (lf 130307766132901) (lf 130307766132901)) (lf 3359023)) (node (node (lf 15100813465) (lf 1116988373152940076) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 1022435872735952918) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 10335535130) (lf 614443) (lf 614443)) (lf 3457383))) (node (node (node (lf 1187975) (lf 1116988373152940039) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1135033561612337198) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973368901) (lf 6124958620587021942796) (lf 5973368901) (lf 5973368901)) (node (lf 1728691) (lf 7674728343549600366652) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 1117015860944044039) (lf 11879456911) (lf 11879456911)) (node (lf 4228177943) (lf 1117015860944044108) (lf 4228177943) (lf 4228177943)) (node (lf 794717) (lf 7305586271203111387150) (lf 794717) (lf 794717)) (lf 140204243271870)) (node (node (lf 837756402512576650) (lf 1026922980225876026) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 104466222612656) (lf 1135043460841013348) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076870068535266394310) (lf 990873288190951444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 1026933971449659436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1022431475360464928) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 846764697184600096) (lf 7584194605) (lf 7584194605)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 1080966174076698682) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 1144016568389828666) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641372183) (lf 6936669403027247153164) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 8117450202418946539582) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 138553900974085) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 8855401038958056620110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332689952801) (lf 103363622961166) (lf 53332689952801) (lf 53332689952801)) (lf 3293449)) (node (node (lf 6241624097) (lf 138552290820174) (lf 6241624097) (lf 6241624097)) (node (lf 6778626117) (lf 1022401787203895308) (lf 6778626117) (lf 6778626117)) (node (lf 132506789404901) (lf 7674692293861860409366) (lf 132506789404901) (lf 132506789404901)) (lf 3490127)) (node (node (lf 1035923583082487942) (lf 1035953265466703916) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114897932) (lf 1022425978204897318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 118757993938976) (lf 8523735087) (lf 8523735087)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 1080990361923141676) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 1022421580829409328) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 91270471270436) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 138550948438074) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 1135020368277913658) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441748167) (lf 6936696424625011425292) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 8560262132181328658494) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 1117024657909678192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 1135032464248176718) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 107761669537806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303)) (node (node (lf 10478164998020239933452) (lf 1117010365936238678) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 125357547602052) (lf 1022421578413490188) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404873) (lf 108861718052886) (lf 132506789404873) (lf 132506789404873)) (lf 3375445))) (node (node (node (lf 1597587) (lf 95666437472300) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 8855274920576303972398) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192783) (lf 12617277500) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 11140841510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593089371192508422) (lf 1080977169192976462) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 7010609501709550452748) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 118761215164496) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893719) (lf 139654889267326) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 9371972927815693402198) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 7010483405318030360596) (lf 811043) (lf 811043)) (lf 3195173)) (node (node (lf 855771900802187406) (lf 138553901432934) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7896134315035445444742) (lf 1022401787740766228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 846761398649716762) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440993))) (node (node (node (lf 1237127) (lf 16911794181) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9371909855430677545006) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 1022438076188426328) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 891813887597920312) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 1117010363385823239) (lf 2214731791) (lf 2214731791)) (node (lf 846777896962130068) (lf 1144027563506122828) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9150593986187843141784) (lf 107761535320076) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 139104597409980)) (node (node (lf 14564139161) (lf 963865988372807726) (lf 14564139161) (lf 14564139161)) (node (lf 12819341497) (lf 9371981940512506298464) (lf 12819341497) (lf 12819341497)) (node (lf 9003074083391570215076) (lf 103364025614356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873)) (node (node (lf 2885984291) (lf 1080966172666970156) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 846761398985261082) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 91270202834976) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 1253509) (lf 138550143148078) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 1135043457217134638) (lf 97318524510375) (lf 97318524510375)) (node (lf 6241689621) (lf 5682263784414951669772) (lf 6241689621) (lf 6241689621)) (node (lf 958565) (lf 7969930291925018607676) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 1117018059967332359) (lf 11879587985) (lf 11879587985)) (node (lf 8120639529) (lf 138553766740044) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001999) (lf 87970459942926) (lf 53332690001999) (lf 53332690001999)) (lf 3195139)) (node (node (lf 1812111373) (lf 1144016570537721914) (lf 1812111373) (lf 1812111373)) (node (lf 1597507) (lf 9372026979807314968678) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 6125039690877872898070) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 1026913085091496068) (lf 1026938369496236076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 10738229280) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 855771896439357472) (lf 16980517101) (lf 16980517101)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 102265185689658) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 1117024657037197356) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 15235153968) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 6936768496512700645414) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476885643) (lf 125353251864652) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849705) (lf 8486466146488078221370) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415255) (lf 720652912501719052) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 127556100358206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 138554572144647) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9150666037728258162766) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961617) (lf 120955809267726) (lf 123709890961617) (lf 123709890961617)) (lf 3211543)) (node (node (lf 88521357615247) (lf 1035951070201561184) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 124803965763596) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 10067099670) (lf 136905372803301) (lf 136905372803301)) (lf 3490133))) (node (node (node (lf 172037) (lf 123151745122309) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 927837185985052718) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461164236816) (lf 104460249186366) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 103365904662576) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198713999) (lf 138552290164741) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416606357) (lf 9150620990736868098106) (lf 12416606357) (lf 12416606357)) (node (lf 103972048137830297584074776) (lf 8117414146134136815628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238713) (lf 127557308317776) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825475609) (lf 113260301500460) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 9371981935014948159574) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 87970862596116) (lf 1859747) (lf 1859747)) (lf 3326247)) (node (node (lf 6509830169) (lf 138555109392504) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 124804502634516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 104463939911706) (lf 893003) (lf 893003)) (lf 3391845))) (node (node (node (lf 204807) (lf 139647037456428) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 1135030263077404718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 680003) (lf 15235481688) (lf 680003) (lf 680003)) (node (lf 2007251) (lf 12348801080) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 138552827502678) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675118133396) (lf 1080981565829988428) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14765670602) (lf 118756651761676) (lf 14765670602) (lf 14765670602)) (lf 2089087)) (node (node (lf 102815008776339) (lf 1116988375703683118) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308705) (lf 1135043460572577888) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798886) (lf 855765299369590804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871)) (node (node (lf 11476983971) (lf 117653516156972) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1022413883174158368) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 96767761055776) (lf 1859787) (lf 1859787)) (lf 3375473))) (node (node (node (lf 1384593) (lf 1008908577555300357) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 963872580610654266) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063285182484) (lf 7674512144379207122956) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16980549861) (lf 972880879913992252) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1144039658604183652) (lf 1204243) (lf 1204243)) (node (lf 1515673) (lf 138553900974156) (lf 1515673) (lf 1515673)) (node (lf 1576312652513853518) (lf 6936768483318561112078) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3514795)) (node (node (lf 6241345549) (lf 16912728140) (lf 6241345549) (lf 6241345549)) (node (lf 14161584323) (lf 1135043461646319728) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 87970996813846) (lf 62129454243881) (lf 62129454243881)) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 1144031961552699436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1022420480512458788) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7674728328156437577760) (lf 8523751535) (lf 8523751535)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 125354929872996) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1144050653250650156) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074416656582) (lf 15235219512) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1974385) (lf 103365233573926) (lf 1974385) (lf 1974385))) (node (node (lf 3020005387) (lf 16912523340) (lf 3020005387) (lf 3020005387)) (node (lf 16174686377) (lf 8412724206189379584058) (lf 16174686377) (lf 16174686377)) (node (lf 972895731106496662) (lf 7010510422517748121612) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050661371723990) (lf 114362363281476) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 711652314142883974) (lf 138555109081093) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846779546229620890) (lf 9372062995410194464846) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709823844560) (lf 6789077440436839301140) (lf 123709823844560) (lf 123709823844560)) (lf 3326231)) (node (node (lf 105014166282383) (lf 1144037461258649696) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217821735768226848774) (lf 1022405085873045518) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 720660609083113498) (lf 136904835899561) (lf 136904835899561)) (lf 3178841))) (node (node (node (lf 1220741) (lf 125353251864620) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1144009971320061998) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573265) (lf 15235317828) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 114361021104176) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 113811198828687) (lf 1008923970718318599) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685090981) (lf 1135039059975864378) (lf 12685090981) (lf 12685090981)) (node (lf 136903762043081) (lf 7305766414088694906892) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933496) (lf 127557845188696) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780631) (lf 126454441230380) (lf 10805780631) (lf 10805780631)) (node (lf 12819226783) (lf 1135043459901489238) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 96766955749396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 10805829777) (lf 1008901980485435436) (lf 10805829777) (lf 10805829777)) (node (lf 5973286983) (lf 1022420479572934678) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 118757591285786) (lf 909355) (lf 909355)) (lf 3359079))) (node (node (node (lf 598033) (lf 1035923578652311557) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1135032462100693038) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1859678) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969849227131725791292) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1080987064797626464) (lf 5436219409) (lf 5436219409)) (node (lf 4228325415) (lf 1026943867054456908) (lf 4228325415) (lf 4228325415)) (node (lf 14094516378) (lf 127552744914956) (lf 14094516378) (lf 14094516378)) (lf 14093884496544365527102)) (node (node (lf 12550660251) (lf 927843788423544890) (lf 12550660251) (lf 12550660251)) (node (lf 12685025441) (lf 9371981942711529554020) (lf 12685025441) (lf 12685025441)) (node (lf 135805324288167) (lf 107762072190996) (lf 135805324288167) (lf 135805324288167)) (lf 3359035)) (node (node (lf 1351717) (lf 16912056364) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022421579755667488) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 7010609512704666730528) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1646761) (lf 1026922978548154426) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 1080966172667117626) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 82472767504396) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 120958896275516) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 1144046255204073548) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 101164599672846) (lf 53332690051105) (lf 53332690051105)) (lf 3211529)) (node (node (lf 6241394709) (lf 1026933975342153806) (lf 6241394709) (lf 6241394709)) (node (lf 1613893) (lf 1022395190134030348) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 96767089967126) (lf 66527500738601) (lf 66527500738601)) (lf 3457357)) (node (node (lf 783718705347707014) (lf 1117015860944044076) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344237589254090412032012) (lf 15235055652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 936836689732173856) (lf 7449927759) (lf 7449927759)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 136350046150776) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 1071970524325265550) (lf 1022425979681292348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225344864161882050265136) (lf 104464745218086) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9463480452) (lf 139647037456460) (lf 9463480452) (lf 9463480452)) (node (lf 483379) (lf 1135030263882711098) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 96766418878476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164280) (lf 114362497499206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963857191810515078) (lf 1144050653250650119) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548475) (lf 1135030265761759318) (lf 1548475) (lf 1548475)) (node (lf 123709555343520) (lf 84672327663636) (lf 123709555343520) (lf 123709555343520)) (lf 3211553)) (node (node (lf 105014031999119) (lf 138553767215204) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151171) (lf 1022425976594284558) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579048063144) (lf 101165404979226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244383))) (node (node (node (lf 188423) (lf 131950321729580) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 9150512897748741242926) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898670280) (lf 1022435876628267088) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974947) (lf 127555160834096) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581174406) (lf 1035945568885194757) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16443187365) (lf 1144052856300486714) (lf 16443187365) (lf 16443187365)) (node (lf 1117015867454570696) (lf 8560145011103226118156) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1040507)) (node (node (lf 12416393365) (lf 139648580960300) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 1135032465456136288) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 7010609506107596963860) (lf 128108474179749) (lf 128108474179749)) (lf 3440943)) (node (node (lf 15100813457) (lf 138550142418988) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 1022438071759241238) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 127553684439066) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))) (node (node (node (lf 1253511) (lf 1116988374160179246) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 9371981913024715604014) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973368853) (lf 6493893502061884063756) (lf 5973368853) (lf 5973368853)) (node (lf 1108019663920054450) (lf 8560172059089269456956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940559) (lf 1035953265466703877) (lf 14026940559) (lf 14026940559)) (node (lf 11437512784544570687526) (lf 138553498271820) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510321741) (lf 82472901722126) (lf 6510321741) (lf 6510321741)) (lf 17114775742)) (node (node (lf 2214813717) (lf 1035930179480633402) (lf 2214813717) (lf 2214813717)) (node (lf 104466222612640) (lf 9372063007504822370404) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870068535266394278) (lf 120956211920916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491)) (node (node (lf 10773348921001831055364) (lf 1080977167783411756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5167996995) (lf 1022435873407041568) (lf 5167996995) (lf 5167996995)) (node (lf 7315693645) (lf 103364830920736) (lf 7315693645) (lf 7315693645)) (lf 3391859))) (node (node (node (lf 1812062219) (lf 1080966174210916410) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 8265069188806141919290) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 7010456379322219577356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 882809986878046270) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 138553901228134) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1135024767666667598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 104463134605326) (lf 53332555800657) (lf 53332555800657)) (lf 3326217)) (node (node (lf 4093812749) (lf 1144027565653999694) (lf 4093812749) (lf 4093812749)) (node (lf 97926681079912863791333380) (lf 1022407284762116108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 8117414151631694954518) (lf 136904835916005) (lf 136904835916005)) (lf 3178833)) (node (node (lf 1035923583015338118) (lf 1080989262411497516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1022435873809694758) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 990879885260718112) (lf 7449731119) (lf 7449731119)) (lf 3383707))))) (node (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1117019159478976556) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 1022424879364341808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 96768029491236) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 138550948454458) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 9371873833230728282170) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 7010483400919983849484) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 118760007204926) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 8855473096552094679118) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944728738600517664) (lf 108861181181966) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260687)) (node (node (lf 10478164998019837231116) (lf 138552827691094) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 125357748953220) (lf 882782501033508876) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789404841) (lf 114359276273686) (lf 132506789404841) (lf 132506789404841)) (lf 3391829))) (node (node (node (lf 1597603) (lf 102263507337260) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 9150422825756193669166) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 15235252284) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 127554489745446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81605370723237347941498886) (lf 1080977169327194190) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1135032462905999418) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 7231970430594467725324) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 990906273539784784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797333) (lf 95668115193900) (lf 2214797333) (lf 2214797333)) (node (lf 4228341807) (lf 8855473100950141190230) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 7674566191972782178324) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 855771900802154638) (lf 1117024659587399792) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486430125394151096454) (lf 1022405086275698708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 103364428267546) (lf 909421) (lf 909421)) (lf 3490145))) (node (node (node (lf 1368199) (lf 16912523308) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 8412724199592309817390) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898621072) (lf 124809066037336) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395718072385586) (lf 114361557975096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 1117010364392734806) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675520901284) (lf 1008923970718318668) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1117015867454455960) (lf 108861046964236) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 139104597278908)) (node (node (lf 7969822190145161576596) (lf 1008901984646594606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819341489) (lf 9150666047623862812768) (lf 12819341489) (lf 12819341489)) (node (lf 1892455) (lf 7305766418486741418004) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 11208532131) (lf 1116994970222805036) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 15234973722) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7231916398394055458848) (lf 1958115) (lf 1958115)) (lf 3506539))) (node (node (node (lf 1384581) (lf 1144009971790233646) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 9372062977818008420398) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308438262711205956) (lf 5903624713299868942348) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16980582645) (lf 936852082894962748) (lf 16980582645) (lf 16980582645))) (node (node (lf 14027071633) (lf 138553766739973) (lf 14027071633) (lf 14027071633)) (node (lf 8120639513) (lf 1144039658134208588) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 90169483231246) (lf 69825498701911) (lf 69825498701911)) (lf 3293443)) (node (node (lf 4093861909) (lf 117658348077132) (lf 4093861909) (lf 4093861909)) (node (lf 4765294659) (lf 1135043460975231078) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 6789122477532624715798) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 1368103) (lf 1080981565829988396) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 15235022880) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 8560145022098342395936) (lf 16980484325) (lf 16980484325)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 113260301967438) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 138554572144684) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 1022420481854636088) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 96768163708966) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 126450682920965) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 8855401027962940342330) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 87970325725196) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 138554572333168) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 1135039061318041678) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709890961569) (lf 9530228750) (lf 123709890961569) (lf 123709890961569)) (lf 3227927)) (node (node (lf 105014166282395) (lf 1080987066475348064) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 1044959917515800588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 127553416003606) (lf 132506789388489) (lf 132506789388489)) (lf 3359063))) (node (node (node (lf 303109) (lf 123154228576300) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 1008901980485681198) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573321) (lf 12751495230) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 104465416306736) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938911371) (lf 138552290615374) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685041829) (lf 1135033562417643578) (lf 12685041829) (lf 12685041829)) (node (lf 123709622509769) (lf 846753702068322316) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 990910671586295896) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5972959257) (lf 117658348077100) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 1297089471455625232) (lf 1144050655398183032) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 15234924564) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 108861986488346) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 335879) (lf 837765197128482862) (lf 335879) (lf 335879)) (node (lf 90673421184014633310388236) (lf 9371954891426951331886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 679955) (lf 14764761180) (lf 679955) (lf 679955)) (node (lf 2007219) (lf 127555697705016) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1026943867054456839) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675520786580) (lf 1117010363385823308) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14765670554) (lf 990868890144440332) (lf 14765670554) (lf 14765670554)) (lf 14093884496544902529118)) (node (node (lf 10671579283) (lf 138550143336494) (lf 10671579283) (lf 10671579283)) (node (lf 12819243169) (lf 9372063005305799114848) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563297027211302) (lf 8560145015501272629268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961)) (node (node (lf 12013854883) (lf 123151745384492) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1022418281220735008) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7010591498306157215776) (lf 1859755) (lf 1859755)) (lf 3408241))) (node (node (node (lf 1646737) (lf 1008908580038639674) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 1008908577555447866) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262711091220) (lf 8117234002149041668108) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2072821) (lf 8560262131081817030716) (lf 2072821) (lf 2072821))) (node (node (lf 1543675923) (lf 1144039658738401380) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 1144040757645852748) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 7674638246268285353998) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 6241624091) (lf 139648580960332) (lf 6241624091) (lf 6241624091)) (node (lf 13624729795) (lf 9372063014101892137072) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 7674593214670058078230) (lf 66527500754985) (lf 66527500754985)) (lf 3375437)) (node (node (lf 96218610196643) (lf 1026943867054456876) (lf 96218610196643) (lf 96218610196643)) (node (lf 51132727140365) (lf 1022421580024102948) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 107762877497376) (lf 7584211023) (lf 7584211023)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 126454441230341) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 139654889193516) (lf 11879653543) (lf 11879653543)) (node (lf 936862535504150670) (lf 855787289937690684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 7674701309857208188966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167751181) (lf 16912539724) (lf 5167751181) (lf 5167751181)) (node (lf 16174686353) (lf 8486511182484352008250) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068054) (lf 8117315066942334484492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2039929) (lf 120959433146436) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 138555109187704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855786745484361882) (lf 1144052857642664014) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013430876934635680) (lf 82473304375316) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473693)) (node (node (lf 87421577519247) (lf 1035953269224816740) (lf 87421577519247) (lf 87421577519247)) (node (lf 118210990497987) (lf 1022408384407977998) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803273) (lf 87971265249306) (lf 136905372803273) (lf 136905372803273)) (lf 3227993))) (node (node (node (lf 1351813) (lf 125353386082348) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 7896134300734210031662) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595473) (lf 1022435875957178438) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 118759067680816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6420178585566483398790) (lf 1008923973335646294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685090965) (lf 9372026955618059157562) (lf 12685090965) (lf 12685090965)) (node (lf 136903762043033) (lf 7674701295563557027852) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 14764720220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393367) (lf 131951999451180) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 1144052858179534934) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 7674674278363839266836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506477)) (node (node (lf 123705863954577) (lf 1026916379263352876) (lf 123705863954577) (lf 123705863954577)) (node (lf 7047028807) (lf 1022425977131155478) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 990876586725834778) (lf 811083) (lf 811083)) (lf 3408231))) (node (node (node (lf 79791760605869320014184452) (lf 1080959577006932014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 9371972905825460846638) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 15571116136) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 8117423179721670639676) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 1080987063388209159) (lf 9731956877) (lf 9731956877)) (node (lf 4228325399) (lf 1035951066443415628) (lf 4228325399) (lf 4228325399)) (node (lf 1810525) (lf 81373390077966) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 12550627475) (lf 963872585442574394) (lf 12550627475) (lf 12550627475)) (node (lf 12416589985) (lf 1135039062794436708) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 114359142055956) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)) (node (node (lf 55528357404707) (lf 139646433067052) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143177) (lf 1022424878290599968) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 7969840204539308245024) (lf 7584194661) (lf 7584194661)) (lf 3506545))) (node (node (node (lf 7379454317793767374980) (lf 1035930177802911802) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 1116994970222952506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 5903651734897633214476) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 12617236540) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1117019159478976517) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 138555109081164) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 7305757407988951777294) (lf 53332690018385) (lf 53332690018385)) (lf 3227913)) (node (node (lf 4093911053) (lf 1080977170870698062) (lf 4093911053) (lf 4093911053)) (node (lf 55530505150531) (lf 1022398488668962828) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642281) (lf 7674674279463350894614) (lf 66528037642281) (lf 66528037642281)) (lf 3490125)) (node (node (lf 8486285992611741450374) (lf 138553498271788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 1022418281623388198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 114359947362336) (lf 7449927727) (lf 7449927727)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 16912728069) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 8264979110216524578862) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 1022431477239513148) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 114360350015526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9664831620) (lf 963883579015348302) (lf 9664831620) (lf 9664831620)) (node (lf 1532083) (lf 9371954898024021098554) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 118760544075846) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 1144050653854679160) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 9371954913417183887446) (lf 16980091067) (lf 16980091067)) (node (lf 1013430876934635680) (lf 6493974571253223391252) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244321)) (node (node (lf 7010483411371519295630) (lf 1144039660281905252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486173379) (lf 1022431474152505358) (lf 127007486173379) (lf 127007486173379)) (node (lf 8855486620552901755048) (lf 7010609509406131847194) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277151))) (node (node (node (lf 319495) (lf 131948911886343) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 1135020367472607278) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 124808529166416) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974931) (lf 103366441533496) (lf 974931) (lf 974931))) (node (node (lf 7600842271574514024582) (lf 1035945571099918422) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443187349) (lf 1080977167783411788) (lf 16443187349) (lf 16443187349)) (node (lf 1008925627905540248) (lf 104463000387596) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1007675)) (node (node (lf 14563877013) (lf 837765198806204462) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866527) (lf 9371972933313251541088) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229124) (lf 7674692292762348781588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 1008894837821472912) (lf 1144009971319816236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973352521) (lf 124804636852246) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 6789149504627947126816) (lf 1958125) (lf 1958125)) (lf 3228009))) (node (node (node (lf 1384583) (lf 138550142418949) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 9150666020136072118318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241853509) (lf 7010402336126691033100) (lf 6241853509) (lf 6241853509)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 1035953267547095140) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544570687510) (lf 1144037459110920268) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761933) (lf 84671925010446) (lf 761933) (lf 761933)) (lf 17114710206)) (node (node (lf 2214813709) (lf 1080966175754420282) (lf 2214813709) (lf 2214813709)) (node (lf 104466222547104) (lf 1144052859119059044) (lf 104466222547104) (lf 104466222547104)) (node (lf 8781695141208057757862) (lf 9932881940) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522875)) (node (node (lf 11342749859) (lf 1117005965339246636) (lf 11342749859) (lf 11342749859)) (node (lf 5167996939) (lf 1022438072430329888) (lf 5167996939) (lf 5167996939)) (node (lf 7315693613) (lf 7305766425083811184672) (lf 7315693613) (lf 7315693613)) (lf 3424627))) (node (node (node (lf 9597722763) (lf 1116994971095728186) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8412643141396086767674) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 8117261023746805940236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 891817186132803646) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 138553901244518) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 8855446074954330406990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 7305793436785970806798) (lf 53332555800609) (lf 53332555800609)) (lf 3195149)) (node (node (lf 6241296397) (lf 1008923974879150166) (lf 6241296397) (lf 6241296397)) (node (lf 109964384813188) (lf 1022408384273760268) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608659657) (lf 103364159832086) (lf 128108608659657) (lf 128108608659657)) (lf 3244369)) (node (node (lf 1384489) (lf 1117018059967332396) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 124805710594086) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 120957017227296) (lf 16175194343) (lf 16175194343)) (lf 3408255))))) (node (node (node (node (node (lf 548899) (lf 136348368306183) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 138553900974124) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465358) (lf 1022431476434206768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 7231970443788607258660) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 1144016568860000314) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 8265105217603160948794) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 7674566187574735667212) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 120959030493246) (lf 17114800375) (lf 17114800375))) (node (node (lf 204821) (lf 138554572144645) (lf 204821) (lf 204821)) (node (lf 103916399648923) (lf 1135033563759820878) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 114358739402766) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326223)) (node (node (lf 10478164998020239884300) (lf 1144031963700510806) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 118757322850326) (lf 136904835915977) (lf 136904835915977)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 8926101548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1135009372356165678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553310987325458780586000) (lf 972881979761164350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856689) (lf 101166881374256) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96217938927759) (lf 1117005965339246599) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685090995) (lf 9371972912422530613306) (lf 12685090995) (lf 12685090995)) (node (lf 8120901705) (lf 7674692288364302270476) (lf 8120901705) (lf 8120901705)) (node (lf 136905775325369) (lf 120960238452816) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410069) (lf 102265185058860) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 9150621006130030886998) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 8117288049742616723476) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 855771350710796430) (lf 138554572521584) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 1022413882368851988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 7674701303260138422298) (lf 893027) (lf 893027)) (lf 3514795))) (node (node (node (lf 1630343) (lf 16912539692) (lf 1630343) (lf 1630343)) (node (lf 59927477755949) (lf 8855446057362144362542) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728595) (lf 1044959922616074328) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 118759604551736) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 138552827101189) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675520901268) (lf 1026938369496236108) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14832787611) (lf 114358605185036) (lf 14832787611) (lf 14832787611)) (lf 139104060407996)) (node (node (lf 1269787) (lf 1035923582410866734) (lf 1269787) (lf 1269787)) (node (lf 12819341473) (lf 1135039062526001248) (lf 12819341473) (lf 12819341473)) (node (lf 57731273252903) (lf 7674701299961603538964) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 11476967587) (lf 138550947823660) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1022407286104293408) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7674638256163890004000) (lf 1958091) (lf 1958091)) (lf 3539307))) (node (node (node (lf 1646725) (lf 927843786880041018) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1144052855495180334) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544200349672228290580) (lf 6936642381429482881036) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16712114405) (lf 114361826410556) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027202705) (lf 138553767010404) (lf 14027202705) (lf 14027202705)) (node (lf 1405189058262794264) (lf 1080990361923141708) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825498701903) (lf 6936723447322287325198) (lf 69825498701903) (lf 69825498701903)) (lf 3416479)) (node (node (lf 6241345557) (lf 131951999451212) (lf 6241345557) (lf 6241345557)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7010483406417541988374) (lf 66527500755045) (lf 66527500755045)) (lf 3227975)) (node (node (lf 3154436131) (lf 1117010363385823276) (lf 3154436131) (lf 3154436131)) (node (lf 1663115) (lf 1022408385884373028) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 104464342564896) (lf 1957999) (lf 1957999)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 117658348478550) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 1144046255204073516) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 1022421581366280248) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 7674674288259443916838) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 136348368306252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 9150548933142830039098) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 7231862344203410636812) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 891820484667686980) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 1144046255673950320) (lf 118208171548823) (lf 118208171548823)) (node (lf 855787295844221082) (lf 9372026966613175435342) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890896033) (lf 127552879132686) (lf 123709890896033) (lf 123709890896033)) (lf 3277079)) (node (node (lf 88521357582479) (lf 1117015863494377568) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 9396051980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 6936696432321592819738) (lf 132506789388457) (lf 132506789388457)) (lf 3424599))) (node (node (node (lf 565253) (lf 123151745122311) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1116988373153185838) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595529) (lf 15235268670) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 107763951239216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113810124955787) (lf 138552290631758) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685041813) (lf 9371981919621785370682) (lf 12685041813) (lf 12685041813)) (node (lf 136904298930391) (lf 8560136003903971360780) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 120960775323736) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5973155865) (lf 123155906297900) (lf 5973155865) (lf 5973155865)) (node (lf 12819325087) (lf 1135039061854912598) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 8117315071340380995604) (lf 57731139018789) (lf 57731139018789)) (lf 3391789)) (node (node (lf 10805829785) (lf 139654889455742) (lf 10805829785) (lf 10805829785)) (node (lf 4899528773) (lf 1022405086409916438) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 114359544709146) (lf 909411) (lf 909411)) (lf 3457381))) (node (node (node (lf 598023) (lf 927837189810274350) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 8486529190285791756334) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761491) (lf 15235514460) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 7231979464182001549372) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1035951066443415557) (lf 3288604689) (lf 3288604689)) (node (lf 3825623079) (lf 138552827101260) (lf 3825623079) (lf 3825623079)) (node (lf 14765605018) (lf 120955675049996) (lf 14765605018) (lf 14765605018)) (lf 14093884496544902529086)) (node (node (lf 102815008776331) (lf 1144009973467955246) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090993) (lf 1144052858850623584) (lf 12685090993) (lf 12685090993)) (node (lf 131407277777095) (lf 104463537258516) (lf 131407277777095) (lf 131407277777095)) (lf 3277113)) (node (node (lf 12013887651) (lf 131948912148524) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 846764697520144416) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 828750298675085344) (lf 1663147) (lf 1663147)) (lf 3441009))) (node (node (node (lf 1384601) (lf 1008908577555300359) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 1026922976333365306) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 666609716973174796) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 118759872987196) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 1080990361923141637) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 1117024657037197388) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051161) (lf 96766553096206) (lf 53332690051161) (lf 53332690051161)) (lf 3383707)) (node (node (lf 2214764557) (lf 963883580558852174) (lf 2214764557) (lf 2214764557)) (node (lf 14161600707) (lf 1144052859924365424) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 747680007824130070) (lf 66528037642341) (lf 66528037642341)) (lf 3391821)) (node (node (lf 127004935774371) (lf 1035951066443415596) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132458639373) (lf 1022424878559035428) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 7674737335355692335136) (lf 7584210991) (lf 7584210991)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 131951999623280) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 837765193303277614) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656526) (lf 1022421581634715708) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992464) (lf 7969849215037097885734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 139646903238732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026295952) (lf 8855446063959214129210) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 7231916387398939181068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 13154107460) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 138555109204088) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 8412724221582542372950) (lf 1548349) (lf 1548349)) (node (lf 123709823844512) (lf 5903651739295679725588) (lf 123709823844512) (lf 123709823844512)) (lf 3490077)) (node (node (lf 105014032031895) (lf 1080989265498603620) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393167559) (lf 1022413881966198798) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 91269800181786) (lf 136905372803241) (lf 136905372803241)) (lf 3277145))) (node (node (node (lf 1613957) (lf 126450682658821) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 8265069182209072152622) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353737) (lf 124807858077766) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 120958090969136) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7600770206283894702214) (lf 1026938369496236039) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220153) (lf 1135043458022441018) (lf 16443220153) (lf 16443220153)) (node (lf 136904298930377) (lf 8117423153333391573004) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 127558113624156) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563877015) (lf 136350046027820) (lf 14563877015) (lf 14563877015)) (node (lf 17114325151) (lf 8486529217773582450784) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 828743701605318676) (lf 130307766132933) (lf 130307766132933)) (lf 3522861)) (node (node (lf 15100813471) (lf 1080959575597105196) (lf 15100813471) (lf 15100813471)) (node (lf 5436416069) (lf 1022431474689376278) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 120956614574106) (lf 811051) (lf 811051)) (lf 3424615))) (node (node (node (lf 1106053) (lf 1116988374025961518) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 8855473078959908634670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 5903597691702104670220) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 104466221613116) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 1080987064931844192) (lf 10805715087) (lf 10805715087)) (node (lf 3825524759) (lf 1080987063388209228) (lf 3825524759) (lf 3825524759)) (node (lf 6510321741) (lf 6124994650483552600078) (lf 6510321741) (lf 6510321741)) (lf 17114775790)) (node (node (lf 12550627467) (lf 1008908581716361274) (lf 12550627467) (lf 12550627467)) (node (lf 855787295642878112) (lf 9372026978707803340900) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805189808295) (lf 118757188632596) (lf 135805189808295) (lf 135805189808295)) (lf 3440955)) (node (node (lf 10773096719422698307588) (lf 1008919572671741996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 1022425977802244128) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8117414157129253093408) (lf 7584194637) (lf 7584194637)) (lf 3539313))) (node (node (node (lf 1006739467) (lf 1035930177937129530) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 138550947971130) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641470535) (lf 6493947545257412608012) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 127555966140476) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 139654889193548) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 7674692289463813898254) (lf 53332690018337) (lf 53332690018337)) (lf 3260681)) (node (node (lf 6241394701) (lf 1117005967889727566) (lf 6241394701) (lf 6241394701)) (node (lf 5167980613) (lf 1022399588180606988) (lf 5167980613) (lf 5167980613)) (node (lf 108807751456828358694338600) (lf 101165136543766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457359)) (node (node (lf 1035920284480454790) (lf 1144037459110920236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 1022420480646676518) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 8560262115688654241824) (lf 8523735119) (lf 8523735119)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 16912728197) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 8412553062806469427246) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 972880880249536572) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 118758396592166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 1035941170838618117) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 8486529196882861523002) (lf 1466531) (lf 1466531)) (node (lf 6510288983) (lf 828739303558807564) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 120959567364166) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797335) (lf 139654889193477) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 8486529212276024311894) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 6789122476433113088020) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 720663361889681550) (lf 1080990365010231398) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127008023044291) (lf 1022435872199081998) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 7969840201240773361690) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163))) (node (node (node (lf 581639) (lf 131950455947308) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 9371873826633658515502) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360086160) (lf 13959454800) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974899) (lf 7674701319752812838968) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1080981567239487574) (lf 1187857) (lf 1187857)) (node (lf 12684927125) (lf 1117005965339246668) (lf 12684927125) (lf 12684927125)) (node (lf 1117015867454570648) (lf 8117450174931155845132) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 139104664395965)) (node (node (lf 12416458905) (lf 95668115439662) (lf 12416458905) (lf 12416458905)) (node (lf 140200551768223) (lf 8855473106447699329120) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229092) (lf 8117414150532183326740) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522863)) (node (node (lf 1335331) (lf 1026922976333217836) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 15234940950) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 7010510433512864399392) (lf 1941731) (lf 1941731)) (lf 3359083))) (node (node (node (lf 1646727) (lf 138550143131694) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 1135039059170557998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241853461) (lf 7674485122781442850828) (lf 6241853461) (lf 6241853461)) (node (lf 8121131109) (lf 7674737350748855124028) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1080989263820882020) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544167936022) (lf 1035953265466703948) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16980386013) (lf 6493974567954688507918) (lf 16980386013) (lf 16980386013)) (lf 140204243271870)) (node (node (lf 4093911067) (lf 1116994972773449786) (lf 4093911067) (lf 4093911067)) (node (lf 104465954111648) (lf 9150666050922397696102) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076843046387410583718) (lf 127553281785876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935)) (node (node (lf 15369281699) (lf 138552290164780) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 124805307940896) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 7674701306558673305632) (lf 7315497005) (lf 7315497005)) (lf 3473779))) (node (node (node (lf 10403029131) (lf 1116994970222804999) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8486430117691059191866) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 84671790792716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040503) (lf 8117504245614475083838) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 1144040757645852677) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 1135030265224888398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555735073) (lf 7674728318260832927758) (lf 53332555735073) (lf 53332555735073)) (lf 3244301)) (node (node (lf 6241624085) (lf 1026938373388664918) (lf 6241624085) (lf 6241624085)) (node (lf 1026930679425286276) (lf 846753702403866636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 7674701301061115166742) (lf 128108608659625) (lf 128108608659625)) (lf 3260753)) (node (node (lf 2751782949) (lf 138553766740012) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 1044959919260631078) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 10738188320) (lf 17114734831) (lf 17114734831)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p30372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c2c5853c8f5f1f4c3d740a38072028a7f5c71f03593fa62f885488deb1f9437a80549f8710a47e180549fcf12240d24fd3835a3f4c2554fe58f261c263f987089fc712e403a4fcb827e3f2a3edc7f70fb619127e8cfd10e193f86076810c9fbf04dc0894fdd874e106a7edc4b91fb310e403a4fd78656289a7eac7ed0e8d1f763f687dd0c891e563f287948e031fcc3804fd38f2a3f463f2871c9f9f1ee43ac4f398d0211ec79c85488dfb1fd437e4fcd82823f2e07180749f93039403a4fc786e611927e2c78308d11d1676b87449f871bd43f2877c9f830d3c31747258fca1c927dfc8eb11da01d27dec0db00e93eee0a180749f730a5414980749f6f180c13c4fb58ca2132a7d3c4cf099a171c7d34fb38d1a181436c4fb18d7a0c9c3d24f959f2a1b623c7c7ed0f1d3ebe0a182211f5b039c03a4fab8ec21d723a4c7490f731f4c3dc4f378d7a0c9c79b46cf8d761b3c31f82f89f53134c7d3c6510dbd3e967a985d09de70c747794f3b8a423cea7d1c67b0be21b327d0c0d9016d3e7e2e5865509a13e761c585489f37178c3614f9989b6177c04a8f049ebf02541bc83f69d830f3c03a4ebf9d7e0c4c76082a31ebd3bce36286c70c9a3bca37bc6f700a93afe2e7823904763afa3a6c7e50e991d463cf875086770cec36e4f978aaa167a377c6ef0e593e56329830c9f2717ac3664f918c0618ca3e1c7c30b753e3e2ff86d69f13137c7c48f8d8b821b1a7c5c09519a13e2626f86c51f0f192c2654f858d1e1b5a7acc65905460a947ac84d29f07108430e4f81846a0cb41884f7f846a17427bec0b3082d1b4e35d86d29ef701b403881bc9ef317dc3694f778bfe1b723d2c67f0da11bae37587a49e53015479482e69eeb03e408d4f738cfe1b3225fce2305ae362a25dc4bb00e212fa7b8c68f1edf0cc436d449982a63b32249c4990ca2124a7b6c5f90d7619fc19586ce9ed70f8c1ef80269ed31aec33d85f10d9d1536290854c9ecf149c30383a10d2215827b2c219042614fa7b1c5270a5607d23dfc6ef0f7e16ea7b0c28f06b93d7e1528f5d87ce3d627adc08d02aa3d661f280269eaf15942a54f558f6e1ffa7a9c5290a56009a7a8c67d09d21b323b9c7d30ee53d3e2ec842107b202541fa4f4d9d8a1f2a39cc5d91e7e186439c87fb0f953d2e2f58f498d761b3a7a3c5250cd6179429f4f459bce353c0b78cbc8e7f07340fd4339816608d419c82788ddb1bb439f4f438e761ede3f687b69e8308bc12e4f3f84560a1412e4f3d8b920c741864f3b8716153279cc7b90fa61e42796c6d51e5a097279bc29b05f13cd6117829b06013cce22784ca8d9b1aec3664f31883a185a797c7f90ff61db239ec7d30e793cb639e87d310013cae0f9860903ed3ca63a786f78f921bda166c36707490b0e161864d05993c9e22784cc81eb03dc07a865a9e4b0a741864f238ca619642484f21806604ec03a4f1f8aaa0f2478b4f1d838a078c33782c69bd707140f1437f8a4a14a41bf4de99bd20ec41d78dea9bd337bc1db8de89e2f011478b4f1b808a085c03a4f1980da01ac02c8f1783ee00941d34f15808e0f2403a4f139c0218546fa4f11820200c40844f0f860a056204cc03101311c8e3fa87229e1b084c02281c503ed099e1338f0b808a08540fc47658fe61d92784c6871df3183419a86d8964b179433586c295cf0bc4179807494af0f4c03a45a78b4e16b432282f914071f743f687568dd313741bc8663012a147c29a87ad0dd2267e39887711daa16e41fb475580d212f2373c7750b761bac3e24441933e2d8c35d8441064619fc5738b2509ca1b443fe86e70eaa0cbc554829b0666295c501822f06320be2573cb63133e2b9c2204b058c1e106a573c32309da0cbc1998aa914ae17e41178f03028e3b3c5738b049def05340a880269dc3113c76784d311e70f941d2478d8ff61d4a220c99f09da2d8c47988f10f1a051c0a6815102a62aa42208ef71dc213945928ef914ae3c1e19485f9045e3c0e35d829b0cfe0c0476c86ce9df302cc307841708360f141cd8027046609e414684449dc31e340a98aa9028e1aec14d867f064e1b443fe86e70eaa3b8417d4ef7960a13b4573c43b15ce107c2738ea89de33b8c281444189da0f842648ae7160a136c273841f1d4a10ee21d806d08811e3635d84d91df21bbc3c687f91dee3c0c26983e1160a17dc7784f039dee1aec223844f164a19f424f86cd08fa17dc2fc810b160a295c05981a69df33c0c5548a0315ce1db43d085df012a3c145828ecf1dee3be45928329093e295c28280b30352068a782c41f07b20fd2781cb61063a0c4418785c30c9a1b0a780c3151dff173c11c823b1d7b3af42694efd8736009a77dc41f0a0d3be67448ef789ce13945828ecf16493bd604a8cbc9dab177c76a4ef38b860c32778c67f0d993bbe14e82ca9ddb0684135819e9dd7149429e4ee98e1a1f943814ee785da0b1a772c3cd0d613b8e76287a09dc30c645014edf889e3b761f084ca9db70f842694ed98ffa3b5e3fb87549dab02541284ed3883e140a768c3cf0b413b3e1f08ecd889e134a3e0c6bb0bf208ac36785bb0ffa1fdc3e04ecb866e1b72764c29b05fd3b1e1b383c30cce0e02762c7fb0ff13b0e37588029d83134432c83129d7f134475ec45508ae009a75dc36d0755166e117822d137116662cc80730b35) (ReplayFast.packedGroup 6 0x16f43048f65211207ca847c563211b127434c508b8c12156223dc6890af61ac4359849d05e211ec1c385590abe16f47959089838a14fa843c5db093e198c22484d706f211941f890858ee61e222c3c4b70b0e1ac2841c21903e54206250847aa0ff179433586c0a0fb1fcc83dc69920f31e9c3f3453d8b2214f283bc7db0ff941d617082c4a0c317948305073810a02d2838c135022541be0a184c4a0db10ec20f8ea8a0d7197c2b3869aa0d309e413d823303ed419e11a830c817b021405e47439c0237e434b8dd08de71bcc3a18286a0cb159c7e5c5db1f953c3e7878eb8a0c70de474a50618cd63baa7edc68b00de12d435b8fdb0d69417e26f86c09f4302147d0505d810a02da82dc5c10d81416607c8158a0af1a1c36b50538d02200482987fea0ab0a341448074a0a71ee43c787d908f6158c24e86b6a0a30cd4827c60d0db94136298904b88ca1e2c3d850498d1e3be2823c3e109be132a822c60b1f09410e2518eb0a08303940de503f83520d7a802c6650d653ffe111859c9fd3008c0894fe181f2044a7eec661094a1a62229c4930922114c0894fdb8cce16727e5c3790a613e7625186989e7f08bc1804f398446168279ac6871dc102ee06c80ba9e5b08ac3e144158b8e105278ece1f0a8e3a72787ce4b0d2e3ac2781c367074d3b8630586d69d93128434c4ec38d763cb2479c0411d851ae602d86b88ff7004c7ee47f78a423ce23fac4371fb51ce614287388b5300d478e45a78b52169a29ec5250a791fce3408f9c8fdb011c77046e98bbe1ba23f5c3271e051f9629088f28fc7194480247e182e23ffa3efc03b1fc11f662908fe88fa708847e547d18bde3cfa3e4c3251e691e9635d87a48f7b01fc78742fd8d7a0bf2298c51f0a611526290854883b300b40ec41db805a076a0ebc02d03ad0dee017837a812f00a404b410d80760432050c0390141029601c80a483d700f40f547b38d7a3b221c7c03f071d0e4601f8390871b00fc1c64393807e0e4a368c6bb0da1152e290854a8e5f1fdc397476f8fee1dba3c2c7f70f091eae3fb87aa8df71fec37d47a78ff61eca382c7c90e091dfe3e4877e8ed31f243b447678fca1ef2386c7e50e191d863f287668e971d843a547378ec21cda3c5c7a70f151dd63d387748e2f1e9c38b47c38fa61f0a3d6c7d30fa11e7e3f687ea8f0f1fb43c347638fda1eb23afc75f0ec51e663af87988f031d7c3c0476b8ebe1daa3a1c79f0e851c9e3cf87268dc71fd437146e18fe61b82322c7e30c891f1e3f086448f8b1f7c32246fb8fb219122ddc7c70b751be63e285ba80ab1bec02a46f38df20152378c6f300a91b96378805480131b9400446e38dc600223aec75d0ec2201436a4f578bd214847ab4f798d763de217cc6bd05f10c0635e830085f71af417d42ff8d7a0bfa36ac6bb0da914ce28f85328a6b147c29a4409808e1022816c0412059405629490149fbf010c7ef4fa180823e8281ec60d06751cfe022873e9e570114795503b81be02627b2c5251ec90b3602382cc8673183c19c4f7580863dd27a8c5f71ea137ae1098dea9e3f086478f503981c2026281bc07f013107ce02281f283eb01140fa41f7808a07da0fdc04503f50e9e02383a68757011c1d543a5808e0e921d1c04707450ea602383a89d77011c75d41f9808a07e20f1c03503c5026e018809a83a314ac0e843718a520dc2084c033021102e602080b8817b010405e45618a4e158208ac0430229045e02181168237010c08d41198086046205dc041017502d602080b4816f010405b409d80620272089c043022514fe292853e8a8314942a0455f8a4e157a2aec5270ab9156e293855a8ab3149c2ac437d806e0df21c1c03707050e0601b8380870b00dc1c245438a4a150a205c04108153fb62f08fec9ec701147b1437f806e0dfa763c0371d8d32461228241192140d61f085d08dc31b840044ec3816a021c044c0890ba1040e32d81031d8540ce2e6823b0472196c818c45108a6009a817cddb1cce14047374ec38b9a172c0478f5291e717c42a547799d861de2205c0db081640b2204c40911e540b604480b6a05725e42748984a053199c2c586b086df0dbc813c0470925409628f852116a1101e1ec841f080d408e33d867d1651408667d82571c353b9677284e709ca2bea772caff09d22c6a29ec6671dca14f280fcd99203b057464d501b9a72056c6cd50198d16125432586b48d73043c25a86b8a02f17e42f88a589fbb007c1f18fdc86df1a2c249836f09291ae63458493092a0f141b7c36f07491ade35b86470d71378665b8d4902de378280ac3c7079a0dc27f1c4b71fc5404e25c851a9ab335640b9817718dd35666ac816f199940466428d2302fa3782807c2ed058540360c584d2a0173b143d447538a4217d43418752a01306dc1af50078ac618ba3a9c1e90a951bbe3778752a00b192c24286b48ff31fec3fc8f689fef1a1c7fb47478eae1fb43a382dc8e671f4c3994bc182c62f02801c27f04b9400664681631b29379630084310c6535362fe862e8eef1f4c3bb4cbb9a9a32ec0b78de49b1f3ffc64181631b1d3ffe0ad816f18f1120e241865a9ffb1af4117832505f13fee2e486329ff31cf43ac4a03940619125ffc1ff17fd3fde2ff86d89feb17fc19b86d89fe7138476f4ff18d1612bc3584fef8c060a3c3174fed8a4a)) (q (ReplayFast.packedGroup 6 0x62466e8351055633e40b28cd4900f04cc0c88119022603ec025404d8092338c099803d19d200fc6828ba1009a201c24791690366044a403c1171e32155c8b4404f87c2105a026c04919c604cc01e8ce9007e34145d0804d03ee00840e6804b022d0136684803d19d200fc6828043174215542ab91e51a1e45a434b8117100e0e6403a404b891a123c32d4049835200f4674803f1a0a2e84026848d091e196c8b481cd009207dc0fd806f042a085c089833306bd012601f8d051742123c246865b08de34248f1803d19d2155468780490d2e33cc15382ab19f205c466a40498092012c0278fd28ecf1e542bb404d9a1200f4674803f1a0a22dc2a285550aae013468745778e3a06b2026cba122d2478c01f8d050092012c027804d1e0633cc34b811700e204c466a81ad08c21c74681876706ce15dc29683809e0704d48b548b79a1200f4674803f1a0a3c0c68191eb1e1a3c7c67285411a1e14bc45b84a111c547ae78f91eb026a1ada8f5c1171e3e008435b91e9842e07da459cd09007a33a401f8d051166128446c91e51e06340c2308cd523cf03c40988116a3cb15542ab86b0a3c713dc6864e0b84b6382a8f0c2a304720c32841c561210615628efc543043e3baa515c425084628aa298c65f0a6145e607280e706b91416252867322f214128eec0d720e5476e31486230ba147660218041034d475e1978f0182a63d640a98f009eb319647ac51d586623dda8e9c51b037206ec8e7859523a318d41aa86b6a39f2b9c03a85970d6d473633f8f48a36717fc8d950f3863e43ca31bcfb90c6b18dc2de86348fe714843f951cb8cca3e6a8e4c68f0db5471e1d090f5237a126c2b08fdf0432471601081f2a33f467c30b507d8bda14842b4907ca38710ec75451c18662438a7acc4d307ce3d628dfc44f092146f61d08691092146ee24c81530b9e0c528dcc56f0d3146de03f8310a36b054c18751b386621b628d8c7ff0f3e1a628d7cfab100a3d228d6c1531db546ae1f08412a35345fc34c51a78d3241e42a451a59e9216cc17c51a388b61a728d0c69b233f1e7c3e7519d8d2215628cdc5790bfa18b28ccc1b10962146a8cbc5ff1f09465634b8464a327445c7a451918eea1ec28c7c41f08763a9a8c6c3210d89462e2f585d7084a185a83ac8010ffe1ebc3cf85330d36074c83a51898ca60b128bdd17b1001461614e9184a30f05548c2ceef058a04ec08451838f561f32735ce6b0ffd46062b7853322fe1a6a298c56f0a6145fe3d587e88faf1cdc3eb517d8aca14c28bdc7ad0c3145e677186cca2ef113c32d517588822cfa8b9c43b088a036c20d517181ca14440de516f8d521a8c32d516d81ea1caa8b5c11722d303f407d865aa2cf0e34383c76b0e0d45960ac90bf01691cae09c810883d7151c0f583930ed61caa8b1c029019a1b928b0c5370701457e09f80d71d81187e312861f0ba1457635783d50b3e150c8a2c6af228a456e2f0859ea2b3142c31951578cde150a20cc76b0e25105620a8418a2ab1404758515381ce11128a8c06909853c7678e8eb2a29f183419f86dca29b129424f89e6a29711e46c351498282130a8a3c6151d71451635785a0a28703e47ef51418212131489fc66901e90d5e1748356a27b103c05c513b870a0df425e84c10032164c7f1513981fe196a89bc21303e544d62448116a26703cc0845131928a2504273894e816f01f406a80b68d9f1af431d87c30eb22004367463b8c761904897cf491db20be2885c1111df93dae7b5910aa25b08740f1512b823e448407787030e1a0432760c0371d8144a629d8384a24f113c24a4e6b8f3e1a6a6eace6b1cc613e46ea51258df61f9a891c0c50186371a890c07b0145447e06880c719bd2fee61a8bfb0a8e311a88ec67b1ed23d543ec511b8ca6196424a5119845e097a781c3c31e05445e3cf87fea22b1ccc76a5113828212f403681bca2231124234510f81ba0272886c1330231442e30385d0a213074c76a510781aa0272882c5f90da9440e336831f053a1b0c2e18312a203082c37b50ff8bb643ba368c6730da143f607c8114a1f72a0420f8a72a1f3074c1b98542a1ef01a40844ec38bf23b0a87ac6070d220e842ac463f8c7e1b52879c66d0d8542ce198831d216242cc36150f18cda0c8436150ef86f214d2819c29d20663c92876c3070cb543ae3c287fc897f12fc72550e9895e436a873c6910cb54276303909ca1cb19bc77550e38d0e1b6a870c3310636437e36e85c91e4911ee333847aa1bb1a2486850bf865a42fa86dc68b21a1436633f867916d9435e34390d0a1ab128423e50d389421192868c66905da1ad2867c1310225433614e8312a1973d543a9474983d21d4c3a482daa193148434187dca18f0a7418750c585a21f72796c5fb1e59430e11d8310a183158c2ad50bf846a426a85ec07300de1312773c6691dcd42ee14d82faa17304dc08c50b7842e07e285ac06b00de06f2859c5bd0b863e52858c6470c9a1b642e4830c9f4b055c0aa830b1f4942be0348444a15b0a7416350ab8266044a840c449210142a611682fca14f19f424f86d11dc61412852c29d0cb5428e11682fea143020404c509f8e2e060a84ec3a10825426e18d8f24a13315ec35850978cb60dae1b5837ca12b1a34849c6050dad419e1969066a1230bb435950898ec21df22afc5590abe) (ReplayFast.packedGroup 6 0x1ce22d4c2130b514aae14d92aaa39b17ac8e6528587964a123a2c0430e891ab606386aca3ff048c8ff526387ca498a8b8c13922e1457e112915ea28b0f548a245878d12161a835c67520d54a8e09b92a2a2c30f4c8b0440d8792103290ec141243948960989224a47f086491f519b879a0df2298c5d50a611fce2f987f2a24717848cd511f8436078a781c0c722451f96069911e8fbf19ec3f247d9823a1f7a3e4c67b0fb11d0635e87c8850f03141438f030e814ab609c9132809300e4024433987860ce289ac0d5226910261e28408859b0f0c1664deb806a37aa13ec60f016609f28d7c327235e3cda955c22d064e0be293dc2a124f54aa63438f8e9f2b0cc47ca45a58b4a16b489752a787aa1312952cab3064a297a7ddc2211f754a8e2458116a53704ec94d52a1877a034c372529f81c2027294ec3d109814a6e15e82baa1cb065487292998c1e41ca872c19520b9076687281e28383081429781c103b14a5e333853e810f036405c80870111029600280a484e308dc1388088a52b170420b5129879e44a2949c211252304bc37a528f99ca0422946c0df206d4a2e06c9072a51317242e7841a9e73229c1d08f38a50f038481b5285806e038403a801907014a0e345849aa503036c05c4a578446295a046c08d0116174293fc0e7044618ac14b527d81ca1112206c54f081a0e9279cc62b1e7149ee14f8026a26f071489b527986ce47d293bc0db087949d675e8fc982aa009a3a2c1331f910b7e14d82df0e8a0be219fc60d067e1b62939c26501b223ca938c3d907e149be32586510d691f8e249868b0fc612428a8c3c5074915de061857684f701b48a8427384f6172413948598bca2162936ced7217549ae26c925f132149a614e831b1dcd499e22b84caa2fb17548be526581ae41727dbc28f1f6d03de09c8109226603dc2685263803e008c22a815909a1498606e9036a4bf136492f507d8d02128483e525f836e497626e8adaa4b717f42ac525985361f7292bc3b706ca0ff491352558dee1e5c2555253a4721052928c37d24720da420951398bc214fa080c1012271493e1b29236a49b0ff491b524b89e213aa924c02f076e1bda903c3c700e91ab603d92068d4f1a9c35680f4a48f1dac02a52458c2610ea921c1410989490620c8390a47f15540fb4fd199ba3f440d6523d82861abc1ea84c0a477037404c523986ce0f0c1be426d8d1e09b291bc3b1071948d61128074a467170420d50fd831243f2918c0770182028a917c58b245b1784317522b878e0e8a914c0f9022d489e23c838ca44b03c40cd8114a447087c78a52219dd2448290fc60b0db948761e885110985486e07991f8a433003400a8074a42f002c0098074a27f44fc08442bb81ea0422154c2bb0552196a90ac3b107fa109a909c06900da1312908c68b0d120e9a907c2250b3d0aae15582bd0cb548362198fe2a417181c2ad52098102020c2e8520787fe028a902c2570141480e0cc9072a40304dc87e426d8c161b7a132c26504da17428ffc475021947f60418098a3f701bc03885550b414406016812300760f0488051f9827a04223aac06d0ea947de0ff81c103b5000e3b486f700060e32461c0cf1185021e04382650171295e0738a56a3eb0f2c1be4c6380f602823f0c7e118c6057c63351f38a6631463d587b4988f311c27b8c50a3e302147a9512b818644aa5ffc0c317392fc62b28ae897cf2f9c5ff8bf0a3df04f426251ed826203c408451eb81b601f404c4be7841608145f34bef805e00b45f74b89819203445c451e58026016404c51e38c921b0a89ac07d017141361e384c49fa71c3c0864f978f861d6417f4f1981821bda781c7010141343e6818b370ade2cfa681c5670ad22ce2672c01b01312f562978bd499bb047c0864cd58c9e195424a4c4598aa312c34b8c12986f02a420b4bbd8a4e14ac0fb491b8bb60de482648e39866118462548d9989631042808be4919b0b5c5d748c38dea15da45bc4e912e122ce0a8814d1ea50f6e61b8c4508ea2ef21bac5db06ea0f6c1fb48a787a618ac43fc0e70885216633586c8900f17ac3398f48809300ec0248cda8aaf16f42e18278858304dc89a404d826e1224025c3c709810126024803f1a0a01340258d030cde0ce2025c2c119aa00fc682804b0912118468442c1809a00fc682804b09123424024803d19d20b0415e86690cde339467983391a06155c68782191f2d155e34b852f11c50ce61b38380809b00fc682804b091234246868049007a33a4039839907920f141e18f0d03ee343c6838d0319ca008427a852f08c23354395866f0a362332025c03f1a0a012c684804d00e20f0c08b8d0301e2118466a404d8096342401f8d05009a045c0988cd508c2340c1b3837c809b012401180f119aa19bc1c084611a05012e01f8d05009204dc1e386690981012601e8ce9007e34145d08049026e12241e38117004645a42ab83a6809300f4674804b042e086435b8cf31a12343c34b8215174200fc682804919c6201c67d8133009a123c8b48d0d0db6044c48d81b7064e0cac46c887f10b2139c19c88a6809b00f4674804b042e086435b8cf31a12343c34b804919c604cc08c88c3036e127c459404b974200fc682803d19d201246718133009a33cc0258117004245a42ab81f6809704cc01f8d051742123c02591690226))) (q (q (ReplayFast.packedGroup 6 0x51c9f8c4e11e4d4fbe7f793ed84e6086483453cb8bc24f2a9f5c3d30879309e3308c26a7d31af45808a4d045e4f229dec695163612ec9de51a98ade46a429850f3863e3c942e190f28307137404a930b030a060c067810703594f9e35e822d26130f649844c278892128461387dca0cb198483253e58d220e848de914309354f8e0f4933aa7c3054c7ac91baa7bf15a42a453dd8ce63e4a9edc5dd0df14db6330844926d94f66293859918a94d7e224935ea6931e7c3c3866108da4d2434c53d785c20d7a9aec6fb0f061f9c9ae52c9812a0de42ee87af0ee61ccc7e583f92616158c20e92c8a7ab178c87853d3851e3e429e8c4a1089219843c3879f27a211aa897c3290bf208bc89753d1a6923b229e7c08d02b13f16330844909421bec7e2517b850a45ea9e6c5d90bae27329a1c56f0a3e19cc35d866110021ffc3d7879f26861f729a0c78726814f2e2bc862ea79317ec1ec87bea78f0a3c13953c5816606929e1c1d304994f062f08eeaa77f44d40d153bd89423a12961d2c12586132a2a6c5f10a9942f685e8494a777198422484a10cee307c3ee53b995a615bc56b53b7814e09ca9dac215052d4ece3d687c4a7633ccc2e38f84a75f39bc73b86971c794eb62ed90eea757171c76653a98f161cd29d3d29f25da18ca9d2c1531e4d4e8e22485aea7431a3c32d539fa5a2333a9cec5e30d8140469b090109ca70ab432d44599ca6305c32d82990b5e116422d8e4f1a7648e48f68496a73700d401982caa73317dc1ec86cea72f051c76750ef85c20de433087630f0e43bc7e581d30d2e0b0c082846ca72b190c17c52cb82624b2a9c9c76d07ed4e462f189f113da402e403900b26554e3e2bc90f4a71b07a42a645af8d7616ba9b8c6bd1dae4dc29c5c5f91e914e267628806a68305849a048b7916e25f29c3c56f0a62117434c53858eae4e122d7c5af0c8a1f747d593858ffe46922d7c5b70b5d41ae2b3906b20f21f7a9c1c1a50342021405c4f7f8c063dfa9c0ce6f1cba11846a1537f80ee030404b537d879a13129bdc3c909254de624a849308a20e929bbcdfd1ab605bc6674fa9867a054c7d4537588ae05629b9c3090ba14dc632087daa6df0f2c1c24c7582f631d2841d2e721054db633b936ba24a3b229b4ce4f1ca64d9e1e683848dcf1b9c93853658d1e0cfa9b1c5e50a8518f626b84a50cc24cac2b78fc70f5e18f43f78698a6c300dc01a8542a023404498a4fc78cc20de4825932a8d4319843c3879f0d421a742b1863d1f8e3baa98cc4492631435622490d4a32b3f2c1bc9194a6bf12849aecec926b74d242325359a412026a9abd2391dd54d562e5865a9ebb0a7c7ae53538d023d5a9a8d27b0cb519062db864105f14c8e2b19322a24f12bc3459126a69f01c421f437b8a5e0dea9a6c3bf0de94d2e3078416a693158c1b98eeaa68f0ee492a53458d1215629a1c69908b214c29a0c15b08d14cfe02280470ac14c0e2f49302a67b07a43e8533b8bd215a433a854aa67300bc01483f8a66f15a433a869aa66b079439c533387c2133a998c42124e14cbe1f08bc2a5e3198c2eb92f11f951f1e232878b0f8d4cb629085f30f853b263308ec8a5d3198497450d38892434a81ac60f20694cae1bc8530a653183c2094ec98cee3b22993c7d70c394c962ea856f0c2d4c8e2108616a64317b42b785d506f2108498fc5312307460c30b531da3da0682860c25d1e86152a393c73d0f5a097430c81e5218100263938008a6371814346855aa6331284234531783e2074298ad157262214fa989c01f0046056286ac67721a94c461e7837ca61f175c2ea8ae2a5e70de4979530da20e068a985c0950bbe093a69fcd3f195605bc6eb53098bbe1f0a983c7b925714c160bd817d1bad04ee09d91329f0717b47c153038ad21862188c23506213bfe77f8f5906254c0626684cf0cb2173c18952ff96d64bf65aa856716c14bee2b78b649f530c542e485cf1f514be632884d2a5ef268c0f4894ca30317548c052f5a4120262979c5d50ade14c4978d1830c314bbe37d87a8a5db037c04e52eb879a0e02808c1df004d0da61b4837c9bc33784808817302ee31a2974c67709421a72973c047073e009a972c5c709a54b8e13a82730c1e4172970c1f1004d4afe95f84caa5bf15a45a952dd808601040d252dba4723bac1e491dea5b33c8c7ef849aa3bf477c2d08eeaa5af17641274ed19eca14fc7688542a0fb198483e52d58166068a7bec7b90a992f0e3078f7c96ff2dfc9688bc2a5a732c46d292d180fe026a896c29d25a203cc777912d058d4b4614e918503c601bc10e8109058d46263239188822b04d408a52cf846a3c92966c0a908294b2e0788114a59309fc31a4f5d8cb20a847ae84d2a58f0f847d252c5899a133c22b92c387ce009a960c45507ca132a95fc6550ba14af63008416a57715bc73588069f2f1af47cb517b8bd61754403856f22f54ae62b38752a56f0f241d151b78d8e1b142de86470db146868d086188103026c04091b6a3e717542b291f325654ad688b88069fb310dc7ec52b38aca1d4a958c1b706660d72957c2e106b144ee1e6913a9ed7149c7b54003807e000a0f5c3b503d5429e27290a6a35f19fc8d7529380d244ca902c3c125253ce61e28f38a2bb01ec90250cf81e2433a31dc22522b916be2d7863a9fb701c47ed47398bde) (ReplayFast.packedGroup 6 0x19b42f285e30ba619e416783230cc22a4c40087af0e660f749c890ff012a2ce4522822b050a09321eec52d15a50dd6293845883ab292c9778a87233a0a6c35d8679059e0c8c33085d30bca4da418c93ff045a1d647d587af0ee61ccc402880711a2235456b8b3913e2137476a930b0a3e3f2c2b8837906ea075432283f907ee113406983d907ba1b843bd8428a33b43c45254b418c124672549c67916812a1e9778a4b059e0c8c54b880710021ebc5498321150d2a4e33085e5152629b42b78fca950f0b3c19192ef152e201c3ff879f0f0e20043d687b90f5e17ac52586610cda1b2453684d526562a4c4ab8333143a4f8c54a932326be2a1a977d3d514953e1e7c386c094970b3c525832f1321292e92e8679059e2a6c14d89910666292c11785f9139a44bc3f587ff02ca4fcc3c38b171635491e117829b0cf2198422487dd0eae1d0417c816d02ca3f12296c52d15ae4ee42ea907498a34ae46289064a36f19849c3518787c24be477050e78bfa4f2a7e3c66106f246a27bec27703ca0b6a741c7ff18921f72736c56f263d37de33789b2962f198498c42cf859e0c6c167829d061e054c58b4db184423c8258bc2cf162e42cc4c84da780d20a5a681c29d230d33262ae84930d252c5e16790f3162d27c604a89f0984f0e6c1b84b41939a201c5234b17962e2d3c167831b053a0c3c0a990bf277a2cfe1958944966f17842bc8f7c962f0b3c18d8f250b9e27be22784e109952736195938a93671284330935c859f2d04167855f8bca43c2171ceeb2472157a167cb41064227bc26a8695139a12ec167829b0cf20b8c9f286bd13662cf458b8fb30942166459b85211a063f14736817102f605946fb8cc924c236c24d9cb4113de13544e689b305c62c6457ec6db0c8e2bf43614b19963a2b7422484a11f8d27be5a0832113dd2bf62de86dc93df27344d982cf053619e417186bd168219848db8b3d163a147c2b7844926d527364d982cf05360b8c5a091c9167a0c844e684d515ba4cac3d487b10f1a1dd44fb822d06323d3c17f93971601275e3c68a4d27d24e5c3a049cd93660b8c5a091b71dbe2cf4580932115b926ce17193e5059e1a545a48fb32392166459f84bb1632340c2508e83064a26348a78a4690634bbc995482f8c121164415d3fd073f0a7c7ae839f1ded116622790e685cb107499742e388b22d04190883127ca0b3c19393ed0ffe1e7c40087ad0f720a6c33986bd0cc22bf44f789f1105e20ac4e685210be24cdc8648569279a4db417282e30896152430c86990c2e129c0698421248e48da418cb410642216433585e526c214941678327053619cc9f286bd0d2a2bf44f888070ffe1ff476b89b3106212ec61389e090631a4422788310cb526ce4e689f105360c043a08229136640d4304843b13ae174421084c91b4d20c641881471eb92bf616793e5045a2bf4a04869509760b3c193829b0ce64f9435e8b1927fe309c3ab4afd845a0c9c57e94098bd6501e18c91ae95fb08b456b85df012a0c64651939925a23b3c57e4459859e0c9c14d93e508b24fb43fe8ed727fe4da2a01cb3915ae419459f53ff86324aaa9f6c8071ed22cfa22cc2cf064e0a6c9f29369168219b419082cf045a0c9c14d867327ca198418c85af235e111c22485eb16321a4422c536993e24edc4f64459864e08b418c91af08b217ac24e8b3915ae0de49b453b7a686201a9abc22d235d4a860f487571faa0b6a7bed3570ab9385e08781af270521be0108158859f2d0416786dd0b5316f487842cf9682198454e82cf0b522a542f8832b143a255c536886b152e15a42eb886d0f9e185c20e8421265e29ea436c5690cf21edc3cf933b05a61a6a435c5e3051e180c317863328024fb41e994028b532a74167832b143a255c4368871168216a454393d5152e21ac2748a7b07c24cbc0598b05078a0e74222915301ca09cc96a81f11ded21ae22493dd0ffe1e3c3cf8f7c8b532a74167832b143a1824293895710da21c45a086950d224f449fe844f14f60e641cf923914da16a454b9321152619ac2f2865b0a86072477b8f5c8b53178c9db42cf953a1aec33c886f10d619849f28a97100e17ac40087ff0f721eb43cf85a908de385c54a85210ad24cdc99d87c90d320b9417182cf0fba112c53685d70c32185c21092a10eca48da9e8c0b327fd385e35d88070ffe16a440087ad0f5e17ac9918b408b531e7c33c8b410d2a12ec54384a125d2309c76482e1059e0a642b1856f1c2e2a4c33683210bca14fc9e881050b514c8e2938695089e1a44536932b152619ac2f2865b2646157c791849b280b04dc953532394da175c1d0923914f64c8c7755403816610f2a00c06b014e41a29f2d3d516814ede2fe828f1fde18cc2aa93b7087930a622793e51d9d2d066148b4115353df633c84a125d20b5423e4b41a8023df435e829b1eee2d1c58d8fb316824fee29093faa8030c9c5a7425183a609427bec327064a26445a793651495046e8b4811a8f233df43c853ff8c1e43d41d09289082a09e41e9828f22a54b86301844f27fa0e7c27084cb1e4e173c1f3814d25c209d29fec691089e126c2488559021e4a9a614cc2923924ef2614d3bd15362d3c33c8c28a7f715a49b653f98ad21d049fbcfcf0ea530a692e8adb09c230a476f8aff0bee3d2440093e713e94fd60a38f26a7e7)) (q (ReplayFast.packedGroup 6 0xc5c19386cb05360bd41a083450c061d2446ac96b12724ffc3ac87730a5a235420e8ad691ab177c04a84dd07ea0f644bc474987f60f842188ecf1bca30a431a8413028e17842b1838705f61d643d787b90f922bac7e588d48ae71c843308317064e19e414d85af225e4e143cf87490ae6402417082b50d3a116c6a7474986661d244dd8b3926ad15ce96e828f05260a545bf8431086e385c2b9807496ff466452285738ae6211259cc5f925a91d261f084311d9e066495e47218e9206dc3904a93866606823a4c3170e91292e348844f1d9e0e844a3c19709351d261938679053644bc2d2874915e2283452f84dd045a4ffc04a91af27321d642d885f1161a1dcc1fa8b6107c210745e18c288e9319e414d912f089e0c9c2f58807276e46bc40087fd045a1eb476b8845108e26ec4ff90bb0a4a19bc0a389391d9e3d7419989df0cb606842458946846308b4a0482308ae317ac8d744a78b82171c31742dda13e1d6a0a4c32705361aec33c81d50cc2129c2b881490e9206dc16e8a4b137627a44e992470892128426e87c70a4227fc503866f0bc217f42bc8a9294970c9c14d86790cc227a42248a4b14192c760378da694971aec40385af0ffe1ff43ee8ed70b6e2f8c2d3c15f06010b7634a8749036e09fc0eb82dd0e361354224822d064e0a6c35d86790cc24ffc18c87590eae169c39987870fba093c58b816f179d0b7613f8749036e075c224822d064e0a6c35d86790cc24ffc18c87590eae169c39993bb0fba093c09e8bcf02de2ea20ebc22d03ae2b3a0c1c6ef261505260ea8571064e0a6c3658b3905c20bac1748a4b036e052416e818314192b5631a923d0a350b7640387ff0f3e4ba44f441498d2a0b84193829b0d7619e43308ad527fe0c643ab8fd505ba0b6c0a493bb247a4a7431a414982922b3a56ac3270d76198456a8b2f14be2bc422484a127fe0c6492380950eae2f3c9a08b7e95ab08b4a044a4b83aa1d263658571068224e419386bb130a25349238319182915c6193829b0d7619e4330857104fe0a3c3a48333149628344f48807089230b483b4a4b864e2b541184749851e1c8619389a7100e2b4c49c4571a56224e49588b1d134e15c417582e925621c822b8d2b1163a269c1b081b925620a6c35d86950e9201cc260898527fe0c642b8474983721c8633090068e37145c94e85188ae706dc116827f27fe0c643ac8733261622544498a4a846308b457881d78bbe02549ff83190dde093a0c1c6790cc226ec423884513a63f6431a851b0ac612743a4869f140e1fbc2fe93cb0f5e3f2c4ff4149a7fe1d6c38b87590e660c64116809509ba14b476a91f70e421c8c384871b0fb2060c0c3814919b9070e28f866110021ffc3fe87af0fba3b5c7e590ff089a112c18085730386075c1188008a00f0c644b5881f104214b47ec8ad7933617849e944a783aa2b5c33c8661094e46748038939036e0a6c4dd92ed0bf208bc89787eb02be4b5e0b48c8ca00f198456b919d0d962ce41709006a5ab17dc51e5007941a26ec2fc822f200d467614d867925aa467496b81b7163217e42fb886310be28f42188a44a5af0c9c36583410632395a96ac22d05361b2c33c8b3905c2467480385f90bee405c51e83e108624272803c3270cf23d243f587ff028e1e7c766869b0b82171c803519d94be0c648974b3786820d72253c1d515ae129c59b828f14192cde9588938950f2a1c34d44a783aa2b5c253828f25da2cdc57844a783aa0c9c14d86790cc24ac48ce836105c24ffc18c87571c56376c7ea879f05b60b7434e869b007a081408f84a7103a230a8cecb19233a17c42fb8aeb18522b028ced10f166f025418c8cb0963308b4a034ad7889e0c9c14d86cb0cc2201c40087ff0ffa1eb47ea879f1dae2cdc56b8b1905c22ce413f89bb13a61d042eb8f83028e3b3c4ef4b3986c20d640db8340966f0c9c40388010f5a17ac58e827f15ae274c2eb8f831272187417289de963b4ac456b8938963319e416e869d266e042c24e84950d22281a56bc32715ab201c569c7fd1dae4ffa549c53f226e2cda543c5631fb218d2525c2931fb229168cc851b095a3ee24f8c28f2561275e1ad828f06811f1e28f83790f8d26260cf81a1066644d24a3c9ff13a6211c422866f0bae10841cf86170ad2281a4a0c94121ea251a4abc33325a923565a88c29160523463488494873f113c3488375073e1242418c66126bd20ae115828526151dee9d58f848e73198428f88308dc31784364c66f202119161178319012a0a1417c86ef25ad15c69dd87568a5b13749ff822d25921d621eec56903d21ce20eac1d50abe0f72167c82b06e907560ea82cf0c8a0f742f1852d06620cb459e8b4915ba293426e8c510cda0a742b8464583aa0b3c1ee852d06622cf40ea82cf065a0cc4526831d0cda0a743648f9b15ba13545a48c510ae32c641ba8b428a5b0f740ea82cf064614b419b8333153a293459e86bd0a3e491c58e8add0bb6275c3d4932b27aa2d22296c2cf0a5a0d042b8894513120b3c191851f12ae1af4923897d1f0a42542e38ecd028e1d043ac87af0f72500c95c932b15a915c616783410bfe3e142b8851f131115c61678323128a255c35e924712f914b60ea82cf066a264a1eec2cf03aa264419b8b4e83ab292c0ea831d059e0cb48ce85c30cda0a741898d0303a6) (ReplayFast.packedGroup 6 0x175c7c143f58bda108c99241838d22060a0e1cad71851052605480e8820f05240e18679020e15cc4e68a871376294c1fa8a308ae7041c0a481c30cf21ff476b93ff064e2ea4276829b137644bc0af816d214e169a2b8c4e12665141e2728eb0880f10942eb861c820f052427681c3064e19e40838f491f623da42fb84e5080e141c1fa8aeb158225ac2b98ace8a0f281c4ef89390ae627a2203c1c3064e041c4038f690cf23d242fb81491f62139420384ed0a0e13842b88edf1dba2b3c590864b09ae17842dc45079ed2201c3918b61134e15cc597440793fe283450389df271e27a2083c7ff080e19e432f81490386041c28385ad045a273c4e945078d7a0a6c3ff84070a3e19e432f87dd088e1ff476b88010ee605240e1832706023cdc9ff814713a605a40b685db1c2d101e3ff879f029219e47ee85070292070c49a822d0b66101a49ac5070ffa3b5c3ff814903860c9c33c829b06023cdc9ff84a513fe16cc0b285e10cde4d222d3c14727e227a2283c1c30ffa3b5c5f185690ac6200c3758149064e0a6c2d385ad045a274c50384db084a141c4ef90f5126a27a22d3c1c30ffa3b5c5f18149064e0a6c79b84a527fe200c37587fd1dae20043b989d30b66169a70bcf051db6277a5f1d3ff14191dde2f586168b67135c4e94407851e180c2b188030dd61ffc7ea88010eee05240e183270cf20a6c11485b3045a27fc4e985250bc240d431889df083a139c2038503013e1a5c7be4b178bae274a378c5f72611141e27384db10021dcc782841f10061bac3fe8ed70de2141c0ba82fa95f343d44bf4abd89ce3bea543c14903860c9c33c88071e923ec44e68a5f1672405c272857921ea29024e7c4d70f3e273a004c02d001247da4edc2e105d20bac54349d98a3e176c4ec41498386041c17a814893b31af42fc822f0f85273e25290ef0d3924d62728b168b7308b49ff83190bbe02548d787590b621dcc39983f721f23b521fac5db09b608b49ff8319012a16e48d787591f5616c43b9880507ea13d47d8483f828e3b6a41ec65f237116e632f8679045a4ffc18c8095235e1d643ab85b10ee61ccc3cf83f71daa14bc34c45a78bae109441d85090b72169a41dc4250a1205d41fa48398ac60b1c32982e28387070c0838b2517c60c9c14d81d5094a4f5433686c509aa385c41c8935276e24c241cc22d281207542528661063208b408383270d9619e434a829b270a46bc737879f0be212ec34c84410ac643d44ba41c393b22f8c4ed81d5094a19849ea8107164a0c9c33c8695053619b487885bd157a070c40393b70ffe20cc41a89e30f3e0b3c34c856913f1070e36586950d7a27944e7883d13f620fc41d88391d9e0b3c0a3917503863da255ec1d5094a041c34a822d281208b418c83270d96395c73791af097617c4525844093b32f8c4ed81d5094a4f540838b25064e0a6c33690f10d8a170426a8e17157a27624edc1d5094a198433c869505361af423784e5089212ec7418fb093b3276c9db89d8957b041c1169409157a2be418c80951d9a051c9694e17864e139c7bc87fd10063b5c37585030846107c9ff89ce9b4f395c60accbd02f6353a282c5f709ce14125f1c1071f112f3e021810f1fb12ea614d83010e8208b44dd4b7f844a45123a4c60f0e911bc620f86f0962f128c28146f189b61bc47824ad787424ff24abc1b712ad242e14788d586664022456c33304e91d2605982768de30574283457386664f420ebc4e71da5060e1d0849a820f0c5c33083270d9619e414d810703aa12949c2879f0d32158c19085730306075c76790f5028e0bec7d58805100e3da48ba41d78d2a0c840838573062e19e43308327053607542d78449225e129425d81d714820ccc74241838cf20c9c0c187230ffa3b5c3784723900e3d242fb8b0c830719841938679030515ce19081070cf2198418b8327053616bc22385730e43138476e45738cc20c9c33c85710ffa3b5c2b986f1a7e642ea2b8c3270cf21a547a48fb11ed217dc59c8ee5160e22bc456828f12f20ccc970452d8bc63fba291c22d0ae1041e190810686ef137c0db85170a321c6c1e8823180d210fa0c1c183100e2cbc58681db8bee13a436a41d78cc20c5c1938679134e201c0c1c5730ff9041e0eb81830cc20c5c193867905361af42b987fd100e241c4858b2f15e2283422484a109ba1f1c1168231255602542ef87590eae1dcc39987870fba3b5458b84650b6a148c10381db020e0ddc1fa872301a61bc20ebc1830cc20c5c33c85730fd2075c39081b70a5a0ccc46a84310c6a423c28d452d836e40243a492dd05d60ba421b843900ea486490b8011108a224c370852d11cd235633c86610ae61ff41938b391e911c860eb8679062e19840c18573064e1b2c14d86bd05ea1c841f084310c02379495e86350826170c2f08f1f11aa09d41a385190a36135424e8985089225ac3e3899a91ab18d41e483410e9206e40dd80b5003e485c2c283a68e932b541af41d78cf20c5c3308183064e0a6c13f93a303ae27a2390c7fd0cf240ac36a85f712f115ce193829b1dae4dc4955844913d1060e3908661062e0c9c14d8183036e0d4c2b9866111aa2ce49ab89388ae718043a441838e42198418b83270cf20a6c2b98ad703060d7c17082b50b5e4e146a7879f2345060e13f896b127208b40c193fe95af)))) (q (q (q (ReplayFast.packedGroup 6 0x112436482508a7f16e41288661020e19e414d86bd0d9216d457b85b30f8e16dc2908b5d16d219bc2f085790a7e3bac50a81d306e60c6476a93a908c91b26004810727aa2cd22dcc009020e128459a85b5a7aa09422d9c251020e198433c86bd09420a6c57b87c716ba0dde2f08df684a3002434a837703aa12ec25282510b531384757425184a21124004810706ee0754252867916622b447e38b230cde175c21280931656111c34a84bb0bca0c842d4879f0d424d247ee82e1020a20e22d4c3210bca14945988ad1084a1d5c2d48e63126a10ec5218edb206a051c11487b28b530c644f5450982c6332a128c25106ee07542528695001212ec62442518b6a0ddc0ea84a50cc2041c33c829b0d7a1f7437d936d0e621e0c2b1846506e614245b785ad04a114261bb81d5094a198433c86bd05361f743d185b51f8a4db434a80090976041c2d985090cd617942d4450995ca2d5c21283210a1206a40ad816f02e237546cf9287195116d61bb81d50d2a002425d81070cf20a6c5988b350d7a198425285ad164619bc2f285b906421dc43d18ad10bae16a42da883b183d16a625286610fb61c8a1bbc009020e16a42238449166a041c0048695208e0ddc4c345a98012041c33c829b0d7a16a425086c90a42313426f8b6f15ee2da4624850b187e108458a83e10c0e013c209910724722e3c1f58c308d931af414d8679020e00242d484a10cc21f7437d936d0e621e0c2b185b308ca0dcc4e7825196de2bdc5ae85d70cde28542a0822d012a0c6412845bb8cda46322d4cb3516622b4426f873920fe2c8a22cc7870f3e20c2225c32512910026004919700124254225845900121a3c77c86d70b8e3b340a389a713464fe44a6445997520022225c0090b523e121c2cfcf0e810b962f29360849f269c7e3899a8013041c172824f05ca041c4d782e5020e285457b809500120e14270939f27e10e1618c822d0cc2041c0db83850e664b249858b5d04fe17848738de516d22c5429085f327cd0e160838923124219e414d87590fde0be449a832314ce0a3c4ed835e85ff0de454342e5a7aa0022167c56720ca45fc7ee41e78bc6137c33686c08013041c00481e7049f137457b41e7820e00240f381d5049e2bcc270844a849f138476f844b231e2c3a0e1c6070385079e0f3800905c9079e12782cf070a002408382ff0a4a19bc0f384590542116c0db844f1242248c58a839f25863d74210850b243637d46aa816f25a2331a22dc44f07c23b7c8de850b21390bfe17f82cf070a0024083867908b619845b485210bd215a434c8a150fde4f9c58a445b820e002422686610cf20a6c767814716d215a434c87e9142a3b5c85142ff849e00242278107093a0bfc3488491008e19bc490839e85ff041c004824f089a0b3c1c285d70cc21af43378b690a4217a450a822d05fe051c76685c107ae0f942dd93150e6e442217fc29b0d7a08b404a82ff0eae1d6c864871708b60612226c3191429093e004824f05cb041c4d7424f859e0024083867905ca12741278b5c85cb0b3c1c28009020e2d742eb844f020e15bc990932b162a1ea43b18ecf237a1e343e7814716d21d042f48a6705ca185a1c2c009020e2bda167c009020e2dba004c00909b2273c0ea4009889a273c0ea8009059e157c33c84a51f8e041c4ce42cf8012041c4b64009889a19e408389cf03aa129434a83210cda00242eb84251f8e024c5928384801319b40048325089a19e408389cf03aa129434a889b112e28cc4ea822d0bb20c641678ae50d921494561882f0846024c57642cf820e19e42b7883d0fde1fa43d68ed71df61ecc9cb8ac28013113414d8679020e273c0ea8695064219b478280090bae109404983850bca4d8444c843b059e0c6404a8ca705c74b4404d83e71d990b3e9b0844f10962824348839f059e0b8c953854f021e126a44ccecf25a2226418c8645012a328c525833314b522664258a090c0e0b3a1c2c44f11da23ac5a9852708b20e7c1678f5d05420a7c2e381511dee4b9c80a838506e100261908f05089a041c4e781d511322b94364843b1586108c4ea8319001239441998a328d93041c22689cf03aa2b942f2889b11320f847678151029a1b241cd89d5001228cc791c0b316093c16226829b0cf2041c4e781d5094a17542b78fc7107a1fbc3f487ad1dae3bec5618ecf028e0bec18c89d4939f0c847c4444d820e113426e8af2889b041c33c829b089a075425283210cda2bcc507822d063202542ef89cf16ae179478282ff028e3b3c7668b0f08760f9c20f809b194d273e3308379139e1d5c3b882ff150e051c7678b0e8dcf0f643734f0595e61d643ab87330d424d241708105141e0b0c116831922112a1e20f9270889b137c9608af320fe0e0c8318b5688973b7c21d8ea708461094561424f9f8e2bda0f3c66f053e1162049c5e90ad22a1a004c3190bb208b433c8325126a0a143ac87570e661cf42dc824f04961f44226844b0126079c0044efb8bda108c30b4ee5866e3eca769c6790ad24f8c83c8fdc9d071a3c32d849b1e4604dc8b481128b73179433584a50cc21e1c3cf85b89c2f158c8304be3934615a44d34ba98d1e2b5e19b86da950f467c7ee49cd948a18d249ac29b1ff91c8e37d87e90f0616e69ad8fdc8b6719842b787c715e516b628f91251079169e11782f88ae7) (ReplayFast.packedGroup 6 0xde4998826d0ed93dce2f588e90cde19a433686471ee620043d78f7d15ea0de441d85630aca2d943038e978ab20ce474b4f7d8cd219b45884f798cd219b45b54f618cd2070a782c5630aca43d45b24efb8bd61b4a731ce631d5b19b433489aa9d4b191c7704e6b81ce10fa731c6690cda191c56b8b709ca30a5c1af4c3f8c8e2b5a29fc333187e14fa70bc3c9043e168a6fbc607238d37563268c1e8c4f189c2e84d9f876e3f0a6acc39b093532a68f682c2994f0c6c1874c4d86620c6c8584c498c1a1b6261fc2b718630a3c8044c2d80122562611c67520f61f7a60fc32f063646d2474c66f0cd219b45ac8c1f0cda19bc4cd88e911ce475a60fc0091549270640087ff0f5e1e7c4e04aaf929a2aae1428938955319cc73593dc953f00245534a958bda17bc51f4a8b8ad215945ac453d8cce14f253fc58b0c6929c620f83d9210d14f62ff86870a792886332905e938319cc8db495ba7ba21de2128ef090eb182c20947bf810a41623d1c4130f430f1c1d341ed83da256a29ec5e10b1648bc814853d0c5a3ebc359477987a648d234cc3e11e4507b655681ed139e2a52281c60b1d9507b655693d50ef229fc5388aad03da2a2c55485030f461e847628749155e3cd45558449093e135c34286988a0729c455484250ef229fc2768aad03da2a2c1f0849f09ae140c2728aaf0c163cd455586851f8e2a7c2f2866b25b6104c8b983cb07a641823bcca7107b2107c0f68a8b09c60fec2768aad0ef2135424f90870a062a7c3d187a10bca19ac3c3879f1d8a20c47a88aab155e4aa48e1477994e207b4545841f09c60fec276849f09ae3ab475283778eaa0dda3a4c4e50cfa3e4a364c3371fed101619b90e287ef02cc5e18b05085a0e9a12fc6730d9907b62028a950e92113c26585c103da2a7c43a88770d9107b628f8405152a2ea455786bb04be07b4556866d14e227041ec85db06f2137404a83f70ee21db43ba87630f7e1f54425823f0ae6137c510440597522abc12f84e703da101455586730d9a200c3758a71083e136c2528502880b097c0f68ba9155e139c202849d14e2135c0eb826d0f411016227868b04be2ea455784e703da1244538838707b2107c33f84050ef21b32510d39d155109b67628f7284bf29fc1368aaf07c22ab4227904710d628841958a9514e23b3c43a8877116607b47b688010e7a1eb4611825f1552109460f425f87c218042f1804f0c66174404f827f0452097a611c1ed27aa10745388aa9183f175c30e8285138121ae307833317863c8c43583c522a650042224b8f846640d25a9c4310a3509b619b826c9663050403a83c707a2105234cc6610f0e1e7c232883d0d320dcc70b8a9e8e93137c55641ed83da2aa42f585ef155e4d9451041ed8bce07b451085f91f0a2aba0f6c5e710ea21dc9b28aaf0bee29fc0598b3103da0f8499788b316ae08cc8ed833320d107b65989365155e17dc53f887510ee0a2c5a9874903da2d5e05983e11dee0e6c5824b53a6ca2abc2fb8a7f016621d443b823325120e6c77b4b31a6ca2abc2fb8a7f0bce21d443b8b2b81660a3c199827904e6069c0e5823722164a22576c2150396098c0f94ae5889e411a050c0770141292e08c81130d1645a2521c6650d8128ce71a8d3313cb118471749db890e10524cfc0950bbe267a4eac09b25a208ec18949b3873a1a4a4cec52527b10dee1dd837a930f05bc98248ed88624af244cc0c522b9076e33e81da9097198c87f454d8cf6153241dc6631f9520e6020915e905f197c83a425185d209423f4c33328011f6e2b38b568eb74e0c06c81a48e7335646fd8d2902fa322a39bc9351f9e4f8a391c29b254224d237dc4df0df61b047c386470b8e1b5a37dc5bd0b823ed436b46c98cde4b04266931503be3bda2dcc33715f916de08b801b017116ce08b801b01f202e40d145a9866e3dda29fc3331ec10dde1e8843c84a3087c161400984a2135400481070d7a0ddc26e90950b7641445678aeb1462148429f437789aa13742dd8af6846301c4118425186ee112400486790d2a16a425d81d5094a09442d98acf0b6e17fc2528679212a414436b8b291482191c16781e91642387c2f08f6503f116de56784a50d2a12ec59784250bae3a8c049843b16521a3477045b3889219b41908b251f3639bc18c89e513c63f1c4e545ad8c8e1b5a2d4c00904a20ddc22489cf212a41445948a41159e0c941178c5103d217d459085a90eb21cf43dc825d27c61d4c13f8b2f0ac617fc91645a9926a11a618c89e886ef0ddc290825120a242542348a59064a30b419b89a288d3148428f8321164a308c18c89f886ef0a6c33086bd0cf21bec3c1837703aa129423481050fb61fa434e8695001212ec12885a905c216da29fc325248d0dde14d86610d7a19e42d987db0fd24ba41708fc5020a4db412885b70b7214fc2ff8ecb06ee266a29fc6bd053619e412886610fb616cc9b686fb0f06128423285631f8a04143f492e905c20dcc2db85b90a7e19bc4d985410b7a16b47658be28a7f128433c829b0d7a14fc3028ecb133516e625086610f8e159c84a8aea8b6f19b419090f1058e16f432986d68b6b086c1b045b384a2198400489cf0d7a19e414d87db0f6a261419b8ecb229e3ecc2ff8a4116524f8c59745ad8c0a1a342ad8ef9226d14fe33092fd27f616b45a842518a7e)) (q (ReplayFast.packedGroup 6 0xc6c197835a9557002455a48878012221a476ce6f113737e40ba8cca90db002455d483d831649921d0c24f0cd2070c1d0800914f119a630285ac8ab3002453543a1874219a419785588cd3093c4b64559849e15641d0c3311f65060e30383a10306065420d45599136225c780896c8a7f19cc41e424f849e19a43268c1f038619cc474851f0cda32fc2ac8a771506176c990853e8ab332fc3268669183e15640e1866d03aa1f0e2738a828a7f0f64559853f144e0cac3e089c68d3f041c0f646698386041c1f0864d183e070c47486690cda197432587c3156617542f5856f11da2a4422d81ed0d3e0cac4368a270f9e3cc45e148ed8ce612847e38a768f87192c76d83e10cda1c8447681990f852aa62728a908f8719b43268c1f0c960f843908a770a7e23b45139107138e0cac77a445ba1ea46f422d94050305093e6ea824e8cdf0ca44a6424f849e070c33986bb11d2147c336896b0bb619bc2fb83d91e92200455587c31c5208b449c466f88de2aa2127c66d130a2ab42ac81c311d219bc336864b12d613940ea84a10ce60de4127902b0bfa10c41f08edb08263dcc49c4aad838623a43368aad1baa268c2b38f6910021ffc3d7879f20ca3b244b24dd5838619b46ea4aad838619b45568dd5820e0cac7144aad8cda268c34fc1c311d2159c339865d0c96191c34f4aa9838623a4336864b0c8e25e44c281071c52094c7b68df710024c1c4d1483da56a20f2378c567234d1a7e88e8f69070e1ffc248879f2119190e30084128ab3190c5548f830a7e070c336864d0ab2041c60f8a268ab3070c08385590892070c25085f90c862aa433986bb11d2147c32e864706561b5440087ff260e1e3c3cf87dd08fa420416883870d3e158c6ea925b03d91566195866d0386041c554864d0ab2307c54845598cda23a40e186730bf21b544009307155219342ac8c1f1559156655486430cda19342ac8c1f14ed15662fe81c30ce617e436a88010f5e2aa435d88e90a3e19bc336864706f220ec2b190f50ab20ce473d832f138e2a0c11586f09f07070c0ea84d90c9619b455487210c9a307c0e181d51e5a3e0c7c3c10715053e0e33985f70d9a200c37581d7020e29da7bec10715013cb625281d49383041c55946438c9a2aa460f81c311d219b432e8107156627043214e978bba3cb2555c51f0bb60f64796893895533df465f81c311d219b432e8e970c862aa485f8aaa955319b40e18e9727ba269a321cab327ba15bc9a18aa910021ffc32187af0f0e465453b4e97997e19b44b090bf0cda2534474866d038642fc18d8f8312d60de42fe86730cde191c2fc86cd10021ebc41d85631d2d3e0e0e1867311d219b480b86cd10021ee47c18a3125722baa7c1c1c30ce619b480b86cd10021ebc474864d20ca281c4ea8f8a9557070c474866d1f0620040e188e90cda17e43d689a70baa15bc55586189f0720043d78a5f265628c27bec4dd1ef927064e093dc9efb19b44b54f618736104a782c3e111d93ab61ec89d89cc719cc9ee9117107925064a089429c53258485f894c997f041c0e142ffa3220bfa618c49f22212cae1218e28907f0c9c512453f836e14fa30bc095197d0ade1bc85db09ae0ada11fc6472365070e334866d047e070c5b885a91355070e334866d0386298c19586690cda20fc55b81c314c6185c35d88e90a3e192c57a83790bb63ab40a98edb14222c4404a83d9279213749c94a878b3e18d2373c4490dcd280e3258647093520fe33686690386298c4748a87162220fc5018b32907f0a6c33f866d0cd2070c53186bb11d2147c32e864b08921f743ab883f0e812a1e14d867f0d7619b433488e90a3e19745438b33089241dc0ed4a878cda19a40e18a6311d2280e7b688010ffa3b5c3a081471d9a0f5c4ec8af48f8b4ffc50841c38cd219b40e189aa8dcf127c232463f88921f12180c6bb0bee0f643e18759100218fc17c42b7883e1b9a0e1c6690cda2bd450188e90bb60de485f8ab70c2e1aec11f851f0cba19fc14d8301056e27c40e143018cd219b485f8ab715ea280c14d867f066608fc47485db06f2185c35d851f0cba30c40e1cb4b06023da45b287a5169613942738b3303862c42180c4d70c06245448b88010ffe1ff43b987dd1dae2a1c224830116222ccc0a38b2a940719b433490bf0f230c9c55b46178cd219b430b8ab7063619b43348617156e1934114831302a626aa30bc66d0cd208b450844818f2212022b9c6bb0536280c79b426d8aca268211fc26d1cc61aec474851f0cd219b45b585d50bd63d845a58af506f2185c588842109ba4cc437387710eea1d8c3ea884b0ae608fc50846178cd219b43258af50d7623a428f866f0cba0f84269861710021ffc3d7883b1e0a2ccc33e844913561f740a9829b156d185e1f084d315ea0de42f58915122e185c599867d1e9226ac1918f01156e0ca45318f2314223dce9688339012a330a30bc3e10bd61754782845b10764bc45b287a90ec619ec7b487a70f9e3d5c3e4861704aa0e1c20e932914c53d8647486690cda2dac2ea8e630c9613b427284e713562ccc5888edb1ec23c141f0815316ca2adc7b988011ef30c9c7b44f738bd6192c32387b90f5a1f2430b8387083a104c24d8415259a43923b6c49f166509b6334866d04da137457a426d9cc63de47b986690cda23a457a85eb0baa) (ReplayFast.packedGroup 6 0xf447ec84c496d70f447de49f383aa27ca5afc17d19192d366fe8ea709f23ad25a5cdfd1d5e14047534b458b7a4a52558cb91175a05bc5f249a589fe13f475148d79e5a1a72444c5950b2e01d2438c6470c962c2a434c88511ae21c402c80470082017c4d284af0cca21a45588867156a25d427486fb11112ad621f850b27392ac633284150a161b042de9232934b016c02f84c1110a235c43880470086137c2278f330936170432386c0931f341c2018e9a92eb3aa475083ff1a19235e276805b008e010c02f88d7089e126c488c68b0989235e27688d380b6017c25e48c18d1e113c58548bf87c2263a452ccc71b5e058c6aa425f8bee097a451c6050d1a4cfa40cc3c707a2104a40bc60123551afe9608ef725891a862c0934488b700d491142cf878e0b0424480230745060e4d28183059e116c3508909121a475c4d346a1863a1264350815315611a8698084df0d42139445f88c11dfd1a8646988d71dfd116e22d89a889330c747c4445b9222243c8eb42cf859e244448789a9065e4f82167cb450d7e0f847678edf093205540ab84d5131a206440b89a71ea6259c22d86470ca619c4348868b22ea08fc79682cf132e179435087ff1eda252411a90348d431794350934905c2041418e82c688b70f8424c89671d9e055440b815710323d4c22788a5047e116c3399175059e265c33588a2914b1994451cab50cb51afe2278b4512ea054c9d288a309ce234c46b8b470d7e0754345823e9147054c4518b0d114a0c7477f4975931a139c4ba4b459696137c5a28f271e660c147c64b4b934e2cb6484832f16592d1626f8ef2965b269c48693e09617010c023849a95df22944518026956b21ec02382a31dfa21ea558c98109ca26324e1c98109d225d243dc65325b121ae14e91ba8307060c55946178ea607b20c1c87b134a2ad40c184df258221ac54684e912ba2a04999815115622a841c189c314e64b4426e83790c2d2ac626f904708ae192c96085e5202121ae0c181c309be416c7994183934a2ad454b84e509ce2a34540844f1d9e0f845588a9709ca2a344ae84e7150229cc0c189c325a221ac04a8cbd0656288a558c9a5156a2a5c2728a8d12ba113c2738a8107c23b3c0c181ed064606640cb8333144607a47b488010f7215341c3849b082a124c34583d1242611124d2c9a5066e257419889a48d7f3bfc7ac86bf1f0526964d291c915622bbc4c686fb134d2bbe27189809563487c4ba49a594162b5c34789a5151a282c2718a970df62aca505c1531f52194c32c8ea4934b1b6c36e86510b8e182c269897502a62a02482c47108ea362a481c047240d1e96195894a8a0f0a74653423f847e2ac4482890323ae269216ec319012a0b741c7423f8f4a141c1c28b6d047e139c58589a51d9e2cb40a387fd1dae282c1c2832716d91e961c28b6d064e08fc57784ed0f4a41b458547a5870a2db43d287fd1dae141c767814714170e3c5054b2d8a0e113c1c28b6d07c23b3c0c18f7916bd141e11f8b2d09da12ec11f849f070a141c5b64ad982be429a54cc1972285297622783e1030630a21c2c9a5066e42545af914f14ba07a48e486db0dba2cb432885c70c16134c5858147070a1a021c7c319215108fe11f83a0814b015437a876b0e0602941c7425d8bea097211fc23f09be2daa11fc9a515322db411f84cf1e4e4ccc1f38b2d15de2c2c2748a0b09ba025404d8ccc847f4b04482890302a63bdc558814715322db478390d9064e29741198ad9099619643288b451f5620147b48f4916d62d7c2f39317257e179411f4b45a7fe282a56cc14707c22c2c2fb87eb045a282a54cc6fb16d529260b78ca2931f182c20d42db864a0a6c7a0893505b609fc18b92ae8cbb1dd473d43a18cba2a644c789f307422d324f9c65d15320c9c4c7c98f168a4f545a5498f93e6263c5a685eb0cba2c6454c498f9d2e29244c78b450cba2a644f98ad90536191260fc3c5074d1a063408c1e931f16a44c74f8b8386172c1f393509f074d5426945af889219f42d74f738cf61b52391c6510dad16ae341872287f33b640ed43f387f216ac1f94f6f8a4e14942cf4f3b864e4732798c67f23493a5e8a7898e9cf7147c35e822d27b51be628f85db07b21be2334c5610ab60db495b425d864a24d40f48ff904b9197632e831b053a19a41874e17843e078a626c2a304720c5261fc1c32309307e2f98f3a91d30a7460f46f187ca0dc2336c5ff1f2919a6197898e8cbb054c4c743a18646413c1928a48849f00244aa423f9bd6158470b855a838708fc1278e970385093e334824e8387070c62684a10cee093c474866d0cba191c7c783a11f8e39ea1d0c66d158108fe0e18c3f0cda0e8411f800912c108fe11f824e8743197447481c3189a128437883fb049e19b43238f3126420e82798c4a1212639ea1d0c66d07422baa61fcc3f049d39ee5b086f116190ade28f82b6989b39ec626824f038619b432391971ede425436d83231df200240f683dd138d39ee33681c31cf63bd277cc0091565313612781c30cda191c77c8009189a289a77ac00915213a9697286de9d2f3a9412746f18cee0e2c2f986f09cf731341274df78cee3e726eac5f50a9132fe28f8e9685ff176c41d84d705fd2f0e2de8412838f071c11e424f9786093c33689ae978719b412781c30c9a002460f8aba955b))) (q (q (ReplayFast.packedGroup 6 0x25962e5865520191b7e5c880cd015a2b145ec8bb7187630f40db856588e60e0c292897f06f2259218ac139037902b602983830192030c607856517122dcc6178b67171a2df47368b8706ca151c0568b77062a2de407786df0722106466e46df9cda2e1c23c8b8a862b0e0c7368b8706ca2a7c5ba8b8b08f249043ec40ad819215946078b89185e2e340618b7316ce2df47368b870a8e0c540208ea501590c561c185250a4e00d418a88dc815b15940648c0f01862dcc5b38b7d171230bc5c68e6d170e151c02083830c9e19542e686570a4a149c5bc8efd006604c40568b81062607b417b8b83033648942488b6b0436265418ac52f16f502b677e8033177a15940648c0f01862dcc5b38b7d171230bc5c68e6d170e151c1c18f4116f614bc1a2864f0b8a173432b85250a4e2e0c18a81ed132a02b436f8bb5149d3bf6064856516f21594064815b16e915962b280c323d62e82736c40f0a4e14a48a84c2f87a630ba608c3650719303e0678c0a97d307f4107820b17d1301e1da86f697d3149429581e317d1240606c890097eb0894760456581a2033c5fa8565180d2ef60218bbc97f300fc01e8bf897ff04ac6084bf581a22ffa3c0cbf50f02303a5eacbd50741343e2ea8e6c987301dc1434bef97de22f2617c5250a4e30ba61ac511182d30ce1d99290985f18ac7ff4c21843209da60ecc45047e306e62a8f5918812ee632786550cae19247c14bb5865207fa1c1c38318650f6e1ed8bb908e211cc5da4bb9986a11e45dc4c19826643f260bc1410379303606e81bc980b01c40844c03831206f25fec64f0caa2fde0218047092d2fb61e891ee97d704f41e884c297ab14942938d0e977b03c47a94bb38b7e19243604a9f80822a7a562c5270a52307a4f0c9e1012a2b125d8cf2d09552e562e285cd0a4e14ac5de90b5031a062c13c81fa96cf08541348f6294c314942958e16920309ac90147db832a41ca2b2c07d20750c3610c8d0684eb159c2b2823e83ff07fc609830d05a6149c2958a61061a0c8c0ff87db18aa17142e685250a4e240413a828f14b616623c0c2d917610c363c0830d068a30ba52dc64f0a4a149c3248efd0d652336293852b042a07da456c8cd17990c361868a5b0f020c5c2938b690d0642fc55d8a15053608b417c87590f722d9c88389af0a4e0ccc4568c0317063c341218bec96cf14945ae852716d217142e685bf04ee0794480862f1eae2dba54fc0330a5614a404280f3004d1f6e0ff864f0b7e19242b18fef0d661f6a186c30d14ce296e19087809203149c295821903ed1e063c08c1703fe193c32a86570c9224045d982c7219e065c7c1490183fe303432b85270c920b5c5fb8f0d05891e0618686490b7e1e0418c86c314291e063c08beb14511e0632486570b7e419c4e486c30f0122b62e285cd115923364668bc8879f16fc8f1430d8a4e14ac12981fb18020c340f4831b0a4e16fc32486c316d10c361e785270a56094c0fd830d18010f3e480829b0a4e0f3c18b85a70eb21ee43a98b690b7e43c21e7c64f0c9207fc1e786b30d6a0f5417a85270a56094c0fd85bf0d862a7c1b0835902820d040c981b314b607a45b44a5b8b8a172c52d8b9517fa00d422d821f17f2106c03a840311612a7e32481ff0cae3d0416243cf8a4e2a7c12983ce953f149c295825314c307ec6004a5b83fe195c32482c49203149c295825303f63004327864903fe158c35982530a4e0f3e0048b66861b07b40f48a2883ff07fc62a81ff0b8a16fc52d8221079e0c340a181ff0b8a195c29285bf0a4e1924176939b0fb618b414a83d11f7224047df4a5b8c5e0bb43ed43cf83fe315460c8a9f06860d3c0ff8c0514b630041e78c2e94b714942938a5b14c2159452a430d83fe193c32486b1061a306a5b3cb6703d2299254fc5c50b9a0d3c1a18274861b14ac29281ff0b7e1714317829303c6195c60285cd06920c34324862d0c9e1ac45f98c5517aa30941248b91153e0bac9428bd098371f6c62a43838a4a14a41c14b6398362f5a3edcf790a4a149c11f87db16c5306e5e4854717c12fbe5f78c549833149c29591e896b713645a74a9f953e2d6a5f7cc010a8e30e25f5c5cd0cae14942958649225a0c4a5e8cc55186614bc5f94bc18296053c7a94ba7974e30221e7c255181507fe17685270a4a16641128d070b3e30649ea83d507920eb430983cf0a5607dc2e285cd0cae16fc3198e1706aa0d2446c830d03fe2e6650a878186322aea0ffcbef17a2308460e8beb17ee306c09680d1007a07fc02a8fc30f020ffc2158b99220e2f025d2d21701312e8e5d2816f02ba2e8a7cac2251a0d3e3e1118f6e97ab14942938bd5140130662e285bf069e18ca602c5c50b7e3f021e7c5250a4e08941e74bc1970230641f58c1c879f0f3c2cf48e391c62eb25d2cbc117492f56509856714112406480856712392f1e5ea8bc6961317a42f68b08974f2e9c2308c049f1b2fcc60582431721040e32786550cae19240c8818d02053e26292852700da01ac2ce4f798a4e3de42b7856516cd3de6292852725be2d6a7acc61518153d06292852b223d3bf635a83d51ffd3a9607c91f09d2f484c73dc3d1088534360ea83a09a0f0f4c7b74ccd8b8617243174ca783864e6c8194c29985236540b58c8c985305840bb8c7e96bf2d7c695817718e12d7e0b98b5e96db) (ReplayFast.packedGroup 6 0x295c7dd86b280cf17842c5929680cb04a42398bb11fca1f62031c4890582008c1d340619cfe32dc1f58e7880af070c1a482c3058e086c01bc1c903c500d62c1862c801f443c976835c801b3b5c49a400b8bba003c449824110be220c1178035126a1d6439988452616003c422824110be220c01a89350eb21ee40068921050a242400588e7006e1a3434388fb2572245201bc00f001a2484120885f108a0a144848ff5001e207a01ac00f11060c64422403384560c6498586ef126900c619e8a0a801f0c840198035201e00c40078729104e0b94019806500ce4f542d18841106621244128d5e8063003c19085dd104e070c9cd865321e216f436c803500660b0c1a5806500ce0b949ea85a300c2015c2228241052e018c262838502e22132007c321006e39740188cb1006a382402b82e504820184007806500ce4f542d181f3052e111473b8e131c56399c1f581c090ab38ac64d82491c09213601980371e26372468e84611b892126120800f00ca07cc98d425d845e09721c2c87900120e12413c00d110e246402b82e511d60184032806727aa168c222890f112e15bc5bb405780ae209c2f18a20905b07a434045658aca33fc68083fd19f9209e00682410df62194487882d112e01840328849052e0a14413405780ae20b6172800d00ca018c03080670df63efa02bc00d00ae1bec48c4827806200dc58f40578df64f5400682e5006600c401b806500ce168c487856f00ae3544660817b0642396a412c56f0ace23c202bc00d06f2225a008c601086246aa006c5dd00ae0044006832b020e21e4412917b10e5015e02b85dd110e00342fc8841163221f202bc82700ae00441208061006a019414b8e04904f004448488270019015e0088909001a015c413c2851089208e0b18d9880af0034018882319362114115824900ae0032411c0610022090403282968e5300cc01880351a5a09246384011a7aa004418b8033006a070c1618eef05da220c083891480234f5400680110456015e2fc85dd235e220a008d3d510890036120885f27aa0034120885f10aa17ac4118057063e004202bc241104621542f5800d038600cc01a8eef00234d5c426400d8386090442f8033006a0c5c777884d020e221c42b400b80ae003400580110dc11a862fe86a08bbb00cc01a81c306363bba122c3232135090685f8241048a221c441452d90021eb43bb424596560914394832704820c5c41392ab1f56201441685dd05ca237c2968f6911b920b618b872925561d643d78757053619fc12086bb0a3e198c3ee8449105a232434588931076158c4bfc1c3212120b64438240904f09044438844848b25fc1208245108a20cc33286c5104e0de426f88270c26018401b8067105a11142128e92848b1ca41228f3a965709040198035201d25fe39485eb062e0c849ab8844906721141728832923717ac30c48e18bc6290a447c5df1ebd222e18e8f80910f00cc01a8b728bbb00dc4738fed121114b62c0852c848b2b4c39442418482091441342418482246a2b9c67f0ae5090617282451116223c190865f0e5219cc2ee82e5006600c401a806500ce4f5416188870b460b842f5856f230246841208243195d221e9ea90bf12fd09163948033006a246c4438379048a210485f832110fa0b0c1938319006200d401b8e071c9e32941a48b2a848b091400490bf104909161bc82e50e5200c401b806500ce002485f93d5064221e42d185eb0ade4bcc66082451cb5221e48d82e511c242fc443491b922a42fc48d4b77806200dc52eccd31d320fac755425f94ba3b3a0ebc1d71dc6097a5bac4e704bd150e2f0854296e70c8480747298e523c243948033006a0bb4161832112412c7e1bc8095192d1ca685f90510e512b266338d2102ba3462527c0b3251209f2284cdb30a12355a4bfc00910f1246e0048882910f0024439c87305ca220a3afc6750ad23f72394c88712311c96331891a8dff0e9424d42e58cd60b921bdc80f09d220320e0c0cb0486070439487250ebe1bfc1bd8005012d259606c93b491c708641e485550b3922b601480391e311bce30a83bf0de51e060e182ba8dbf107428945658aca3a441ff8e8e8acb100c2008e8c815b1b7c88780ac84d70e0c1b988e2815b2e442b280ad019603045cb864f0caa195c324826b153e3e0a135c0cb07060dcc5d340ad92ca159466a8ac51722030405680bf07060dcc2928527185e1e044668355175e2e4c5ed8be117922d8c5eb82d908ea2f4c58f826b178e480c15c8ba28f0302b446688ad0f022efc16b8c008f0323341a6878092cb25945c8456597220334620897f1722032c0608b971cda1b7c0a083d10aca193c32a849b097925fe36f8565172203044bf8e6d174125fe1aa8c2f07a2193c32a86490d66126c8a446df815a2f922b2cb910196030406680ad0706149c2b286df12ca1444562850b175e2e4c5e58bd717ba2f7c6178b6708f20fbc5b18ac892cb033462046df9882193c32a8511172639b424d45658c9e195424a8b910196030405683830dbe15944bf8965175e143c22e8bba92ff0e0c2938bdb173e30242878c2f16ce0f6c6218bfb07de2b224b2c0cb018202b41c185250a4e25945c98bcb17ae30bc5b3847516c62b241bc8b1e92cb0e0c287845d189d15965c880c1019a02b45ec8bb7173a30ec4b285651879)) (q (ReplayFast.packedGroup 6 0x36141f58c72906f31c41f58d54903b087c11282c8902f074c16445798af24f0240ac2c5053e07ca3fbc02901961bda255c12309563f9405841d789ce075a3f9c5c10b8e482491d47f189b227ca3f1c5250cce196a3eac31b10f51bce10786f2867b0cf486f47a7865244123c4c3590f0b086c162457b8d1215ec33386b28f0717c47b94771886a30da340cee92461154e2a98f0c8bc706cc0d7807488d7026c04e801b21ed079e03f8158836b08c428a41b1836206d403a41878fe63d547a840ab939e079c055891f080a2072055c1e7030e273c23588e521d2231c2f186810ac6164c35780aa8dbf17c41c584e90fed02ae4048b1f037612dc25c849d005e00ac40e8aad11020c9c05587b50f6e1e143ff824103b613544558b830a3102ae40487df0fe61d4c0f288ab01562172340c49d0cce00bc01582ed0d66210c34087830482135440e88430ca206dc5568881064e2b4c36f46fb81be0a5a36fc1db1dba22aa340c78d103a06dc55693ff1101178e0f38187139e11ac47287150be2158c2c5890705da20740db8029005e145c28d84d5083a22441f985d70ee21dd43db87d50ea6186c42e827f11a902ae307807516e610cc05582770b9e105a23bc4af08ed14d619586808a630cbc5cf446b939e11ac48944778d1646fa235c5e3030e1a0c4e786630bb600b401785350f621e2c36f85db005e00b429a86fb123e1ea43d382ed0d6e158c3e483870be21ec43c58ec5005e00ac3c4885d0a621f8c36a88c708e211dc23547898f521e9c3a985630e2b0bb435b46fb805a3c24954885d23e6241a36fc02f00561274257846b0892231a2f1c9cf112114c619390bf11010fd624e851683cf273c4894187805a23e40c388cf09be079c47a8665111a1b1483f831711b61ba441b41e787ea23fc0f388ef0bd619cc47c8187119e137c017907f11b62194687849d0dbd079e47c818703ce233a0c3c4d9111a0fd447f818711ea178c44f867309da23e40178029005a14c43c4878b0f5e1dcc3f8884b07e63f7446d841d084a158c33585e51dd623bc91c88168bc700a4017841f16ea3cbc1f9418791f200a401785e30e2a061c18b91cb11de10941f987710ec60c5c47c802d10962c9446d45e391f200a4016802f0f5e1dcc1f9841d084a107c477889f0bc61804316858b1096236a0c3c029005a00bc0158187030a051c41b899f0f0e1bec76a87350eea0fcc28082408df723e4116822b03da222c42943f587ea23d43438ad710290fd647c86fb119e223426d83f50a6300bc0158f2d04810fd647c86fb119e136c1fa8317005a00bc3c3899f106d0fd647c86fb119e14c447a83f511de178c2ff8b250d863e1446d8647111a22ec7708a71113d14c647c86fb119e199434386c3164a223477085bd11b6227c7c28a7111750fd647c86fb119e00bc01583f511b6216426a888d0bae10947969339210a09021fac8f90df6233c014802f0cbe14c42b787b10ec61ebc3ba87cf0fde0fd46fb889f11763b7c26a888d084a0fca005c00b16d52f1e0058ea49783002c5e041038016040a5b6c00b16d922260058888977b002c7c549038016240a35fc00b0d7d273600589cc8a7b002c29e4b5780162d5a31bc00b0c6d2cc60058b309777002c5e74bb78016420a1cfc00b073d29160058a44976b002c77f4baf80163bda5d3c00b25852e8e00592e6973f002c7804b9d80163d725cbc00b258d2e4e0058fd88e8b002c3a24b8d801649ea5c4c00b24e92e1e0058fba9707002c9064b818016474a52bc00b14ad2df600591ce9167002c4594b7b801644ea5bcc00b1ed52dde005903096e7002c82a4b2b80163e9258fc00b1fc52b9e0058fcc8fa7002c3e947f580161fd254ac00b1f7128860058ebe9417002c7ad496580163af2490c00b1e3524660058f14804f002c0134075801601d248ac1c3068e0d2c9568ee70586194c14f86b30b16385a340c1e90d01090e65882431c1120fe195883e8d031a047aa81da921f07e485b82190d6d2426257851282371954328864b023523ee0d8901291e3115422783aa91d7002c1e88fac870301bc0398109004607841c04065877a019231cc1410c71239e01f8c3290f70a7465348258cb221ea045c08b1049237e0998c028cd3171c33448dd8cc2434a2d5c3250b55217e32f885e87c70ebc608408f87c6023a031c3c700c5232613489649187114461348978bd62a52050c0c10141224e0e190ac910f070c85242c583860b12165c1c305950b1e0e182c69107062c8ee487d8cc64b22417c1c3105d1f1e33187c690f3070c89640938cea024a439c1c31a05219632f91a890bf19cc95d41eb840a07aa42bc00b07aa088c7e6484d841a230a424c11d01da11e40028fd280cb13d4032484582d205d40bd8dab1bce21069568d4e801f003c65e4833808e010c227868b092d209e0238043089e4a0a412c00b04723f2240fc13d23de207c34584bc903f04f48a042c983860b223c0cf2d0742127c4c147798b0a3532394c00b15cd1b6600587788c733dec26145dd9942334c34b8cca800b1c143b480a3000a0e322d1c06d00d61682236c13d0f01092e2ec822b050a092a233cd4302de32c21c2c0db227902c6091810c811f08dc058808e85cb10942108a7a858338dc9768cce848311b431c84668393002c03a8fbb04461aca0e0c00b01ce) (ReplayFast.packedGroup 6 0x100c6f74b178bb22c5a545ca8b25f62d4266bc1ed15224d4c5524c5fa0c20f5466c499598be2652647c03f191d329e6538d110242347a43ac3a710e9317e0678c5e932b317c06980cb190d231e20a83c719ad035606a89990ad2265219fc33f118e38fa19fc33f1aea0b4c6b6433f85aa0b64707426d85aa0b646de40d58ade09b205bc0d500fa0cfc05b4cad807632b266cc5a10b32087c9b14cd78c16105c20a83df074d1f9606787e499833ecc306906899730b4c6b14c9199221f92657c0d1018633c264bc125192d32460698c90995b00f401c8cd698ef011410a807493d748c48908c7691ff23fc4f54a2b94562dca653c127024a04746b24c0b9816196a54bc041152d329602280749933086c11082c2990333bc3568e3098bf317c06480d11931317e64080cd1b8d2e8e5d18cdf0182320262bcc5f194a03340638c56994b321c0608ce098bf032406880c318bd07760ee82c8992f04ac08f8d128fcb3c0c3f28cec98b7086c11082c8974703240618c5a945b0a7c1508b8d17460dc2515c609267d022611b808904ed1b163098a2b0d8a28b2648c0c519c10f0e02383c300e9323e01c8cd8990b03140658c56867f0cfc05c4c69826a48a2603c03f180d310e06d8c02987b199c7754c3b9fde0a3c2ab4b23826e130a3c4c2e90f1114be2978b228e0f0ffc356870707c530de0cb90ce8563070c158865a986708449a64c3192060f548454c2788ea47fc20c8392982308540f94c0fa186009a49fc32b127d1f8656481750fc1302611f842508462afa5e5c16502d23192564cd8f15912126201884887df0ec41fe884887db100c5e543e987de0fb466783e919850fb61f583ed1d290fbe7498cc707de3a9a42ac97508020ff4682424390aa324412148239046326a602c59907920b348ef4c03879611125f0c2ed06b51bc6378802697bb37f40c08c8c97b337f40b38d2a911b12bc28d46eb8dd62dd23fac88d086e10e43fa872905260d7a5ebc13f01ca1b623c6c78d1d8a0a6c1938f3097a7070c7294bcfa1963db2005c04100152f2e060884897930ec49134b9f81de0ef479684aa96fb039c31583d3087d2dae29d8dea822b03e408a4b4381da3372453c8a70962295a59ec141097921de004823e854b0c84152474989b21d248758c30893f127c3a484e510ed2b6625c8a0996e62352322c3290c891c9626e872491f3183c5044803900623e2569c1cd03ed27264e486c0957b4b4407449c98b82132a47cc8f913912a76142825c952f036403a4a939a56346c0ae8c7094e336bc536c15b1aa929266e88e470a0239123a3c29b0cfe1d1c85d4a4781ae03641af4a39808a086403a4a379aba056c6ff4a09816641a2500c7770f963b148e6484d825621324ffc3971e4527f62f785ed0bd228e24fdc17b02ea34a24fcc19903160d724f6c433085a01d241ac5c10b7a0104023841a8f631ec46428dd302f6348a3d8c83502e21ec24f5d1551d511b165238421146d19960b48cd08a67198c29942a585da199436185bf164a1b149ea87b313d60b1c15290dd0d6e385c10f859d004230124f5c653053e385c80242a58f6647e4236813d00421a2c0f182a500e6143425e47b385da4624161846d21a11bbe37787b293c732b46a0816f1bb10926124852f001d26fe6aa8e9308c23a8a4dac17518fd267e7008cd302ba36ea4b7c06d00e60a5a4a4c32b1291253e23984aa92630b9487d8a9685cb0b94536842314d1247e6cc8daf0c2a36ea489c06d11be134a483c32716011ac634586b091ff13e427b8ea28d634dec35848f9865626c2401c327100523d6017802d0052323a477c8ef153a0c9452648ef864e0cac50e48e591de0c9447248ef927a0c9c4a748e58656258a46dc25f03d90c06273830091af0a6c17c48cf8eb24e52463ce1505ae35fa45dcde31a9605bc65c48b7916e139c272896e9157007c012823c913f067c54980b88ff301cc03784bc8f5320ec3fc87a884df09bc20585d090070c944de47378c02013a375c8030dd62af2007c89f001e0c8c39b8a01126227fc19989b50cfe041c14d8f07225e27f40a383170cca1b1436188ab09aa17044f68ecd15b2278a455c9cf13fd21160d781b3111120d65248d3a801f27fc39b8a01106a26fc19388ab062e211400748ab906a26fc39b8a01064e0c8472b4835906a2e7c498489f937e20d42988930912306ec0dc8891111212dc2888636912306ec0dc8b7d111210dc8e8488d887210dc39486b70c560d7a39bc73713fa438c19b89308e6f1cdc8ea8009137d1cde34a9051136a42544fc81e913f616642b48e25216e07ec6f581cd21c20b144df83170e6d222e117832905f922061f28bbc854b078c17485b482970a940a5830e90f70cbc87947638bea4e3234dc66111ad197e32f87630f3e14cc34d81d305c20b123d8cd2302ea31a2373c3792096212a13ac275230645f218ed0b3063a23a49ea89a8863b1b9c18e8b25216607fc85f85bb220621ec26f84c703a62cf45268d0d110e198c8f9868916851b9e44084d7063a2c9485981c3217e0a7443d81d3111628044de83790cc6212c8f987b114121e2c1ba86e713d5222e26b8425012a222c52a8379109646441f9488b884a175c2f7822b050a4c9c1264881a16623a44b6487b863a21cc8814865a53e399a42ec4d712b5214e03890ae9087))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2620a84830b96171420b4bc189160692183c3071782196a000c00119b92bfe385870f0dfa1c149bf828501412b8627f8afe95933a646898e2e84af095c6494a979c92362416a8e8694cb3aa48a38e38949b362c72582d51d1127de4fb8285149927f626e896a923735740be8cd0907f20fc48d83251571246e41f8a648337329c0cd47a39e963d3448d45298a52149c2e585c50f45263e4c789fd1b2605e46da49fd82be05b46fd498f9bb2368c0b08e7092eb0c6449c48c7803a026231cc0db20e50fb66148dfd199e05746db419b97e22b8203fc613033627f40cd807f027a0fb4641928e8b67339439543ed833601fc09e929d0c26425463a8d2307da340c90d815d123d0fb60cd807f027a184c84a8c75253a306c25d850d255a11b432884cc85df477c2cc427b9a32348c0b5891e8337415c2e2868708da01fa067c2ed06c102de07285111cf501fe84a861300fe02dc0678f35243e42e40cd83ec819f01fc85c80cf00fe0bbc19b904f217233649df40b780fe04dc13d929d04f602dc177c07f019e037409b8ce5022d09ee03f90e320ae31f46dd407f819e4bb403f40b78a3212ea03fc07f019e425430980b704f6441c1f6427b80fe033c13d8c83206d09ee2d9807f016e184c58b909518ea29b205bc0cf00fe16cc13d90370b662f6203fcf35019e1a1c05b909519e20bbc309807f162e0a9442a897880ff415c2e380cf21c60bbc19884cf00fe499c0ac45b38b660d3487182ef0c720d3436d86510dba171c6e245b3819e498430988c7212a31d490e82ef0c7214342d948c7819e0bbc82b85c701ba050481b81bd0a1a133a42ac855131e25d2177c0cf05de0cdc8a7921f226a0692177c40505dd1c6e06380d319dd09ee13d80e10a3116ce68e8d1902ce247a177c1b70975033e067871b1dc2194430985b305de3b722d9d095019e16cc828871b1dc2193c30588c7190633fa38dc0cf0e36184c4fed0511796320c14b471ba12a033c30984bb190631d44fe871b05de089a38dc71b269e14624fec0cf0976184c84a8c75243a1434494cd231a3a05f468c48f3876a1fda137c26f11e51f5e06580cd1c6516ce067914f0976320c19b921f036e4e0c09b85b28a77119c6ed43ed918e0bbe1e8850b1a3d089e6bf8d02819f0bb482b85bd0386033c361868721c6171467e8f35212a3c24678861305861acc449821f07aa167429d8337044e0d8458e8e6b152e315c1778cf718d633846f98def190e37a46b483ed1a490bbe17787d7084224ac18c89528faf24a418c895085df25e44f1840107fa33d2113d0570d0e070c35980cf07aa0b1c32c85c71b8a2cf20f0c81d05de0784113471f98e605bc68a40cfa1c60d1406745658412080c701424b87fa2f22067c3170386415c2e285c7212a3cd48718f090d0e184c15282ed23820cdc1a386b30ac60f546e38ba302024c4c0ac919b0026372427684b904962c5c074807503fa42e484a8f3519e21a5464780cf192e25e42b287d7035a1c7438f874d24920b9c564424b93fa1464265841d0cb20b240e9824a9b9313845af4dc7a1c60d1c5494ba3833202f2067c0cf17452d460ba817118e12c5e285843a8faf21545a8424b962e24e44a6828504961f5c30d4dc58a1a132a6e1cdb71ab6058c6674dbd9ff244626ddc5c7099d33de72f8cf7075e39626d7cd851c3a0b5c72246c585ca08bc3624da1971a0b2a6c8cd191a06363e0b98d1c99a7334c700816f1abd35fe691816f1a39318606180c918c135e658e835e96bf2d7c9bb4d7583d2281a6b8c16f193535b615180269ac74a341af4d579a06348c0bb8d189aab01fc1838158996b32d46ef4d519bea3536663816f1aa9351e6e88d3f9ad60b5c6e14d138c2a3a4a5eccd3f17b2356c0b08d1a9a03072c0f94c8582b605c46d24a6d9a06247c536815b1a25033e0678c8498f32f646808c789a7f2f640ad81731b6d2f665ec8d9495272a4c69f90009a83058c0b28cb09a7f2a4c0ad816f18fd34f608f812b1aed34ee6c68d730c2a3612648c6151d151f963f28c909a6b36046b882d31aed34b617682c49a530cd414b4d279ce636dc0b48cce98f339cc0af8db698db31e46368dd69a47326c6698615198d348602f805b0985347668e8d329a3f214c2614d1d9abe18546aa4d199d4e38dc30a8eb688c738dc69984631c5d345e15284e0839303640e44d139a6618546af4d118af63c32538ca711be9343e6828dca94db247c5368d029a0b34cc0ad8d989a073c4c6e54d0182e605e40b08d1899ff23cc05a85c1003e1e8a65accb502de351a63ec197240131e663e8c79195605746d04c7d82be05e463e4ad39e1a2b4c1644037806e0b1a607d1e10296303a01bc037058533de67b8e651cbe35e44248d3c991f00ec6474c9d879a0da25e5c0731795322614f82c8990701b403484c098eb0f542d08bcb80de1302564cd3502de32723f0c7e115922f2c63a8d1698d705c40ba8c6a98f305dc0b08c78952f088c54b4c7d82ea31f2636cc8902d23642633c12b1e513196035905c930f319c641898718ca06046934c6798ce05d40b8817918d9319e69f817302ee319a4c3c17f130e3222641cc83130e3482653c56f0ad22b7a64bcc97194d33f609b916a99e30f1c1d44ceda452069266fc22d1f2d2c262f58b08981330241d04cd9826e48a25a8cdf319c2) (ReplayFast.packedGroup 6 0x29844d54a2182a628824d6c4490f8d26965618b4889f713ec5a544ef89de37f475784f71d6913f610786f689f726946fc84fb1be913be2778dff09fa3ac2277c4ef09e637e24b1c9ad0012258a0eec2e903b928b60e1844f14592b8e004893c950f17042e3863294c3041c4b0499d97aa2672529ca67064a2aea041d10701364a7c041841693b73574668816f1bfd077614f81dc93a736e466881631ab9243664a8d2f02de3702467cd491b52058c65b441f95e6107c587425784ae095412c8c5884af095c62e487d93b62f22408c441150d1fa67508eb90a8e388a3d4c60327dd1aa6300841a88830f541e8863485f32da48738b5c83830a940e041c98b9622cc76641c185da070432b86490d164fc490d82c914c21aca0e0c2a503820be425a84b3039211044088a94888307240e082e5131907260e082f9096a12cc17281c9168d0a460208047082907060e0868b089e221a0e0c1c105f20d148e441c1854a070417c84b5096611044108a9485170a2c14880748883070417c84b5096607261a9834525ba2a520e0c2a505ca269c17c8827096a12cc172834516e607045b78ce9039107061a28353038607020e4cb0d09ce3a220e0d2dd096a1a2c25981c903820dfa181c1a5060a067a17cc2f9054a13849d842f9854a110427087a905f212d435486af054a138434593a522ee292c181835f24d62a5a3d4c4a71e650c0612c8c3885f312cc345844119fe0be418b868b03860bb43598563054a12741808adb13ea2a6c59d822d10fa0c9c467872486031a2c0e182ed0d6616042b182a509c22cb44e983271dbe1a2c0e182ed0d6616042b182a50fd240943d4800f160608b418047a985fe1ea23f4c6030d16070c17686b30b020a9448687e912d5274e35d901713a626ec5188a53045a0adc76f8a3c93a73b7c11783290d762c1c5758ae313a62b0433d84e70f4e3ccc40083d7197d2c1e8128b07001e2c0c180c5df06012c1e35d82b70f531ea45834b2d94ee2a9476f82ff1505243625a890c85f30c6c17c490d904e2222437c01d10dd0be622082a5062e2aec50a822d135e0a9434581c305da1acc2c08b690ac6248c422835f05360c8c19982f927ee299a220cd19165a0b9415284b50d1612cc18b8ab303860bb43598a0d0ac6243415284409a330a941728b6e965b0b9415289a7054a2cb2486c9a7054a24345a38ab30d160bb40e186b30ac606cc03a8cfd0b124aac8ba87591f561ee440287c90ea61e0c1c38a5f09ce1a64586444186be269c1528b470666297c33f92ab0eb23eac3dc88050ea61e9c22084e704be2c32689c5f7056d33fe03386671fda0ab484b4cfd864e2aca674cab30652297a649cc931a71241e4838a7a85cb0c8417241c9808207225a6cb4d16bd2b761cd80268ab7156c37f4ac399d22b742118ac289ff13fc6a64c7d85aa34e25a6d28d17b10b967f982e5068a0d4c1a792ed169a291c63e8fa1205a33de27084ce98fb372409e91ed226606825a6c2e506a633dc5a684e109e226425a6c2e5068a0d4c0d192ed09c231f227fc4f91aba05bc66844f1969a13c46fa84f31d5113c627884ff1bfd070634584b5038133de30982e507a2454a67ac5c11d9933a62128adc99cb408412a825919d133866b98cc385aa38b2653cd4f197a058c6d54823904634ca516ca2d06e90e461b283af0721324e0b78ca0992337b43838df085cb0b9419084e096b740dc5ad4c7582c6247a627d107206e069a5f1cbe313552ece661816f1aa52d6e04c80831d992bfe6b88d3286ff3f9c20a42e58c260b945ad8c1b1f122ecc6278f9f206e486c9358b5e85cb0dfc1728aff07aa490a57fcaff06fe31d4909903698eb0b941bf92a7027a2f6257fc2e506fe4a9c09e8b5e8f7b1ef41af42e586fe0b949098c1715fe31d41bf8d031a32324409e8d8e9923340c68c9213251e363a63acaff06fe484c1728c171aad2bfe1bf86131dbe3a5a1bfc37f19261aa425a82e514950dfe63a8c930d5e0d7c35482a516b612d434584b305ca11bc93581bd01ba035c2368dc3089e0dfc1f48c91199e38dc57f8d0a99272d6c68c8c75054a1a2c935835f25363642648cd5b0fb2362263ac34716b61a2c172844f08da36443548bd918ea2d7a02bc34500ad040e0c98102911f13744474b5796ae3b3a3b8c6010ee116ce06e85b2981b04e46064bc78ca211b2461c041178d0f7e1ef88c28e4f17bc393487d89ba21f20e0c3d103811bce06986f2976f1a445db439f83860e7a56ecb0108422b72647c30506bd321e6488e8098eb196c0808d5486ff0dfc8cd90ed24c52ef603a8b8d10390b9617282b505ca0d441728143177a4a9c26283d11b212ef65ad82e50d5e36425adc6131dbe10ea172c2e51e4d238e10f81d086d70dac91c849a912f039422146cf879a4942362c047090e2ef2172cba92436184c18b844f1dbe3ccc9d292c10b820f5c21d8c87206e498403692130d16290c1af8323032e0ccc24d83a50af60b9468c88e318e90b96987889716b6184c21d8d9111c636bc17286c50d9d321e76f8f330b82113c90d8c87191e1b0463e864703120504826849a991f184c21d8b5f0282497c9538d18990f3ccc960844f104e1a2c5de4c7da4362d7a340cccf1ab6342c3408d8898eb39246c482d71c411a0634087d898d738b46b98c2985aa389a5f8c0db1cf5)) (q (ReplayFast.packedGroup 6 0x2a0c5138a770cfa13a41ec832b0a6a076c0f6844909ba20043ff87870f1e019c55b88dd06e60de42bc8aa480cf11ec5528cbf138d0036033847d001a169677a8b32801b11a40068319020e2842234c10714c5019e3fa83230b4a2bec5208acf07b20a6c234822f0b4e1d6439989d91642019c88489e88b4b1fd419188f10b4a0c644ef87dd1375169659c85a503b620043fe8ed70c824f9c3e245a5947a08bc2d2893500ce1d644ef81d3222923c65608a310fbb14d43ee8ada8af3070c2bc47f5836e4b743fa8b8111f612dc54a8637247a4022454c107157d1916274832703b6378c6a587fd02b649b230cc2ed1215161e0048b12890322c408388a8880b01d454a877887170e2c829400d8652076c00687fc875328fc0838a3a830f16bc0c38405036e3b2c19b8ad70752171c30686511906357426943a9836e3b2c19b8ad70a36171c306865105a3134c0a89281034a08c49144187830e2cd40c38a9108d22a4457d85f726ae27a20c3c2d1030e2da458a8b6f075241f45b843a9830e0b442d78abb162a2da41c581b7075212042268586890312046f84587836e2dbc58a85871d3e1d6457b89350842299c74d833305da2c5c30c448189aa05840bb85191b5a4a1c662418785a2061c2d78b0d11e22d820c3c2d10b5e12043228a8303da061c55b46458b5e0b4432244819612191454181ed071613a433e81b7075214d42248a27066639f41768e4305aa0b4c2404adb864e076c3fe8ed727fe281a322cadb09d219145798319140d2bce56d8f510ffa3b5c2748327126a3a241998a5895b72b6c18c89de95b72c249ab89de91e313a4322c38b036e0ea475043ab85120a3458f90d0875333c41d58ebb075223c45a5851a85a316bc16886449197041c5994645966a2a4459781071666232c56d8645148128ae2c48c868c8b2b3c14d864513d11c960838acc85a30b442d74587962a2bdc3b98f4f142911f67c38b1085a30b4443681c30d120bb486e86b30af612742b18b5d08921c9457b42d185a20ccc19185871506076c3ff879f0f1e200439e84e9144e2acc23e8ab721aa4ba416b87d1138d11f63c78a8309d219f435d82ed21ba15ec24e8aa50892147c331847d218a392a3eec1c30a4e1a2417690dd0af61acc2c4846d0fba0c5c01b47dd8b4a076c3fe8ed727fe1f1649a89ba8b4b28f45818449045e147c33185728b0f2ce433e8f490ffa3b5c08381b70b0e2bcc5888a6309d224d40af8dfe8b0f4ffc0e185270d1243742c384b908da26ec49a8f07062e051c5d280ce85a3169443686850d761f1454185f709d21b343ff879f0f1e2adc34284490cc2435497482d105aa30ac3ee47c5820e0c9c58881db0ffa3b5c3e2461986be2df435b45a5889216942f6c2ed0af516963428689036e070c5f082ed21ba161c359831706be12e42b1827f1456169455d8aa51566289c2ea832b0f45169635e829b163616945ae8b6f0a3e17542f686190cc64eca2d2c29b0bee0c9c89793570b4a1e8c4db4b1b962a44bc51e4adb83860bb486e858715b11c9e3ac86050e4d16be2d784051a191e3632986b48b5f23a42d7472d9cde35f42398e748b5f34942d741878ad2061a2d7ca9b19162c6c5a789f3064e0a6c68f878d0b5e1cb43318b3b00ce074c4fa822d1daa2b6a6bdc603051e48ba645cd1f169e2d1c54d85eb191535c65d78eda9ad30cbc2834d198d0a496264acd431bb6056c6d24c8ba6ae27d2637d01f1b952f7e329916a9757047c0d6490d83d224325c5ccb11a3239ca3d3c7a71db2325251bcbdf175605bc5c549fb946e36e2459c6550c9e22ca4f1c9e313f6322c0b88c6e974b1f8464c80df1749340e48f8d0302ba348a676cced03450a8e11c82a303a131a60d18c690349357666c93829167195c4598f829aaf110459e4d55990e129c2694d538b8a2b1420d4d4d8c020a446a488190c6d35262e085c70c5934be0e182c719ff194c3594cab89c21332643c64b0ca21aca63ccd811c820b5c70d4c758aae3e42636cc871c59318668e8c751a4531762e085c725e926266fc89891b652b8e63080c119c528861e491fb14711db6252876c931f01c4034844292972b8c4a548ff944223fc4c74a2191fe37e22c6c58f0b1a01d21b4c3cb06d1278620586290c4649ca4ebc41325321052355c0cb018a3172131c1cb04c608f2352c6ab0d4a196a4c7cdff09ea37d24c4c15d19951afe2778d2509de1afc4c48a211a5e0f842658d0d0ca243424c4ceb509de497235fc4ef0d7e263c4eb933324ba31e463691ed1311275e9998d2e931f1afc4c747eb973a0b1a35fc4ef0fd61afc68f829f19fe47b492e92d11ce239a46558d7b08e627823f5c14709de1fac2778d0d05da275c0674d2f916e264a692c2a51a19347e4fa8319153534660bb8dda8fd727d454d822d15362d3c5a385eb0fd533fe7738d0c99d307c413e4435885e10d47904c9586523cfa5eecbdd02ea05e46674aab955608fa4c1c983135131661f0843a8a5b14b477d441f9586107a4c1c32712b909d62f48274849f093c4c14c3992de454a11ac235065a3eda0e7c1c7047a073c1624bc9a1a2194c7734b4b87960f141b84b4983e209da596c62b06c121b64368b70961f29dc57ac10715e92c1e4dd8bcf140d295613b83408cdf19bc4b04a5194aa287c0838a5095e72adc7838a6294c3) (ReplayFast.packedGroup 6 0x124c24a86910fd911962328d3684ab095423d461b85a635ba30ccecd039231722d3c493092a1a441d24589804e2ddc6ac458785222b7420a45798c8e192c24a454f88024482241c4870905000601d87190e3a1c2400086f48887036c22141fb944215542d141f983f607e400e806b017115362c38a848887103c2214549896a12cc03a447f9972359223dc25919cd11a62a78610883f107c4d244659b9e05bc64f4443878a110a22bce0b19d5113669c8d9b02c63282223c13322d50fde6a08d4287570f1493e4389915229a21c0cab7142208fc5318a9d16c90bf621280951d464a7c66542c188d2289a13ec06d0131020e300808283df17843194185a4fe1ada0a4c8e9001904d63048278813741e499b400d8b5e273c006406389ba0b02006c00d0a06018a033c41507923522031c09b001a16bc55d806314ee02cc548867d036e0ccc4ab89c7278a051c04a810b0d324cbc17e8387083a10b422484dd19da01bc09a88f91e2e0d6c13f827d062e08a498587310e6a1e3c38b87750309018e04d85af001a2aec51385f903de07b403189c7065607a41158f050022027c1c382611e861532031cabb144e07bc0f68a77152219f455985d700ce2aec51381ef03da2acc0db8885065607a40318433085a052439486b70ac60e243ef406386560f840f781ed03d206dc442851b071215343a98cd7070e158c9668063163e2f0c61e92970702086c11343898f761bb499e89c680cf2adc33084a10ad2308c76487ef0fce1eb4762806683df29dc26e81b71522112433e86bb0c0e0e2455984312246146c552849d0cc61f1c1f081ef0dce0a6440c84c103a6050c09e82c8871329dc26e8a910892175c19581ef156e19842508807201620043ff8aa50e661e1c3cf84651d920dcc2b181c3138e1504142822b012a4f0a04dc00d0a06026a057c16b1b3902ae6ed8cb102ba369204dc00d0b5e026c0db80af10da4cbc218842d0866183c05983e10d32354c91c82fd0d261fec1fb809908aa02cc19993c519da47b409a806f06b616845e981c30a8202ac1938cba846708cc5a442fd8d320e74023833312ae2ebc1198ce885e30ccc67642ad838611320c3d1ed152502be34c8047070e4cbc21680b3036e0ccc4ab81ef18d2051c46a8ad906b61adc13f83170756158c78f867104fa08a423f80af0be215243da8ed71e6d02be5758187140d02a66678e7302f6356a04dc5af001a026c054843110ee21b457a85d708d217e40f0841d015e408c5008f4910021eb430e8285140e15a450840af90da10c405781b70866149c04e82ad1db62a4c32884572536042458e8360855b051c17840af88d208bc2fc8317235d02a604d85af001a06dc436846903c20f8414880a90d260ab47828011015e441c28d852908da1e84025802502860bf44b24063a20e40dc03142ad90ee21b4054846903c2070c8118f4b10021cf42fc822f055a027c88c8261050a35d2156d0231e961ffc3cf8b45082a4b6c1c38a8b055902a6436846903c20f841488607009e104c057839d082e008457a91070152146c891849d009647e40a183890cc6137402782fd1db6111c32c88170dcd0e260838b5885fb027c2fc814703321ec4804831704fe36f444540a98c0e013c14883e1082602a4883839d015e105c010851b1796012c8fc81431ca2066454942f19e0e11a2156d11d16523b245b240ab95164bfa04dc5af036e16bc006809b03c210c420e869503de02ac0a4851709aa0bb435b926f0ac63b6c15682dda4fe0d82156c147062e0ab45338a4110c228c452f8a59202e408c85d85d70eb23eac3dc87ad100a1f2430d86d5071211e43a389bb109a0b72156c317028e08bc17e87590e661ee43a9858916c107861938a528293142c25c93331dba44cc94389870292321c1788343001631a20a4c50b266612e4899928702a24b04216843314722ef443188fd112a13744864063882a018c0cf409b8b5e06dc00683e10b5e0a440f788fb0a3614a404d806b05e211ec0a485630d462dec111846d06be0d84191831703ba207414c8659173a35c40a3819906e2013c1c385e70b4e1a0c8118b68829301ac23d82f111f607bc6438edb226640dc0e181dd1a5e1acc0fd83170ca6316c16481e1044e074c5788b550dd2283204dc5af001a146c25b852907c20a440f78b1f01524b343b88b4524a61e8400f802308aa47e417681490ac616748b79157055a026c2bc45a785f61d6439987b90a922d8452c858995d620ac50345798a760c645838a14829316bc006851b05222c7c05481ef259a1e8401191f9003e23ec67681c30d66194c77383450136052220bcbaf12c907be3038689267e07bc219842d0e5243743038689267e142c5c18a2b1db907be1f081b70c0e1a2499f84170a36104c0548b1f096e0e743948589190e482c0f78d7088ff2bdc0c38a1488f710c40db851b052223ec4448d4c889b1ca435a4187845a1bbc985418588fe061423083f280cf4c0c12a8f4a801b061c2d481870b5e00340338885036e0a3c48582eb05d22e4c56a4067801a019c30c886c85f319744474067801a1864465800d0c3211f40db89f112160ccc18b82b50c8900ce1bc86f90f162372006c00d14ce2c5455d8af714a60a6c0198759089a169a019c3d90d7a08bc50a85df006632fc996827f05f1003635d800d1522))) (q (q (ReplayFast.packedGroup 6 0x4ba056c4b3015902963048232807300e405242b387a22ad2135c1b7139909260db8a4483ff0db436241d98cd6317a097c0731861040e1d98c26815b15e4358403d8b961954265837b0c9e195401e805f015a040c2868b0b229102b601e80ad025d040e01e8bfd06f6296402380450086149c081412f86f6296402380450086193c32a85250a4e2c2c69083db118a22d445c88bd0ace311c5b140ad86f600f452c8047008a010c32786550a4e2c2c056850b02070f6c5f740ad807a19543278b0b00b6017c1bd84c10a3500f6081803d015a19240ff82b3025e076401e80ad06f60c3494f824904d50c362e285bf0c590ace081835302060d3c09781d9015a0dec135cc45147a0e82097c1d9020600f4056837b0b8a172c3248c2f1f1e0f24209812f11b207fe459884c825f193c32a84910b8a1b5c0ff85af116d040e01e8103027204ba0ecc03d015a0dec3278655097647bc1e391ed093504be55f803c8207040c01e80ad06f617142df862f119a2f945f68c5318aa312c27b8bd482071494081837b04d5040e1bd85270a4a16643248a31063622cc1bd85c50a4e14942cc85bf0c660c3432786d70b9a00f42e5865509a62a7c52a403d820616fc32486c3007a0d4c4ce4103815a138201ec03d079e00f408181d90a55040e01e85bf025e14941bd85270b32267405685c50c6628ac68390b502060d62097d29f025e16fc2e2863106f614942938c1b047e4bf462a412fa53e29a201ec99d015a28dc097837b070600bc32785c50caa195c2df86490dae18bc15981ff18a6302c5d68c551722304c1dd8be917aa032c0b1812709ce13945e28b95180200f437a86f70e061c3c91887d91742230c5df412f86f61494293859914d228ac683821f025d28de056864906a2037494f8a371166305a4cec99d156128f66298be509ee312a316c62d119926764ce864f0caa195c324928d1f052676056899d253e2ac24cec5c50b7e18cc466c37b133a314c62084f917c914ae32b82ca84d7149c2cc8a2b06c1076632b81d8825f195c16440ad89da28f4287850b15aa30bc073826b0a5610dc6d88a951e8204bc62281310159092615c82488a5728f454e826a815b30bc1bd8383005e149c0568cd5158a233429583db17ce2c9c9a38bfa95ab0dec51e826b153a16fc2e2862f086e3dbc0378abf8b96195489984d2953b142c2e285cb0caa47b466a84d3158a2a7c899841b046109ae51e850b04d528f651e8abf153a28f42868ab0957f486c5dc4a6986f6171429285bf0a4e18cc2cc41d983b20b1a52dc18f219d28f628d826b255a2ee251bc37b0b8a14942df85270c66166460e4249870614946128c55172209245f941c1895e07024e1c86304ba23f2159c2b307060dcc2928a688a57270c5b38bf883b30e0c1b985bf0a5608740ec412f825e2ffc5ed49c3807e00e45cd48b7916e314a36cc21f058916760f08fd681c303848f286d886f7172c32a837b099514a627284e711390dee68b864f0caa195c324837b157e193c868412f825e04b45e6437b8b9619542658a9d04d6143451b864f0b8a1b5c0ff84af0a1614a42df84ed02920dec2ce862d138628f460d459d896e12e4357859d152a296a2cec5c50cae14942df852722b220742ce4abfa4363e0a54ed2d117712a2e02f80590889079e07c81e69477005451d48d5950a23524f8c9f112ed2a1618c896094d32f447c6800e945717142df8a2b0c5d296602f805d1edd28f65f28bad02b605bc5e2928d172128ee02d8108946317142df862f06be28ae7ca8632944344dc64481f28f53155c3d445518aa21662313d0cf152505766d58de702ba32f2310c6210c4d281e69a82d510c1280653089ae83df17fc0f749f192a6041c4bd49d9804204224dac1c317bd26a614a85c90b862a542c6862d07964f02225c44b12b9071e0e38c89047926966398d6102c634524cfcbdd1715261e844842892db373416b8dbe92c703544cf4817803e4c423f3cc95102e1f9c69540a9a4c202a24abc63522b618ca486d213182d23ee5878af691e312ec35f48dd85ca01fa426c0e3062902ae42680aa91ab249c49d8107126d232e4b68969020e2542454c94b0656258a44ac2e508af08fc4d4810712b9053e607814f004d095612a84569087240c24a469d8ce6464c34e483790861f6441b47c98f923a8a447c205180d0a2e301828b22b1222e5d98dec90ef13d4722486185b23842426c84d25ae3652426c15f136905fe426928d10c102a6054888b030205fc63847c790ee1f1c0b6817f1a35222e658817d1a8521de6d28d4302ce39ca430cc931ba1213680d8dd090574a1c3fd4819a5da2a4a40bcc8502ca3652402d28d0ff714ec5a88c8d02f634aa3fac3c511fd1f9e0af8d1a8fbb13d43e4c6151d651f1e6ad8db702ca39ca3e2c6f91c651ec694f88fe8f1f168c21f478b9a6605ce6e581731c6d1dd66ca8c9119c51c5e14987168ee327144dc825d14091d1e02381b3035e24642f183c50c690ea61d48a188e6b33947168e0d04b633ba398d21311fd152641385488e33351c25f84f91b5d1c5e0218bbb14891be67188cef1c5e1c1c6cc46ef8b863fea374c601168a18ca373cecd1d9e2a1c9f584a68cbb145c2778d0c8c8b23fc68646418e1a02c2180c20d06010b061608a668c3b038497a41c983922e3c5ab447b889e) (ReplayFast.packedGroup 6 0x320c14b8561030d0cf636f834d0e49061613386df06920d1419b8335069a0cf429e803d030914f615284b900fe12dc54a89a6867b099c36f8349068a435c3fc87551a520a54149853c84cf465c2bd8266857700244d04267866a25bc58e904500ae0d1419b8331069a21fc13382a5057634342628319205d099e822833512de21fc58e8349066e0d3484a8f8504ce0cf40e188870e32264219ecd0d098a0cf21eed095098616b447f898d128a24bc1ee898a8177182c05d804e867b411434786050bfe0cf447f45ad847e0e8403f88fe81770cdc19a8901230e02ea2bdd0950dbe0cdc198868f208a15ec3bd45838c161c8c76e457b889e0d3439284ad153214d437f433d931e0cf22b0c5ff0ac114f629e86870b0515862d68f9a830b061428e40578c5a0d2434381c30d66158419a8b1d0ac60cdc1a28331069a188402b857b03da0a942ef8753144d177e3dd86ed144e07a42ef46218d0e1b5a2efc5f50bbd160e0e190d7006e1acc09e88888ac34aa431643a38d1a17fc98d85610cd2160c1d188ab0c411c9601e851688a70854229462d866218b484a81ec8c5b0cdc19a8331127a0cdc198895f0bea07a41a48345066e0cc41a68961164a256495c87bb0dda177e31685de8dbf0cdc198880b06920d1419b8335069a228c34f87250dbe002442d4725801223da36fc22f03d217d42ef873b0f6e208440d8b252572204a34fc2a51041187634588192031177e1ad83610646400a1f8c043204d0f5e1b9923907e20f5c20d8c430825172e03f90d68b7f1a2c44f458b964a003a205c44f11023b3211ac23527a6102c4264515807a14522accacf0a63272c9ea8acb054a2b342ac8ad10bb20c842af8ac70a6215bc33990f3053a0c8c41788068ab30a9456690b30ab114c65358725054a2b3a295d1171fb913a65c98a950c65128618c884688a744dc40a43ff83861a2c17690d10d6612d44444005818e0ffc0024433895a12c454a42778dde09da216c04f082a181c3d043d99a92134a105c20b1c110e7e22486de86db07a470f433d88a60f148a88fe926f10be62b1897315f203520c2c18506c10b4618f833c8577249c00482ad854a24da01ec4df007908f65928879220508c641587e6807b00f407085a90a3600f4070914f066e2b5c5d48ecb243e19442e382d081c300f407090e1030f258400489aa81c3435c01ec51b05ba13b40a482ad073e03840e1853111f621b423e85f707b2061c21c84370d620db44858147099205444ea82c1004a08f401e86c520120d840cb8317092648e49e090250462172c0838c51154908c655b8a110536177c66f4187829223ec436839f083a08c40c38147250e44cc17c83331e8a33f43c885cb0ad2334c1e9878e81c3070c3458ff10d720aec35a80e113990ab616e84ed0292146c20e842d086210cc156844f073e3b6c8d6814711f61a7c17cc86d05820be44e085cb0bae15a42df877703c24e243e542f99e0e2ada16ec2dd135e146c17c84a10c3a2982250c23114c225dc18d838ba50e44cc3fd42f985f20b744d7851b083a10c412f896b134e26ac5f189a30bae19843bb87cf0f961edc3cf8ec526764cdc169880685f30b744d7851b14c226144d584a112ee0c6c94388ec85bb436c28d82dd087210dc39486b70b1610c430e82f885bb146c4d790d121ba0bb432986510d6e0f4c16e8535242214ac735835f064625e44c289a3089213a41c581da8a570f8476d8f750a55187630e89768a6b4c4c1f2436d8a6a0f9476691ed06da043c1f38bbd094d27561cf8431086e2ebc1d2849323da07745dd461d89921ac430f831b0c4618a4595835a830f070c2278b9d09a60dd42e085c7081218740c38492939b26743fd49b581f23f848388fda933b1a2c0e186b5054e227a34fc333085a1a7c9e2810f141125de18d8bb48a5710cc2958145103a27b2295d13301e614ac58283411af1187e6478360807b00f430f4621807a188230ec03d0c39236601e89b4919b00f49b94483807a120a223c03d088d1a9601e86a4918b00f44f042b1807a0ac2461c03d171d22f601e93ce84df00f413748b9807a2f4a044c03d01111ece01e87b28fe700f43f948b7807a4e8245ac03d178d207e01e881e88db00f423648b3807a49ca44fc03d22ed221e01e8a4a90bb00f4741484d807a3dfa046c03d011909c601e8270810f00f40434819807a4a6a3c6c03d110d1c5e01e920884cb00f41324101807a040215dc03d05750aa601e82a8855700f415546a7807a1a9a36bc03d227d1b1601e91da8d8700f48b640f5807a03d22e8c03d0ba1196e01e865a855b1a2c15642dd8d6e0c6c85f82dc8d630ba41758b928d3f0ba417589ec82df05bc65946758386077c2a1466b92a600244bb46578b46089a1f2c01f004a0f944b246559df208fa327c3e12651192618d88928c6327544f1462d845e08ac493414fa3c2053a2f4cab70632284217cc9af12f225ac4cd893912c20f642fb82f887070e0c4d745cd820e29ca2e5c69f16d116fe5e78aba8137026c33a85be8b8b13b40a445bf8bd24f7a29acecd1d9e11ec1f3806d113d14ae04291648a4f0f849a54525903229b21edc06f22650f3e326878c870725e44c2894d0a6a268a1bdc03d26b10db60db8716861b139482141e185ea0782119c4a510b907fe0488ae2825f113c0ff407180e2)) (q (ReplayFast.packedGroup 6 0x389c02581771ae601946cc83f51c660f6c715929f02d2326a1fac47309ea2e7a1edc1771ae60d1c6614179838a48fa032c56d1c4e04fc956818d1c5a062c67781771ae611cc24e8053009634cc0328e3301ca0fd403a8ca507e23834139825b10a1014e2a782e100a605e40bb8c6a82f3014c9eb854e80a70f6c69981791c6a014c6cc804b031a065c6e58d731c720246032809087b7014c1ed8d9882f305e4029857b1b3105e60378073009613140298d991b96486c6998179038205c471541799b96014c6cc8e392436012c2d784f9012338cc9438afe80a7014c0a3806b013a31ba029c50119de01240a38053221e326a029c54f02ee35cc090806b0096014c0fe8073005203040488e33087a0fec91c92311c5e1c0c23881790de9024606080910052153c0bb8d730242014c0fe858f0dca1c042cb89ea8b1f0edc2ef45018a9e0b842808dcb02ee17d2280d1072039014e0358053013a326a029c62d1b3200a42a78e310a02372c0bb8d7301de18643878769024201ac039804b0b1e014c3eb843d07f638e423c838d07c60d8c1be8e2e8b1f00fc0fe806b00e6012c60386f71c760ecc1d783b11c6a38bc71993670b1e111230cc1771ae6048408684791c711406316901f0c5a01ac02e804b253e186471985af0a021882316c62d1c6201ac81b86410af6372a320cc9b1c7203240148d730a9e07f423c8641033233bc20192310e061c344738b431c6a486c699464199c2153a316c1770a9e0b840cb903f1b9518863fc8e348beb064c635457b8a9e15b60bb82e1031a31aa2a7c2e91c4d14768f68d3288e305dc6b9806f00e6039451c82d71c1905de0b981771c66039402588df253e208a1facd3307a20f2c4f28e3482ef05cc699817706a2389c09383471c5a0c0c6cc802b0266010c02583f5037a063c71c804919de1c6c20091210e0630cc71d847104320b4c706447180ea3b0448c83d50df238c42388e3487eb05cc18180dd10450f760b28d9882ef05cc69983031b320594715417381e21caa03ec48b090a0aaa025c07d02ee01f40258d7307ba05cc0c48f2682e705cc71a804b1ae60fd48a18d9887eb0f7403e93f487bb012c6b9807d1c6e30646cc83dd02ce34ca1eec04b23ce35ca0b9c1731a660f740258d73036e433a1eec07d07e90f0e1e98a3882e701f471b81671b3205cc02583031ae505ce03e817287770844603407d809635cc276807d1c6a143428591ed1b9638cc69980d1024a0f0c68783dd19de0eec2448e31076200147f543dd832a15821e1c46f00fa38d4286804b1ae647b469983bb9b96012c6b9813702b648a46cc407d809635cc021849d007a443c0258d730086127401e807d10460c0e07c8189215501f62bd804b89da042c03e8dcb02ee012c719850b1c7238d4239803d0082004c1f89039101e326c0068175060638aa025c04b077601f40bb8a3b0079012e1e18cef077601f46e5921b027a38e46cc8401225611bc23c8e3123f211b41e3804b004648421e1d10700820eec03e817718de486c01e43bb80fa372c57f8d3300fa372c0ad92d11b31040e0069313085a48aa03ec3bb1c660f746cc80ef0a3a143471c8e3508e602c43878705020634cc5198163193648ec03e92391901040e28e850d1c6a38e423983dd1b3203bc058870f0e0a13b41dd8e33027228ec2d98c9b0fae040c06b854f19dd040e1de8123007611cc058870922c607f4387877f095617d41f58e2f07863b047188e3b07fa15b408145f583fa48542158e310aea246471d451d87ba042c28e45dfa47238ba1eec3dd08c74ab469943dd87ba4ab469984631c5e0eec719850d1c7238d41de85df19de1c6c42492391c61177e441883d2472193a2d6c6410ef9118e1b992ad146614342314597880238e21eec3dd1c6d0eee288850f1c6a38dc1dd845d1c5d0f76930817d19350eee2888e350a1e38dc22f8d33255a143c1b484ce82ef05dc6e54179877638ea0bbce3703521e2c0bc816102ee38ac6cc8c9b056a03cc3de81a90f160f742bdd1ed1ae50f760d4878b1c6e05846cc81791c560ad40e181771936441c67783dd060a38e4279800d1e663b7c2e092870d8238cc28c840115c11586867910715fd14f68838cee8a3b38dc6cc816d08ef38ac218c351068e31aa1eecc291c590e8e112891880cf10bc033420584060814726436f99a2323427b8cca86db181c7b385d11eca340219ec1bb037201d2179c62b0a3906c6257868b03623fc43258bf70d6e0bcc31a843708721ca2179c36d095e06c435b82210d163fc43258bf705e600f45c9833c86db12bc1b641b1895e16042ca83a3036211dc89387ed06de03e41ee436f895e10c42ca85970b02242428b874506dd10c6218851287bb42ac01e41b1874616542cb8581095e06c45a9851b0d722e4a1d1c4af10650db61f88890867b1adc1aa851c84cf1d9c5d841859e1a0714795934481770f54128807480af015c19b83350662099c0c2894b067a1e0425d80bb24fe0db484a8f0a81770cdc0c2833d04ce12ec3c083350662252c02b8349068a114c1b6833700ae0614191827f066a0cc44a58267049e1a1411785630a7a0aec1ee80bb074514f62fa81e921810f7619b8185067a099c19a834d06462c744b7853d07b90db698d836d057514f619a8c39067b0cdc19a8331030a099c1a2833d1796) (ReplayFast.packedGroup 6 0x4c3ea451580261452205c01308150ffe00983fe8517004c145461d80261ac2219c013086514d6009853485bb004c16e44e9802613a2070c01301c100f6009803c87cb004c1f2414f8026053a30dc0130fd5186600989a88bff004c5eb45f5802623c20e4c013039116260098588882f004c20b45e38026178a202c01308091636009858c886b004c21a45df802628b22d5c0130d7d165e0098bbc8b1f004c6d0457b80261bc22bbc013114d15b600988908ac3004c422454f80262fd2045c013011514f600988ea8a57004c42b452980262db228ec01311111406009888084d7004c13544a180262d5a240c0130c6d11fe0098b308493004c124447780261b82238c013176911960098bae887f004c5d343f180262e721eec013172d0cfe0098b92863f004c5c642df80262e22168c013170d0ace0098b828523004c52b428380263b02136c01316f108f60098b7683c3004c5b9407580262c7a02fc01315cd016e00987d280b3004c54a40478026282a022c01312c9010e0098f20804f004c0134041802601d200cc0130e51005e19f801909f2005a00cc01904da25b200cc47f1acd005e45d846505aa186a00ac65f0f9d004e02c88a300b601040238043082a011400a8013002e006402f880d15de22848a782d1109e219c41482850632097202cc041008e010c20a805903c2215444e41e18082011c021841500be20344588041008e010c20a805903c20b7c469847083c3016c02c801709da003418f823c80b701040238043082a017c457405980b2016c406805f80860a0a02dc043052101660218041008e10541f888e91182209c43488550901010e0228a8b0086078402c805b0a160fc202cc0430a220fc2021c2b307ba0784021801500260164779815880b30acc022805900be4ccc21f42b38566137c0f043dd83c2010c0228a8b09da43cc00641e190420acc02181e123b10ace0228a8a808701140218a8a83c313b4022805900be054c0f0404389da011402c805f00860cbc0f0c00d07e2113c2858edd087d010e02180150026056424c8820808701140f0804307ba143c15983470d8d0f7602181e1008a017c44b883521e1010e0f0804500be49f40f08047008613b42888493029220820f0c059002602640f043db92363ad216fc52905010a0e023804110a90a062d7810a83c328ec5494045a7aa011202ec4c90d89011602288e910410116023804500ba1a5415286a11012221443188fd045e211c25088210d920f7434181e11386248c9ff83db05be0a0c140875902420b9c3dc874f0ec6301c3ef405da7aa20842d484771245011602293d51109011602e804512460a94004891c808b0114199869f27aa11de4428107122d11c6023804308c73ac44828ea088633bc436642b380b2017c218405b8a2e0164231805b0d8220d415943db910a16ac47e405b80b6017c1ed446380b2017c4708a43086320d421f43f585ae38921eec86303d223f21edc871098109de3018276808b011402093c6866b4f74339852a80bb17fc451804100ba0a3c19a9068862b1a0c3b140ff81fe35b40ac43078ce646c440342d9955e269a15ec893038d09f60e18b8d0cb5079e14d867f0f4d05de1f08f050c0222cc6f2408f8e2e023a0b8c1c11339045646688bc82173434152899081eb0c6c14e8d2c8123433c089807d85420b1a029c0f100fa045a025d21303821d52005c0531b9605dc23b80531b96012c00580911a660c546068c9b02d24a4c6cc4091812238ac07a817b193503d60298dcb012238ac06e903707b902460298dcb02ee10c2029c0911b32014c71a800b0096486c6998aff02e24a1c8838e2b1c7238cc677840109f225c43748415131a0b9446e810313260c142938b3f1c5902460298e350352012c0a38c6f1a0a47e400d827d103d01968b3912080a706a40058e3900a611bc2398d732596343c57f81150c3e079a029c04b1c7213dc005897d093a014c6b980650c3a3432032c1a9009634cc0488d0e80a706a4005804b0ac2433c6778d0f15fe4a1c0858e328017014c0058dcb203e03d4032405380a614f207ac51d00a633bc0ca8d990016056c6e5409f832e0d72029c0531b32002c6e5804b01ea35cc71c809f1c6a13dc2d7846f021638cc94391ed15fd042e27b812d077a2ec43ca8576813f014c6cc80f51ae638e40cb8e2d0086070c0058dcb013e012c8f68d3315fe05c49438e2b1c6613e420085af091612148e4837f060e241a07ac0531b32042c032c00b1b9601949688afe80cb38e40058dcb0096486c71a84f70b5e187479683a080a7002c0298147013e067a029d1ed028e343c005ce3902ee35cc029804b00ca38d40a083db19de010406b800b0326240c03a8e331c5a38c41e684791c5e495c3b5871305aa1f647138d3305b21cac15e8e0d00421a9c07a91e90d2212ea1edc0651c6a05dc6b9804b07b611bc23c8e31078e2cf21edc09f07b6019471a83f507a20f341e387c487eb014c2f183db02ee027c0d38d731b3203bc0238e3108060fd438786190696389a1fac70524621ab464d929f1c650f6e231818b19de0f6c719871b00ca38d40bb8d7300a60fbc7188047078e178a1edc18d1c5a019471a814102ee35cc02980e507a2329416c8e0c80cb05dc6b9804b00ca36641fa8e3307b60d2c0d383511c5605a48f58c9a87b7)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1068c6680a704dc00280ad1c7a014c11840ad8ac60b840e186b280ab001420780551cce00146ed921b250e119a02ac1130216044c0ea83a1018611bc2448e610916121401680051bb6034402a81fd0a921074966840f015a065c3c68b011cae0c9c53d402d805600b41588d4280ab0ec401f8054822711bc06180051bb6044c733851b01a21224730803f0762049c6a1802b024a058c02ac0550ed604aa0b1c0050226146c256813703fa01040b180050226146c8a1840e82c70014093840f0ff6065c06f835c8257493c91b8e5d02530d8c8cd41278226001428d848b08d9044e00286210a1639cc00281371bb616d411840c5826e00146ed812b024a38f40298d42818700148f68231000a030c1fd8e751cce146c1fe82088187030c06285af018600146ed8e7509f213dc7338e6f07a203c609b84bc818b47b40028ddb1cea042c27c82311ccd030e0028ddb1cea030c0628e6f09ee042a062c3fb1cea122473083fd0806399c67c83d124ed030e1fd80051bb639d408780c309f213cc27b8e671ce639bc1e88211098a33e45f891cb09c1030e00291ed03aa0e84061821119f206543f340c38d160fec9c080c306720b347639098818739d4730849107fa114400cd1f51ccd001e06480c30d5a32c2002c173000e350c00281891b4a350406e8b5a800b00647338e75000a39bc27a810b018a06ec07840c59a86441c06240f1800a00647338133009233e406380f11962044c9768e571cde350c094802b00160d6412c86f31cee153c9c04113800a39bc6a181290056006473383bd1cea13d4003846f06960d3471e800b041a49549c093af102e48ea078cd4302c61892062cd410c49006600380f11b4a0064088872b0147028c6a14019818a0062078c0c501ca237a062c6250a1e4fd4003c007221900660999040800f30646d280051cde39d40c891e71a86001c00c8e6701474a7c6a04065a7020da41e58c03087a48e4354401989ea16ba003c4ed218e0032002c005036e433c85580050a1a03e43e3400582660064002800702224102003c00507a21d141818da50032122423781331cea044c0c7819119f2395c10880070e56350a003ccf901ca0f44730810500ca002c0628007076a02ec73b4065844231dc71e82d31c25001e0158cf900f607f401f80a300ca1c0c00386f5024e38f41128221042e39dc12a81eb1c2500161818da500321224730846f1cea399c1d883fd01e2063c0888cf9000a1e749258e730e5615541fb40f19cea00642448e611cce0ff41d88303007e1214245846f02663f7c867802301f6350c01580f1069a002c06982691cba0f8c3b5834b1c7a080c093805484d30f3497587e3098903c673a8e611cce0ff472b91c9061e09a4078841484d325ec1938952803304cc00c811681e3035c60b40199832369400c80f107ed084673a83fb080608261678e60803303f406e80f101f60b1c00c87f31225080e71e8203041a084410484111c2638ac73b8e0904d23972312c3031b49104671e82090d423822158c2b11c11103e8f687e687774d9c59284e084df03942229107196200a42078e611cea11e4208803b01de043438786b11c7a1afc462800b05aa032c72b83bb04de189473b46bf83261ae616a8e568d6317fc02d8e770016083c47946ada20e33e2353c4f9250e399a350ce3d040608447098b6b1ced16d60b091331b4914e615082c488eb14e470b426984d216d41aa8e3c84d314ac73780e3043604e407880f308b60a446be8da5238a3984733826908ea1c1c67c45b585c201f2261c2e90b6a0b1200cc1430032130a34fc03d09c24dbc15f8f468cef0d140d2466987a2144459e44198d121a442604391a3fe10641c8455581ba143427082a516b612ea206c91109790e4623a8390881311bc3ca8bb083970d9c2069161247e15540e584090ba1191e2868c1680bf085402f406588060192056cd0d208a2ea43bd92a9089e1a3c84a91c10a6a26d424d80ad074919062b19334829f2ea403f814e8adf06dc310456788762c5c17e400381a20ff4001451781de253a0a7c1b70c82145a0a5c14b029d0bf6287803c85bf17940829348802b15bc00a918a83af159c2b48aa08127191c0e1809314360b7c0eb8a1d094619dc51393d50642288c17e8a291f26398c3ff8a1f0f0e1e7c2f2885909aa20c217ec2df03ae287451393d51446024c50d84a300fe26c417e8a168c8f075c50e80931436138c2728646861b12ec18646478d3e28a20ebc93d09da0034049c09303ae28a2049c09327aa289a049ca270126137c0498a270cd2191c32889c881270b7c51186a103da15a40498a1d09ce0cd2350c09305be1a8450e8b7510021dcc50e89b11f32285a350c6910cd3289c26f86688127024c50c8ae5144d024e16f8a23143a1a842b48661094a024c18346a191b6286234fca190a0624f2334c44f0a023cca16fca25054a289a0ebcba91279024e36584ed144e0a9441f8f2d142e136c0eb8a1904be285c0f685d7084a024a0abc15705bd192e35d8d1284df036c13745fd83621712202c44f0a0227ba01ac0350bfa101403584e8806b17f421b80348c8306dc5d4807f007918de37785ff199918b62278f2709a6142c543451d867e255a07fc2950a39004e00980fe84fb004c13e40bb802602ea310c0130e490cf6009833c8c3f) (ReplayFast.packedGroup 6 0xb473780191cea13d473380db09ee376c001872d1afa00146a180ed023a00ac01d80b10e1e015437b805108c23972028c3cb03fa104409f80408033000c00c802d0e590066029805b00aa00b473780031afa00146a180ed2702117c73984ab1e5a00f473a801900a233e200cc0051a86000c6be88490031014641c805080a701540168e6f000635f40028d4301da0474015803b00a5016e02a802d1cde000c6be80051a8603b408e802b0076014c016800508224e0202ac02d1cde00141de83b907820ecc7338e5d1cee398411885ff1c7a000c6be82d70396384a028ce77041e0d54715402d80a200b4730405180a2001473a82311cce14ec6ed8007000635f46a183ef0d5900b600280510fce14ec946802d0016080410782071c2639dc0bc8e08805b00b40288ddb000e13b40018d7d000a350c08e802b007608c473380550dea1c745d5405587620edc7308e5d06ce466a028c02d0a1a0014017c0a90f8d00b601680031afa00146a1802f079a0f1c73080510fb211e473a40519cba399c0018d7d0e1e1da492b8e74805f00b473380031afa00146a180ed023a00bc0a08b3d098a11bc34a810d0e221c3c3a880511c7a0b5c709805f001608341734051800635f40028d43023a00ac01d805b0d5e002c73b80d3077e13f2017c02f1b4a00b47338ddb01a2000c6be80051a8603b408e853b1cea1a9c140846f1fa100be6ed800502b6350a016c02d1b4a0014051402d87a20014118814101ca01040de818d19320ba41ac4005800a0154011c0031afa03bc00280511cce008c0168669000635f40618e6e805b00b4737800500a2399c0118668805b1c3c3b480031afa03bc00280511cce03940118139024600bc67c802d015a39cc2878079032616bc72b807b00820ba416a8e3c80f7070c00281931cae1274001872d1cea39740288e67004635f41e983c51cee398416a839100f60f8c71e85451c260fec27382b903f238242a0914f0a5d02b60178cf902d6441c658402da20e32c401680511cce0f2c00280e5000635f4287826f087900be002802f0182443c658407b8a8e0e42017c07b000635f4091870f0e0a1c2c077800500a2399c07281390076318c12980ad1c560a4473b91011c12086c02083cb078a3974730802f06ca0e4444786e30a8a384c0df81f4815b000c6be81230e0a00140288e6701ca04e444c8e13078639dc1e0820f115a4a7c6584051800a01440568da5017e035c67c80c91cde000c6be80ef1cea1cb4200922101610326002805101ba32c403680ad1b4a05ac0648e7280a3008c00280510226143468b84ba822702b40288097916a1332028ce6f077a000c6be803b00a2048c04b8cb122c61c240568da501de030e39680b080a3014404b8cb080a307f4002813900a20fac72e841105060ae41058e7680a3014473783bd000635f40568da501de030c089842b0e5a16b2089c0cd1cdd030e73780c3019b13d473a40c380a239bc1de80031afa02b46d280ef000a04e473a872d0a2e02c42ba870f0e5639dc3bf82030746485473040978b660012011c005255a008a03cc50f2081008e00285b3000a030c737846f000635f46d280ef01621c4c3cc8123004639741dc811317621174739850f1cce1cac38586fd0e1200ec658807907d6458c0668203012e0ae41aa8242822711bc0618e6f000635f46d280ef1cea02c43878493004639741dc8123000a04e401d84ed09ea399c82083c50bc64a7c0fe8cb10fee22b47158cf900b2110a061c0231cba11bc00280031afa4ab406183c707a212b47308e671cea495c1fe87610f36492c73980f189c203ae67a90f0818711b400280c91ce6008c72e846f0272000c6be8487081a39d4730851106ca399c12583fd0ec21e6c925402388de001406183cd019239cc01185111cce39d407584871cc20ff4925879b0ec204a492640eb88da030a011c00501860f3409c8022819304e42868022818b47d428940c3800648e424940ada55a001202ad2ad1b49014e3728709016100b60b58e72800b376c73a800509da13e427b8e671cde0f4440f4023881a11b2002c023021600140ea83a10b5e1a2c2364023800a04f40018d7d1bb639d4016846f0212486c236802301d636942438cdd02c239843878e730ed2142c8cd8e671cba0ff4927402d800a39d409e80031afa376c084921b08da008c00d80eb005a398423c80ab19ba40e4387919b1cce1da492b8e5c805b0f1c20c87a0800b1884001872d1cde35f46ed811f021616bc24980051cce49e494f8e5d19620ee40648266800b000c6be8e6f0e5a047c06883bd04cd000e0028003007e00b402992cb0c4216ba029c02d007e000c00282310a360a0201fc0051bb639d427b8e6f09f2399c1e8800309da03c2016c003000a33642074003800a376c73a8113005a39bc27b80031cc2123c246803f03aa4e041d081c305561ad201fc003003348e47304003800a376c0168e6f025a39d427b811308de030c1d98bb10f261d941f1838d1cba0d8c00c846f018600b473783b3000a376c09681131cea13dc5d887930eca0e4c1c6836307c639743cb877f01a2000c214856b262239da016c4891cc212142458137022600146ed8e75005a031402a84f909e6399c73983d1098a001c01f83af0776397201fc695007e04dc0028ddb00a639dc35782911c7a)) (q (ReplayFast.packedGroup 6 0x1e044c4411580ae3dda07cc00311fd035e01c93d527e20236001803d0a1604f445a805907aa0f6202ed3f10975010e01c800325da4c740018345015500e6001921b00b60a3c14a80390fb6240494580850eb63ddc30081c3098e132402180bf055e196c02e88ff024a49fc1c28aed19910176001803d00b63432021c003007a0a4c14a8043086a23fc3218397050100e6001921b007a016c686813b0006016c90d88ff0c52188c046828f24fe03cc946827f024e0d6c18b869f022a069455682bf0262049413188f500b20eb41e2855d01f20dbc0ff80d700ba3c3c3a184f70356342474e8f1d1c3e100c12d803880bb0c5c147805b04fe017208ac4c90229049e00188ff0c52188c046828f068a049418581ce81f3018c65e805d8ee202545748a2f04ba29d200bc34f051e0c6c0e383451eee016c14980031a1a005c0938124802f071c81d8a2101f234340a688a9002e01746f0412780b612ec18d834527aa0a3c14a800302b2113c09387212705049e02d84bb27aa122c202412591fe0174277412380b60d7a056c68b081605c4056411f81b231da08ec04105d21922089c34b1e4903168cd80c4821b00f41b7810a81ff12bc2b7409f8312027a056cba90d1605440a6844f04fa1404868897f05da00948fc84b304a202fc16185e3032e0ccc067849b0b120af4056847508d2174207bd1270312223204ec23d092d00ce147805b052a03dc2198939129a26ac4c2822b0bf602744fe899b12d64d9c0198379012a2e1207bc0030a3603dc7bb805703dd03de4d785e102ee448c9e980f708660e0a07bc5e102ee25e489189a3093a18d42b180f709620e7c4c240f794fe18d422085e102ee4f4c07b858d098218b405e8abc81ef06e40dd80030b1a18d2071c2ed00b6038c1b080bf122a15b4954825301ee0d04324829d02720c4c82086ee81ef038c17680bf00b60d8448a85611aa9038e176805b01c618d42538c8701ee030426540f785da038c64382a50e42016c071863505da05c41bb86b681c70c6c18b92a9054a038c2c080f681c70c6c07f82a512c20c5c18d80ff04a605c402d82ed25520d041af856d054a0ca4071810a81ff160418d831725520a9407b82a502e2052402d82ed0ac20d7c191831b062e038e2c0867f0bf2158c07f875301c62ca449a84e50eb903fe2fc87b50f6e3b5c3ff893515521b4a07bc56301ee1ed43a98b6881ef3b5c49a8aba81df016c18d80ce81db11541b840e38ac6160430b40db91fe042a06bc565040a3842069c64d19fd01d62ce8a5280b7016c001829505260bb403a8d16802f0d0400b40d18d7a3462066c0030e8d011e0238156811f023404740c984260612063c8b50f19030e0ca87be80e301b403840c18a160bf205fc35900060d6a05ac61304e9000608f800080b7016c0018b4c80b702d414982ed027a03fc02d8c871a92486c26840b580060bb435b862b09f60a541498075015a0a0203ac075007a0bcc35b40b189c216aa056c29507fd02a63328db880fb34446f5407b90aa11f2028cd1f173217a408387c280471e24020400380a2038c0118003027206f41aa834d24be47b42708a9680a3000c09c835306aa0d34592810900a20a843c4405b852214f435b4053940e31e2001c07b06a60d541a6800300fa014c503830302ca365c1698d9a80a7014c03d80e3035e31dc10a835300060d540bd8453058e0b0c449805b15a6194c6f58071164a15f497685dd0bd1014e029807d86a60d3400192ed1829016e1a983551a5e14ac5e4405386a6038c1aa834d00a6016c03e800501520c0c855801b01f602d41878e111b3633cc17b825b012502a61a6835506a6014c02d807d10c235da051c95f054a258203ecc111e1647847d988e480b70a24129835306aa0d3416380370ca6157c62480a31c51014e1aa864900a601ec1aa835300b60b5403e926102f631ca051c327135d01f61aa835300a601f4144803700b60b5405182f71ac1028e2af896080fb0b541a98355069a114c02d8d3480f701ec03e835505a634e203dcd3100f60d4c1aa80e3026631dc10a8453058e2b4c329865911b20e64038849080fb0d346a7407b869a353c68a835518f9019632c84c7061d018e7208e850d2e3a2a02acdab02ca353a011c055037206dc1a980e306aa0d3402d80632266008c44982c70ca61b6c032406380c60d34283835506a606dc02d8055037213b4071807b0d2a008c084853904360cf403a83ad11ca36046d58e890a2e3a1203dc05b00cb114c03240798cb2194c421882480cb22a463c4063869a1b6c36e865125c9016e867807d215501561a9800506a6016c02a834d04fe4b3c0db8939063229dc04a806280b70a241aa83530372014402a834d259e07840db850d209e014c02d88d480bf2a1449c405b8b221ada02ac28903720d4c1aa8b2500a1014e1a9800480a300dc0848021223e14e201dcab306322832011cbc91a5e094403a4007a20e36dc1f680231b86064c00340239b860fb4667816900460ad452d8a96805b1a2c0e086b48057133432886c280330f5451c400781ae4ccc81680f6800b001400180071bb5000e002800319f2030465880c710c9000e88380051962032c71580031afa0d5471e834d0d7100160168e6f003200140668e66800b00ac00c84ed005a39bc0028e7509ee376c07280648057) (ReplayFast.packedGroup 6 0x144152800f03860c849ea855f0b7608fc051831d217e440c14e87a5098e21cc32d81d30ce23d2c40087af12d2212c4cc4051854a0e84007887b06424f542af90f114ea01442dc823f1546174c04a8ab9084a127c3318379016a2a3c0f682e304be10ec6634055801e0a944e288e90559003e15285bb09be0e842af8055054a274403880550d7a0a9426d800f14260a6c03b914d13ce1a144d640778d7a3e1482490450bce166c15b89dc80e3015415289d1054a01c49ea823e80e3136c02a82a5093e279c0078663084a13b42eb861306f202d4502825f13ba10ec32582ff1d26166c2b183391681015618c83210009014626b8a74809308fc55584d90a0a3df2014cba9005200940db80030366012402880bf031a0cbc02a844f0dce3b3476d8c591b5e302420f8107126101560148051017e0ccc0c691372312102a028c05106960b840248029000a2ea40128003035e06cc0e182e90066443c050807700aa09cc2ab90f1173217a408380a923d23cac348839900e2022404e40a983ca07c40e281ed04863b44835800e80ef001403b873503e644dc01081cd0265028601480250c3e052c7928651072a173c80a849280ef2ea41608093164a4f5418c8a51136e26e44de880310bd01460148003036e27e40788029000627e47934049854a06dc024818d27e10126014803f85da02fa014c03f00a2062c1a381b3004a06dc0b88c4f06a211bc00181af00160124054825304e6015403b80eb18e6336c6bb802901960c0405082e50e06124c6c3920503f63632075c2d519e6328405087030e1a1f649568d3880ef012467d8e41197a360435580770142083401481210e060a1c3a686f505ca0b9c2548e84815300fc1a38025036e05c4190831b06a247240298075108244dc08282c9144202963298659217901561398055187501460db81711a1900fe0db832127e100960db8003036606240c78191004a09cc01f8051239235a40b887350dce3b3c2058f270ace0ea4247885480a3064405f81891ad200fc0c781910006009413982ed2392014439a82c080a30624075803e808b13942738a34807f06240d781b3007e045c00d91e70132274a01fc189035e045c07e80fb003600848f381b7032200fc773804515fa04b2022cd69008a3b6c2e090f100a2001201fc1891ad206dc0c781910006009401f8321025a09cc03a40258322063c0c48003035e00941a880a523ce045c46c802100360b2489b8f0d015204d2052c1310322063c0018213226e02947864131a3da00940c4835107e20b22052c0a50bc502a62e7804480ab0f0c63a402580aa44dc054821703e6009400e91ed0b1d02a689b8ca880ab06440d781b300aa248405f40558322015405f40a58aae1824052869107320224038823d092101560c78191000601cc2ab8189036e06cc87882ed00aa029409a85cf046e011202accc1062247a447c88c7000a0144054403f82ae0bb40c48131032206dc8f68d0d00aa00fa0abc131032202fa099c109059504c609881b323fa06dc0c48191064213848f6926b119d04c60c481c309a63b343288446825b13847d340af815e36a465b81691ca902be0578ca302da31ea057c181015d03be03f862081631394251895a80df005c220829d00461bbc1898f250c6a2a1c0e1921b058e050c91e84830c86207402090bf17462af2013c93b06562492011c8e9053a008c163823100060d2c31b8f248047008c037913308e1008e0118139067e4102011c0ef0c42008c0e18f9b004e03bc058403385d60ba40204027853a0cc48d9866d218e02fc3c491790ca2173c17580411696022a011c0330046009c072829d07160c4a013c29d00460c4c01382e909864ab4449402780660a7401183131e4a0cbc7f080ef00820f14249402380660a740e185cf047608e411e802301ce04b430c804103c62d2c16282cb004e0d2407990c680470a742e485c30066008c098813301ca0d2c02086d9199904ce14e8033026604fe261833e8267008c0e18f9b0616173c67b413187a618ba02cc03d1e65008e0198059067e008c820835c80b3008c019806b06ae06f430e80be80470cbc11d8239047a173c0a58b4b053a00cc02c80e500450166197823b047208f42e7814b169600cc02c835c806703bc1758649027200cc1b040ef853a03bc773829d01de0b1c0a182cb043a14a2077c13d01de14a414e813122e2130a077c13122e203ba098c32f02a6431a096c2210f0904ae31088ff0b5d04a63c6853504f9049e001800a811308dc044827104f104960b5816718e103e641e808526ea3b7206bcd8d07ea393205ece4710ee392a046c085017a18e404680271366104a046c085017a18e47b0802680db0eac20d843a80bb41cc05e863900da21d2021c0e5186900e615d81ec802f00cc00b8293007204f445a80590a7a0f546a484ca80734bb400b800316bd00ce00b805b0006197200bd2ed0072000c549803300720544021805d09da005a02ec4c900660544147805b11d200e4021834f038e1b1400682491a1900ce1478003022a4f5402e84c9251600cc085803925da1fec4ed83451e8a4a2c4d7866f09ce0c244bc86c5257900ce001803d01823c14019897880bb4bb401c80031525010e01c8003100a00e400192ed0fc100e601c800300b64f54021808d0216017406b80f9253e))) (q (q (ReplayFast.packedGroup 6 0x227c799829f0182161c42a8009150101ee014862080b300044749127139e1952010c43708723ccc2e385cf0b824b0476f844f011212c419f80590042194c3bc9151093501662e385cf0042129c1e188e2804315dc63b821b0ab6194c0e84001811a12c42568613010e170479980c100420164893809525a201ec04e800080f7486c2de825f168a49442d1808507be165a000c613010e170479980c1011a143402c9127004202549688995243612c425685bd1f0a13b42378d5100f6023c29b888b076e177c5bf85a30b42325c00c81fd1a8e06b4000871e80f7054403d409580424b4401080870b82023479984b1095a030402c80950136027601080870b82023490d8f330a1a12c425685bd1f0a030402c91270ff6027433b807a813b3e8448080d903c24e0a04dcb451202036408f82d100a5025601080870b82023490d8f330a1a0304113408d810e170479980c100420164893844f11a2124c88d803d24724ab4046800300162b2468e84610f9102369568613079220742d04087804201648938613089e021c930808d11a215e424a849301120304956923925b6154404a92ad14ba26fc30a8126812b066c7598d5f08c23a62046c08d0042021c930805908de143490d85111dbe20f47538d0b1d6a1004340408d80b2135476f8089010e184c05b8021107a3ccc26e8edf025e16ec42a8ac081134b0476f844f11a2124c8a88512810f0084310921b010e03049438b5e810f00849688059010e02340d280890042054c0a885190992188490d84b1095a449c30987fb17520ccc1a18345038e089c07485d1011e01042bf8610811f4d9c2ef8598811b0224010808702a214642648621243612c42568059224e066404680a704ca0104113822506bd02363fd81c30c2602e43ad8a47044e0a9c1ba85a281130084043815302a2053428c84df0c42486c28181c90112066403a8f448113070c2c3829f10f9021e04380210a321324310921b00b2449c276846f01120214227825f011a0e6c243827c811b184c32789d72516195a044c3fb18ae105491c8d5113b6222c27583b70f361e74386877f106e109a043c0210c42486c2568059224e113c043868f2392425424d83a50a6a0c143fd4087a43601ee3fd8d510636232c21089f0804301648938613089e3c9c26980c10b82171c010803d095a327403d80870a4a11b40e1869123be0dec4b140878c26021c1bd8a92810f11b40e1869105dd01ee22784d31e4e184c010803d193a12b42e385c101823b6c02c9127033e441c03d8d0303860fc41ba82ee80f7067c77680868043113c26983e70b82184c7938edb00b2449c28688d10af2124c23d92db180a01cc014923b0182000c630891f1a461cac0b4802101aa00140fb82b501ad016602c86130112137c227808109a60f9c03d80e1091604a203dc0590c260224040844f09a60f9c91d90cf09be3b6c060807b12f21084452407b8c26016404484df12d5016602c8f271e660c0c088844f0a024a8c310405989be0304046815309920c0c0ca819701ee01648e48fe706fe01ec42a854c811b3b341f383e5089e0444014803d254609f2044cedf1e4e0c0c8a181b51fc1020618191430c4100de0f189d9006d01de1e980e5008101c6345840a80cb03cc1644055916a32aa028c1c3054e196a013c7b115250056028887b27aa42fc00a82f50306015400789490da2259c3ff82a510f6343426d879f001e015419093d5038619cc796869b05c24eb444982df132d0056007805500a20a9443d8d0d03860c8485f829d0bd6005449f88071e5a1fc433087ff0a7e1a74183878705c2158c2b48893020a1d24120853106e60dd48308ade802b0144152887b1a1a0c8485f829d00aa1b2c00784db084a175c058823308e221cc0aa81d3226e00543e687cb0ede1cbc762880706463c948f08ef30102019479e82290b9e022c013878d012a02341f9824d04ae0dcc89883df12850056190800f00aa070c14e887b046611c427384db0162175c33980150bd642fc152918b080e158c2b482f9128221642f28285099224ac496836d126501460078055054a27cc9ea81c30ce61fc4796805100e2023c03b8233066a4f7473185690ffe29bc0f685e508b2097c044407780aa003c9ea82a513e601440388077061a2a3203bc055001e19cc9ea82a50fe23cb404786cb04be01dc8ba408f926210c42f585f71501022602a800f0a6208cc5464077801e01549ea83210ce63e8c3ff879f1fba2c940eb407180a2003c152805527aa3cb433089f30d96060c273807103da15a4769875f060e308c04987ef0646079416987ad0136462c1c388cb149e0e22038c055054a27cc27384e500e2156412f838880e3003c02a82a513e64f54028818309ca139c79687f10cc20c8431e8071164a29f2038c055054a27cc21285d7001e097c303895515121794038809306563db418388010ac61dcc1eb906080e3181c1f088c30d32023c1ce841680ab16ec26f8d2527aa01c403b8a0f00ee015400783210c7a162a03bc07700aa003c038831d06422c9400283190c7a2a9a03bc071063a0a94555405da0a2140c822860b07c2461c29a805d009e307c45f407180e2015418e800f212a4144028809318a207b2038c31d001e0c842af85b91859015618e805114f20c842dc895080a30024007c9cf00aa) (ReplayFast.packedGroup 6 0x30a074c0ef027203a418d883f0c26002c58e834f0006052c986815c8297358c8998f4482730d1400540ef800a23a40b040e981d20bd430980ef0d1a0c640a540ef81d20c6407482f5018608ac14285d90c26052c192872711ad03a60748031001d0036197800c815f015c021409783c20d7a021c4ed2392010c870800c80873ddc060814f0086000c8718012808747240774041808206ec3aa4015a4360052020c0030b66010404b8149031a13b400a404182da04e40b980430c8e02fc17480330082110489980af218e09ec2259051130505ce0a484ed116a04e4899813482df10545a2826d0f4105b604b81b701360ad404b8025068e2a5c08f8097a55a191c04b414380d2443c5ec406980d2370a020c3d50286010202ac29b013d005600a805480230054008416b802a40aa0b4c0151731017e00a805e82cf00542024165802a0b620b1c01512e9058600a85e882b700544e04157802a061a0aac0150581053600a85a4829700541c0413f802a15c209ac015195504ce00a876c8263005492e412f802a347a096c01519f904a600a89fc824f00547144125802a4fc2090c0152549047e00a925e823b005480b4113802a2612088c0151481041600a8a8281fb005457d40fb802a25e207bc015129903c600a8a1081d7005459940e9802a2ada072c015168d038600a8a9081af00544d740d5802a2a6a068c01512c1032e00a89a28187005453140c1802a269a05bc01514cd02d600a8b348163005459740a9802a2c32053c01514bd028e00a8b6e8143005450a409f802a2aca04ec01516c1026e00a84e0812b0054560408f802a2bc2046c01512d5022e00a89ba811300544f44087802a277a042c0151271020600a89f480f700544e34079802a283201dc015133500e633f912e804310bc95e40138042002c03c80130076000401c8285125900ee4c08f71007500e64a1903d049d004e2378079212a4144870803b007201fc83e8621002619aa03cc01523aa061a03ac015140101be00a92f680d3049468d817d18fd00564e7801480bb112433180d080b300cc05f404d884614b201ecf670c8243d201dc00912b900d67888069206d003e00789aa8043273c4d5401380ba3b84328921f0c163b6c1ee8583110603045a2401193822dba000c011089e01340108013010200d424991270a6a00043108089000606ec0dc834706a2030403a8635079228e42d386ef25c6220c39b4035809a00840408011092600d48e48021002601340008621017e022493092ad000606ec0dc83a3018218d44c18da6806b013401080110c420204956834b22360b1a010c013002200042278f2709a6137c060803d0b82171c0018633004200ec002402180023c9c060844f09a6171c2e08011007a000c319834706a20084893807480430004009844f1e4e134c3bd80c10b8e1704008803d000618cc0268983068e1fcc8678ca6802700440268f710932004c793850708e20d1c16e401380221884026801302aa004485580888027055424c8f710022013416e872b010206ec0dc84930c92047418d83950116044a008c01100260c6c2384013806a122c00882f5096212b4000844f24360554009843f004206ec08e40218a324a1c01081830e71004e008831b0a1a004490d80350ca600040378012806b0044227878c80270bd40c18630802312b4026844f0a6a00443478ee1212a1b6c3bd83a51532280c42e4011809a14d4256844f00220164219862d0102126c01a83a51e0a070c0428013113d00d602c804d086618b40408011096212b401a85c103863ccc9688101113e03042868159090202142c280e900f1016602684af0002115a008c04d0a6a466c25780010ce21a440088059155608fc00485cd03da060c2f8807b13061b5203dc1ed010e08fa02cc4b1095a10cc02c8f33018214342408b3706c22dfc14540598b82171c54384a709d2010c1128b2c8023121c3488671009a14d48cd84b1095a12bc000805900f60c8c1a08345011a004431686030a3a01ac82e808f01823ccc2e78c21094d023e240821904ed0236555823f001217340f681830be21b54043c8010f5e419455081d9156501ee24584af000201d4219835f0a2214345438f3280eb08fc0048183149901662438691096212b4257804d00020d0c1a78059130622a4008862d0c061ea4632851c80b30ad41a883431e8a0d3c257804d0002115c968862c809b000422784ed08de00a44748ba9009a06c431084ad096210cc31689cf02a2053490d80590ca61a44243807b05c6021c64e936706fa3ccc1b180c1132a1784135828b22520b241a18075196a22ec04683b107fa261c91b408d9bba05bc6a240878af619d40ee833f102101ee0d88029027e0d84165826b150e483c89480ed08ed016602680290c420164219862d243605444e781c3095a06c45d488e90002113c276849b06d6140444f83870bbe3ccc14c829f018209ac91f807b03320ccc0438361055218ea043c3230ac6051c0e18317068622e4968854311ea167c0fe8087011a19e4004809303da37543da87ab11f620ec552408d956e0bec3ac88fb10da298c7568b58810f325c65687e51b5e367c445407ba0120a9c1ae4059838610cc316848b013e065c44f82a7201101364748001089e0164088807b095e0134245823f0816070c28081510186)) (q (ReplayFast.packedGroup 6 0x3c79c81750e85018e90d90db0c8901861a280050692000c6e8817f02be05d46cd8ca1120230dc943921b1a7a29247228515195e391c0d68281077a102438e405b84361bea026c003003e1fec94687e68093000c024804d133e17d406f91fd1e65013604d8049809203c40ab4049987e21cc29c83490a0d010605f801f06bd00be05a8089005e23a4070402f822217e458c402d8c9a0d7c1e7802d0031007e1a28003005e472408a9051243e01043ad801f163a03642db4041a1c2438c0ab402f802e0124017804d0082000c08d8f752172046447f8edb131d01360248041005e0d3c1a28a4d00861394089404980060d1402481a5069e005c4648052809300bc02083450006012400b8cd911fe06544298cec8093012409b804100060172024c02f022e479c00d800300c10106140802f868a000c020802f021601240d0402f868a0104001802f009a0a3c22780490a0e134c0d08c5900b50126024804d809a000c0208063024a486c47f806901ce005c222406380820d1400180630342042a031c02f07420134020834f068a000c08581a510d6036447780ef2436088c031404d868a000c035928d009a042c43588ef1e8901ae227800309a60f9c030d03b1525016e44a88fe809b01040178003009a03bc0528c5a80930104946802f069e000c1478061009205141728d0d047e002402d40498082000c017828f00c20a34144831b251a0784686806905ca240c29e84570d3213fc02440698fea124a030c02f01e60424001813d1a1a017604d84ee80b70a3c1a7800313b6060c17288ff028a124c1e281e0809b039c3984041889e000c02084d307ce40ec313844f0082134c1f38ecf068a141c0178d0d0006068c06c80b9051e316447f82e5002208fa020c02f1a1a0d140018041002e013427788ff0992039c61c856713fe1112026c151032a043c22784891782140413e937d01d9010600180171fc2450c42988fe805f0d3c0e1802c803f2ea408a8b1d19d9000600c8029000207044864019800212ec02d804d0082007c0d98025005e006401980010b5e000c0a0818b21c609cc3fc866912062934022c735008a215451f404d803e06cc000804d00b7000409a8b3d0ca20f544bf404d83161fe423f4047831a0d1c30d402f806605041a380bb1a5d00660198141003200bc0648213120500be06982c8803f444c000c01f036e06ec286851109da00040209263028603e42168103206e03141f488550129007e000850d0082007c1ed850d00061444020801f00d24b0417a804d005e011a026c6351252060a017c1bb02820f5451c833d043e0a8a00fc02f068e06dc0dd8511206e48ec88390a1189a007c00d816f2456215407d402f8a1a00ba019c04d0a1a06ec1a88033095a00be020802e809b050402681bd05da484a026c02905da12ea021c01301ad00f60998d0c8073035c2fc8023807a00e407b801301ae0cac01b8075010a003c3398f490ffe002c00980d7006e003c339831b053a008c0028635048e158c5e7865f0196439c01d403d802e00e607b801301ae0cac01b8075010a08ac0078673018205947a585d9001620040018b1d0e661cf43e881e506360a7400284c30df600e41a48de702ea32f201cc0050122351c16281d302ea093201bc039006e03dc071803d02ca04e201ec043007a033a021c03701ee038c0018042807b09fc02d8013006e03dc07180c1021600e419180af01ae021458e896f0bb212f4206897f0ac61e8c026867b01f600f406540378026035c1298127010a058c9ff85230eae03046bd803b00ba044c345803680b7004c01c805b0682004c06b80af095e044c02d80d102c6021411684b727fe01ac3ac875701f61ccc02e803b0a6a023433385ed074e466c76a864f03a60acc2c9854080b7021401c832d01ee08ac00980d7015e12bc089867d09720c8c02d82ed12fe038c3248c870d120594899806f01ea3b0a02dc0af0d46031c934403980720bb418d80be80730bb4068801301ae02bc05f8317038200e404285230182016c6ab81228073034405f8317015e070401c80f70026035c19384b9096e025c288850d1d1205ac094860f0a4e0234367910700c100e614d80130072035a07acedb02d502be17680af064602fc057801301ae0c6c19380d0815f1c5405785950182164401d85d50ac6004c06b90dd019619ec29086bb01ea074c331853323e61ebc09390db053618fc08940f5815e164401d90dd0196148400980d70cc60bb486890db01ea462408980d1062e11242b9822d010902be00980d721ba032c17686b724de0f3c2b190db015e1e0c40087fd0f723b5c3a9812727fe0212057c1130026035c272816b02163b6c310833d255a2072026c4e70099004e00987b90e7a052c060814f01ee17bc84a80cb00de1a0c9f192b30a960c54007803b0ac60e1c34391c121c63cd433386b301a20c8c07d90b7045e098420187e8808705940054013829e03dc0a580c10eb2057408580af008603443a081470ef6172c009415d82ba1d6402f814f01ee24d4068415d8fde052c060833123823ecc007875f0195053e306833b1e12055a0a5d1d52552055a021c331008503c62768001029103be00b829680bb147c02e406b864e0fe479b40379af60bb4868817107fe12d403580370f6503a604d84ce818703c400780e9050a) (q (ReplayFast.packedGroup 6 0x26c960400783860014001801308ca06cc0d781df00ea019a002c01300120014001800d001e001c5ec400f80060024008809a801b0d44000800a80130024002800706a20d1c0068013089a329c01282d51349003600a80098086002400791070006005c003801300f2067c686804d004e27ec53884f907aa2c8c09b82cf26fa11bc3ba4009a53e003a002c043002600348668007001200a400c85af00362f2402f80048037002400ac013000e00940d98c4f0696011a007c00715250036009800d035e000c00b8007011e01ac03b83f11039003600185c90b86001c0308a9280131f9c003c043013611ac00983ed0052002400391e7034e0d1c693400b80da1ada003c0070013010c02440038086002401b80028013000c00d8009209e030a004c0030016006c00190e11a1a0024009800d09c62ea40a6400d8036000c0098ba900fe00f475840098006438400481048017140c0094003801a01c4009800f02a6006c00a8003001649140418f230071003e006807101d1003600a8013003a009400681a70136003a00ec057002600540c5818900363434016801f000600a40178d851d520074751402f8016108c01783c900c500b60098015031a00ca00fc013002a062c0c4802d003e2154249802f804601f2016c013002a0634015c1b300b1007e00d8d0d002600540c68189062e0d4405e801f0006178c042821900f636ba00fc01b1a1a004c00a818b168a06340c481c30036013c0018607003e11541cd83670d26016c0288055010a02f200fc015002600a41d3401d88e63cb407540158136006c686801500d2007200ac01b1a1a13bc00d899f00260b942d78b5f17d6005200ec01307da0034986401b807e004c00d8651003a16bc176802d0002434200ec44f0037007c0e1801b0d16196a00dc01b003a026c0e180450055007600d803f00260ad401685ae8037006c00e8045152500b60178040803b00fc00082ed001a004c00f86b7004a0b240e186b50aa6014a00dc01f002600fc00d800101ba0d441648099003a1adc40e808a803700b40098045007e441c006819d026e045c00d804b013100b694f8045007e00b435b834f14d900b600f86a50101007e01f82a7003e0034016407d882a03f2022c00d00260bb401f90e3003e0234056802d06be16bc1648001031206cc0d7818b00fa1adc22d8273149a207403b84150089023601f801f255a0ad4006835e80f701ec561403f801a00fa045c1e30b22178a043c23111fd02160268d3b05aa31b200ac01511fd01be018806f20dd0206006804080f7108c2f5810526ae021a031c7dd14c9017e0b084a50a1100ce000803280af23a400940238046118c6c184731d39010e0788012806700cc05f403b80c6004a007c11f000d00360098333001e00dc01d800d01e227dc005400d865e17ac021800d025e015c9ab80d480af020407f814880870cbc199800f0016030c0aa8285020e01ea01dc013065e0ccc0078037005e002c01cc0c30072041c049828500f500be1768013065e0ccc00780370646002c056803b0062001400c802502d2437448784bf09ca00ba01dc317007200ec1428523012500ee8e687fd1dae01ec49a808a8073028414280b6801b03fc0064037866e004a011c387120a452c2314013802600dc0ab4013811a010c00985eb0045004e00985b1004742fc011401380ae00ec2ed80130b86091404280570076147c17a80430cfe1f0409340138026024401c80f680af005c021805700be024408e8022802317f40084091846a0042010c021002100d601a8010802f005c008408f8dde0042044c0cd0021020e30983aa80f3020c00840758b1a0042038c61318b101be220801080db1584008406b999a0042033d1390021018e2d4801080c34e9c008405fa1ce004202dc61323bd015e2f0801080ab184c2cc404d8c6a0042024c4d9026100860338020806b005c0674031806a0d82008c0c1002201240e18031014623a4096815b0cfe027c02a823f00e216fc0a3829f0f4e029c25080a90bee1b543fe8ed7071e01e2018c049089e070c00880310d1e4d943bd88b7013e015408080a70242051c0a8829f1e7e1d643dc804d0c0a2eda026c0a70092027439f81e9062a38641c389468023060c024801126ca029c1178503015217ec34782f50816051c09087410eb21cf43dc8ee5013a07a418a840304c100460c182f5009203c4008823f0d16059a024c04911d20302024c0c10162027c02480a3064e013407284e500ae02a409f83e1028e079c05380b30c1e149c036885305e1015e04781db10021dcc7cc8078809b1714060404981820cdc7d9809d0182140c05480b1066e027c024914f014d01262f98685105a07a43da87bb1dae1bb43a582da806b02fc007c035068a000c00780ab0092005c002805b1f02017a024c3450006003c05580170666016c01ac34500ae1ecc024400f80060d14007862124362012007c04d068a000c0078061000a018c4cf80df006a47f42654063a19e486c06d9287021a226c0ba8d6b1bfe11cc0894061801e01841a2800506920ccc0cb845300c501a694384f080c716bc001921b02564a1c1b781751a7d003e00b83450006486c03180e7001e01a419981972236130c14b4069868a017c002400f80060d241a2928d00c600145ee921b065e30dc80c8493021a) (ReplayFast.packedGroup 3 0xae0004002800700064a1c0048b5f24360012004c0430135000e00080030086026c27840078002000c021805c8007004c02180031a1a05c42d7400380020014001813b0061000e0218003000200d4686801700de021a000c013000600a400c8007036e0002003c2ed00150006001803b000200a400c8005031a00ac03980108003001c002800300760d44000800d001e0044004800508ca4ab40ee4011800a062c01483030352343426c80030bc60224010802301d6156407e86eb0169003e002886f262642d40ac831f03c60192006c1510025001e02180070013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30372 : (runProg 6 (evenMask 217) (s30372,get4 s30372 0) p30372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h62 h64 h78 h86 h90 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30372 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z5182 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,(R (R Z6446 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u117 Z2835 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4413 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1183,Z5538,Z1183,Z1183⟩,⟨Z2215,Z6781,Z2215,Z2215⟩,⟨(R u57 Z3013 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4708,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1473,Z5737,Z1473,Z1473⟩,⟨Z2472,(R Z7013 u111 111),Z2472,Z2472⟩,Z3382⟩,⟨⟨(R u14 Z672 14),(R Z5025 u15 15),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1762 u106 106),Z5990,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2697,(R (R Z7264 u64 64) u128 128),Z2697,Z2697⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u15 15) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5230,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2033,Z6550,Z2033,Z2033⟩,⟨Z2892,(R (R Z7629 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z302 u15 15),Z4536,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5573,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u42 Z2245 42),(R (R Z6838 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3078 u64 64),(R (R (R Z7831 u64 64) u111 111) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4730 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5805 u62 62),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7072,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨(R Z754 u111 111),(R Z5048 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1808,(R (R Z6098 u64 64) u128 128),Z1808,Z1808⟩,⟨Z2717,Z7358,Z2717,Z2717⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4178 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z5283 u62 62),Z1087,Z1087⟩,⟨(R Z2080 u102 102),(R (R Z6670 u64 64) u128 128),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2927 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1334 90),(R (R Z5661 u62 62) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2292 u106 106),Z6861,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u68 Z590 68),(R Z4926 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1605 u91 91),(R Z5845 u62 62),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2610,(R Z7134 u111 111),Z2610,Z2610⟩,Z3545⟩,⟨⟨(R u1 Z814 1),(R Z5110 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z6234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7419,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4247 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z5309,Z1155,Z1155⟩,⟨(R u42 Z2151 42),(R (R Z6730 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4682,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,(R Z5695 u102 102),Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6940,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,Z3317⟩,⟨⟨(R u14 Z656 14),(R (R Z4977 u15 15) u62 62),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5864 u62 62),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2665,(R (R Z7187 u64 64) u128 128),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u90 Z905 90),(R Z5158 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6342,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2780 117),Z7457,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3966 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z5186 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2004,Z6474,Z2004,Z2004⟩,⟨(R u117 Z2845 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4420,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),Z5553,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,Z6789,Z2224,Z2224⟩,⟨(R u121 Z3027 121),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4714 u62 62),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1481,Z5746,Z1481,Z1481⟩,⟨(R Z2480 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3422⟩,⟨⟨Z732,(R Z5036 u15 15),Z732,Z732⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨Z2701,(R (R Z7289 u64 64) u128 128),Z2701,Z2701⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4148 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨Z2055,Z6585,Z2055,Z2055⟩,⟨Z2901,Z7644,Z2901,Z2901⟩⟩,⟨⟨Z316,Z4544,Z316,Z316⟩,⟨(R u90 Z1316 90),Z5577,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2259,Z6843,Z2259,Z2259⟩,⟨Z3092,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4909 u15 15) u86 86) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,(R Z5809 u62 62),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7079 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3496⟩,⟨⟨Z758,(R Z5053 u15 15),Z758,Z758⟩,⟨Z1816,Z6129,Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z7366,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4186 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,Z5295,Z1093,Z1093⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2932 121),(R (R Z7729 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4614 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1338 90),(R Z5675 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2330 109),Z6876,(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u14 Z605 14),(R Z4933 u15 15),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1637 96),Z5849,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2634,Z7141,Z2634,Z2634⟩,Z3577⟩,⟨⟨(R u65 Z845 65),(R Z5114 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z6298,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7429,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4388,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z5521 u102 102),Z1161,Z1161⟩,⟨(R u42 Z2159 42),Z6739,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7759,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z384,(R Z4688 u62 62),Z384,Z384⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5699 u102 102),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2418,(R (R Z6970 u64 64) u128 128),Z2418,Z2418⟩,Z3333⟩,⟨⟨(R u14 Z660 14),(R (R Z4999 u15 15) u102 102),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1692 65),(R Z5868 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z7196,Z2671,Z2671⟩,Z3647⟩,⟨⟨(R u27 Z935 27),(R (R Z5163 u62 62) u86 86),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1935,Z6354,Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z7461,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R Z5190 u62 62) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2013,Z6514,Z2013,Z2013⟩,⟨Z2857,(R (R Z7587 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z228,(R (R Z4505 u62 62) u102 102),Z228,Z228⟩,⟨Z1218,(R Z5557 u62 62),Z1218,Z1218⟩,⟨(R Z2236 u111 111),(R (R Z6805 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7805 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,Z4720,Z532,Z532⟩,⟨(R Z1497 u125 125),(R Z5750 u62 62),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2498,Z7038,Z2498,Z2498⟩,Z3428⟩,⟨⟨Z737,(R (R Z5040 u15 15) u62 62),Z737,Z737⟩,⟨Z1789,(R (R Z6026 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2706,Z7303,Z2706,Z2706⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4164 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5256 u62 62) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2064,(R (R Z6625 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2908,(R (R Z7672 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z323,Z4552,Z323,Z323⟩,⟨(R u90 Z1322 90),Z5581,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2275,(R (R Z6847 u64 64) u128 128),Z2275,Z2275⟩,⟨(R Z3099 u128 128),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4915 u15 15) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),Z5813,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2581,(R (R Z7106 u64 64) u128 128),Z2581,Z2581⟩,Z3530⟩,⟨⟨Z791,(R Z5059 u86 86),Z791,Z791⟩,⟨(R u4 Z1825 4),Z6190,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z7390,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4220,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,Z5300,Z1101,Z1101⟩,⟨(R u121 Z2123 121),(R Z6702 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7735,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4657,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1344 27),(R Z5679 u102 102),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z640 109),(R (R Z4967 u15 15) u102 102),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1644 96),(R Z5855 u62 62),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,Z7150,Z2647,Z2647⟩,Z3586⟩,⟨⟨Z859,(R (R Z5135 u86 86) u102 102),Z859,Z859⟩,⟨(R u68 Z1862 68),Z6310,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7443 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4396,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1174,(R Z5527 u102 102),Z1174,Z1174⟩,⟨Z2194,(R (R Z6747 u64 64) u128 128),Z2194,Z2194⟩,⟨Z2999,(R Z7763 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),Z4694,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1438 96),(R (R Z5703 u62 62) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2456,Z6986,Z2456,Z2456⟩,Z3351⟩,⟨⟨(R u14 Z664 14),(R Z5005 u15 15),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1706,(R Z5872 u62 62),Z1706,Z1706⟩,⟨Z2680,(R (R Z7226 u64 64) u128 128),Z2680,Z2680⟩,Z3674⟩,⟨⟨Z956,(R Z5174 u86 86),Z956,Z956⟩,⟨Z1945,Z6394,Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5224,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2028 u111 111),Z6538,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2881 u64 64),(R Z7602 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4511 u102 102),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1235,Z5569,Z1235,Z1235⟩,⟨(R Z2240 u111 111),Z6823,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3073 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4726,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u14 Z1508 14),Z5798,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7058,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3469⟩,⟨⟨Z745,(R Z5044 u15 15),Z745,Z745⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨Z2713,(R (R Z7342 u64 64) u128 128),Z2713,Z2713⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4173 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5263,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,(R (R Z6650 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,Z4600,Z330,Z330⟩,⟨(R u90 Z1328 90),Z5585,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2287,(R Z6853 u111 111),Z2287,Z2287⟩,⟨(R Z3104 u128 128),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4919 u15 15) u62 62) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1593,Z5839,Z1593,Z1593⟩,⟨Z2599,(R (R Z7127 u64 64) u128 128),Z2599,Z2599⟩,Z3536⟩,⟨⟨(R u96 Z803 96),(R Z5070 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),Z6214,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4243,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5305 u62 62),Z1137,Z1137⟩,⟨(R u42 Z2138 42),Z6718,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2944 121),Z7742,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4663,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1358 27),(R Z5690 u102 102),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u42 (R u14 Z2361 14) 42),Z6910,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z646 u78 78),(R Z4973 u15 15),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5860 u62 62),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2660,(R Z7167 u111 111),Z2660,Z2660⟩,Z3594⟩,⟨⟨Z887,(R Z5142 u86 86),Z887,Z887⟩,⟨(R u53 Z1874 53),Z6326,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z7450 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4406,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R Z5531 u102 102),Z1179,Z1179⟩,⟨Z2207,Z6769,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7772,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4701 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,Z5721,Z1469,Z1469⟩,⟨Z2463,(R (R Z7000 u64 64) u128 128),Z2463,Z2463⟩,Z3357⟩,⟨⟨(R u14 Z668 14),(R (R Z5010 u15 15) u62 62),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u42 Z1729 42),Z5966,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2693,Z7251,Z2693,Z2693⟩,Z3686⟩,⟨⟨(R Z968 u91 91),(R Z5178 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1950,Z6422,Z1950,Z1950⟩,⟨(R u53 Z2821 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R Z5183 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨(R u117 Z2836 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4414 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1185,(R Z5540 u62 62),Z1185,Z1185⟩,⟨Z2217,Z6783,Z2217,Z2217⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7789,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z436,Z4710,Z436,Z436⟩,⟨Z1474,(R Z5741 u62 62),Z1474,Z1474⟩,⟨(R Z2475 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3385⟩,⟨⟨(R u14 Z676 14),(R Z5026 u15 15),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5994,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2698,(R (R Z7277 u64 64) u128 128),Z2698,Z2698⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5231,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2038,(R (R Z6565 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2895,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z303 u15 15),Z4538,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),Z5574,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6839,Z2248,Z2248⟩,⟨Z3086,(R (R Z7836 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z555 4),(R Z4732 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7073,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩,⟨⟨(R Z755 u111 111),(R (R Z5049 u15 15) u62 62),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1813,Z6106,Z1813,Z1813⟩,⟨Z2718,(R Z7359 u111 111),Z2718,Z2718⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4181 u62 62) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5284,Z1088,Z1088⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,⟨(R u57 Z2928 57),(R Z7715 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4611,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1335 90),(R Z5662 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2293,(R (R Z6862 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4928 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1633 96),Z5846,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2611,(R (R Z7136 u64 64) u128 128),Z2611,Z2611⟩,Z3550⟩,⟨⟨(R u1 Z817 1),(R Z5111 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1848 68),Z6253,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4248 u62 62),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R Z5310 u62 62),Z1156,Z1156⟩,⟨(R u42 Z2154 42),Z6732,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7754,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4683,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1403 27),(R (R Z5696 u62 62) u102 102),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,(R (R Z6945 u64 64) u128 128),Z2406,Z2406⟩,Z3319⟩,⟨⟨(R u14 Z657 14),(R Z4978 u15 15),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1659,Z5865,Z1659,Z1659⟩,⟨Z2666,Z7189,Z2666,Z2666⟩,Z3641⟩,⟨⟨(R Z913 u86 86),(R Z5159 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1913 117),(R (R Z6345 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),(R Z7458 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z5187 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2007,(R (R Z6490 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u117 Z2846 117),Z7568,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4490 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1215,Z5554,Z1215,Z1215⟩,⟨Z2225,(R Z6790 u111 111),Z2225,Z2225⟩,⟨(R u121 Z3028 121),(R (R Z7796 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4715 u62 62),Z493,Z493⟩,⟨Z1487,Z5747,Z1487,Z1487⟩,⟨Z2491,(R (R Z7033 u64 64) u128 128),Z2491,Z2491⟩,Z3424⟩,⟨⟨Z733,(R Z5037 u15 15),Z733,Z733⟩,⟨Z1782,(R Z6018 u111 111),Z1782,Z1782⟩,⟨Z2703,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2703,Z2703⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5247 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2056,(R Z6589 u111 111),Z2056,Z2056⟩,⟨Z2904,(R (R Z7651 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z317,(R Z4545 u62 62),Z317,Z317⟩,⟨(R u90 Z1317 90),Z5578,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2267,Z6844,Z2267,Z2267⟩,⟨Z3093,(R (R Z7842 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4910 u15 15) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1571 27),Z5810,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3506⟩,⟨⟨(R u14 Z771 14),(R (R Z5054 u15 15) u62 62),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1817,(R Z6158 u111 111),Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4188 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R Z5296 u62 62),Z1098,Z1098⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2933 121),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4616 u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1339 90),(R Z5676 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6877 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3211⟩,⟨⟨Z637,(R Z4934 u15 15),Z637,Z637⟩,⟨(R u96 Z1638 96),(R Z5850 u62 62),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2635,(R Z7142 u111 111),Z2635,Z2635⟩,Z3579⟩,⟨⟨(R u65 Z849 65),(R (R Z5129 u86 86) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6302,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4393,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z5523 u102 102),Z1163,Z1163⟩,⟨(R u42 Z2160 42),Z6742,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2977 121),(R Z7760 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,Z4690,Z387,Z387⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5700 u62 62) u102 102),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6972,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3337⟩,⟨⟨(R u14 Z661 14),(R (R (R Z5000 u15 15) u62 62) u102 102),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1694 65),(R Z5869 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,(R (R Z7201 u64 64) u128 128),Z2673,Z2673⟩,Z3651⟩,⟨⟨Z940,(R Z5164 u86 86),Z940,Z940⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7462,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4100 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5191 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2024 u111 111),(R (R Z6530 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2859,(R (R Z7596 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z236 14),(R (R Z4506 u62 62) u102 102),(R u14 Z236 14),(R u14 Z236 14)⟩,⟨(R u96 Z1226 96),Z5566,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2237 u111 111),Z6809,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3050 u91 91),(R (R Z7807 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4721 u62 62),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1498 u125 125),Z5751,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2501 u111 111) u128 128),Z7042,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3430⟩,⟨⟨Z739,(R Z5041 u15 15),Z739,Z739⟩,⟨Z1790,Z6042,Z1790,Z1790⟩,⟨Z2707,(R Z7304 u111 111),Z2707,Z2707⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5257 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2065,(R (R Z6626 u64 64) u128 128),Z2065,Z2065⟩,⟨(R Z2909 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z327,Z4595,Z327,Z327⟩,⟨(R u90 Z1325 90),(R Z5582 u62 62),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2276,Z6849,Z2276,Z2276⟩,⟨(R Z3100 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4916 u15 15) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1587 96),(R Z5814 u62 62),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,(R (R Z7117 u64 64) u128 128),Z2582,Z2582⟩,Z3531⟩,⟨⟨(R u96 Z792 96),(R Z5066 u86 86),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1827 4),Z6194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4233,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z5301 u62 62),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7736,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4658,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1346 27),(R Z5687 u102 102),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6883 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z641 109),(R Z4968 u15 15),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2648,(R (R Z7151 u64 64) u128 128),Z2648,Z2648⟩,Z3589⟩,⟨⟨Z864,(R (R (R Z5136 u62 62) u86 86) u102 102),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6314,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z7444,Z2753,Z2753⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4398,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,(R Z5528 u102 102),Z1176,Z1176⟩,⟨Z2196,(R (R Z6763 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R (R Z7765 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4696,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1439 96),(R Z5704 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2458,(R (R Z6991 u64 64) u128 128),Z2458,Z2458⟩,Z3352⟩,⟨⟨(R u14 Z665 14),(R Z5006 u15 15),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2681,(R (R Z7237 u64 64) u128 128),Z2681,Z2681⟩,Z3675⟩,⟨⟨(R Z964 u91 91),(R Z5175 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1946,(R (R Z6398 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u53 Z2818 53),(R Z7476 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4112 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2029 u111 111),Z6542,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2882,(R (R Z7604 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z4512 u102 102),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5570 u62 62),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2241 u111 111),(R (R Z6828 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3074 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4727,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5800 u62 62),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3470⟩,⟨⟨Z748,(R (R Z5045 u15 15) u62 62),Z748,Z748⟩,⟨Z1802,Z6074,Z1802,Z1802⟩,⟨Z2714,(R (R Z7352 u64 64) u128 128),Z2714,Z2714⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4174 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5265,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2077 u102 102),Z6654,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2920 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z332,Z4601,Z332,Z332⟩,⟨(R u90 Z1329 90),(R Z5586 u62 62),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2289 u106 106),Z6854,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4920 u15 15) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1594,(R Z5841 u62 62),Z1594,Z1594⟩,⟨Z2602,Z7128,Z2602,Z2602⟩,Z3539⟩,⟨⟨(R u96 Z804 96),(R (R Z5071 u62 62) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),Z6218,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4244,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,Z5306,Z1146,Z1146⟩,⟨(R u42 Z2140 42),Z6719,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7746,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),Z4673,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1363 27),(R (R Z5691 u62 62) u102 102),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u14 Z2363 14),(R (R Z6916 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u14 Z653 14),(R Z4974 u15 15),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5861,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2661,(R (R Z7169 u64 64) u128 128),Z2661,Z2661⟩,Z3595⟩,⟨⟨(R Z888 u26 26),(R Z5144 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1877 53),Z6330,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2759 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4408,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,Z5535,Z1180,Z1180⟩,⟨Z2210,Z6770,Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R Z7773 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4702 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1470,(R Z5723 u62 62),Z1470,Z1470⟩,⟨Z2465,(R (R Z7008 u64 64) u128 128),Z2465,Z2465⟩,Z3359⟩,⟨⟨(R u14 Z669 14),(R Z5011 u15 15),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1735,Z5974,Z1735,Z1735⟩,⟨Z2694,Z7253,Z2694,Z2694⟩,Z3689⟩,⟨⟨(R Z969 u91 91),(R Z5179 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1977,Z6430,Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z7483 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z5184 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,Z6462,Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4416 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,Z5541,Z1186,Z1186⟩,⟨Z2219,Z6784,Z2219,Z2219⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7790 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z440,Z4712,Z440,Z440⟩,⟨Z1476,Z5743,Z1476,Z1476⟩,⟨(R Z2477 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3386⟩,⟨⟨(R u14 Z677 14),(R (R Z5027 u15 15) u62 62),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5999,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2699,(R (R Z7282 u64 64) u128 128),Z2699,Z2699⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4134 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5232,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,(R (R Z6566 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2897,(R (R Z7632 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z304,Z4540,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5575 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2254 42),Z6840,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3087,(R Z7837 u111 111),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4904 u15 15) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1564 27),Z5807,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7076,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨(R Z756 u111 111),(R Z5051 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1814,Z6110,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4182 u62 62) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z5292,Z1090,Z1090⟩,⟨(R Z2082 u102 102),(R Z6678 u111 111),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2929 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4612,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1336 90),(R Z5673 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2294 u106 106),(R (R Z6868 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z595,(R Z4930 u15 15),Z595,Z595⟩,⟨(R u96 Z1634 96),Z5847,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2613,Z7138,Z2613,Z2613⟩,Z3574⟩,⟨⟨(R u65 Z840 65),(R Z5112 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R (R Z6290 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7426,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4250,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,Z5311,Z1158,Z1158⟩,⟨(R u42 Z2157 42),Z6733,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2973 121),(R Z7756 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4685 u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1404 27),(R Z5697 u102 102),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,(R (R Z6958 u64 64) u128 128),Z2407,Z2407⟩,Z3325⟩,⟨⟨(R u14 Z658 14),(R (R Z4993 u15 15) u102 102),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u1 Z1663 1),(R Z5866 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z7191,Z2667,Z2667⟩,Z3642⟩,⟨⟨Z917,(R Z5161 u86 86),Z917,Z917⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6346 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2784 117),Z7459,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5188 u62 62) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,Z6494,Z2009,Z2009⟩,⟨(R u117 Z2847 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4493 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z5555,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2230,(R (R Z6792 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7797,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4716 u62 62),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1495 u125 125),(R Z5748 u62 62),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2493,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2493,Z2493⟩,Z3425⟩,⟨⟨Z734,(R Z5038 u15 15),Z734,Z734⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨Z2704,(R (R Z7292 u64 64) u128 128),Z2704,Z2704⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4162 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5251 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2061,(R (R Z6597 u64 64) u128 128),Z2061,Z2061⟩,⟨(R Z2906 u128 128),(R (R Z7659 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z321,(R Z4546 u62 62),Z321,Z321⟩,⟨(R u90 Z1319 90),(R Z5579 u62 62),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2273,(R Z6845 u111 111),Z2273,Z2273⟩,⟨Z3094,(R Z7843 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4912 u15 15) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1581 96),Z5811,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,(R (R Z7094 u64 64) u128 128),Z2560,Z2560⟩,Z3527⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5055 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1818,(R (R Z6166 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4198,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1099,Z5297,Z1099,Z1099⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6697 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2934 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4651,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1340 90),(R Z5677 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6878 u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z638 109),(R (R Z4935 u15 15) u62 62),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1640 96),Z5851,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2639,Z7143,Z2639,Z2639⟩,Z3583⟩,⟨⟨(R u65 Z851 65),(R (R Z5131 u86 86) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z6306,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7435,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4394,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,(R Z5525 u102 102),Z1165,Z1165⟩,⟨(R u42 Z2162 42),Z6744,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7761,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4692,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5701 u102 102),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3339⟩,⟨⟨(R u14 Z662 14),(R (R Z5001 u15 15) u102 102),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1698 65),Z5870,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z7221,Z2675,Z2675⟩,Z3671⟩,⟨⟨Z944,(R Z5172 u86 86),Z944,Z944⟩,⟨Z1939,Z6366,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4101 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z5192 u62 62) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2025 u111 111),Z6533,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,Z7599,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4508 u62 62) u102 102),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 Z1228 96),Z5567,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2238 u111 111),Z6814,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3052,(R (R Z7814 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z541,(R Z4722 u62 62),Z541,Z541⟩,⟨(R Z1499 u125 125),(R Z5752 u62 62),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2502 u111 111),(R (R Z7052 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3455⟩,⟨⟨Z742,(R Z5042 u15 15),Z742,Z742⟩,⟨Z1793,Z6050,Z1793,Z1793⟩,⟨Z2709,(R (R Z7306 u64 64) u128 128),Z2709,Z2709⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5259,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2066,Z6634,Z2066,Z2066⟩,⟨(R Z2910 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z328,Z4596,Z328,Z328⟩,⟨(R u90 Z1326 90),Z5583,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2278,Z6850,Z2278,Z2278⟩,⟨(R Z3101 u128 128),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4917 u15 15) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1588 96),(R Z5816 u62 62),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2585,Z7122,Z2585,Z2585⟩,Z3533⟩,⟨⟨Z793,(R Z5067 u86 86),Z793,Z793⟩,⟨(R u4 Z1828 4),Z6206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z7392 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4238,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,Z5302,Z1134,Z1134⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),Z7737,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4659,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1347 27),(R Z5688 u102 102),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2348,(R (R Z6900 u64 64) u128 128),Z2348,Z2348⟩,Z3237⟩,⟨⟨(R u109 Z644 109),(R Z4970 u15 15),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1649 96),(R Z5858 u62 62),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,(R (R Z7162 u64 64) u128 128),Z2649,Z2649⟩,Z3591⟩,⟨⟨Z871,(R (R Z5137 u86 86) u102 102),Z871,Z871⟩,⟨(R u68 Z1864 68),Z6318,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z7448,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4402,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,(R Z5529 u102 102),Z1177,Z1177⟩,⟨Z2198,Z6764,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4697,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5705 u62 62) u102 102),Z1447,Z1447⟩,⟨Z2459,Z6994,Z2459,Z2459⟩,Z3353⟩,⟨⟨(R u14 Z666 14),(R Z5008 u15 15),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1718,Z5958,Z1718,Z1718⟩,⟨Z2684,Z7242,Z2684,Z2684⟩,Z3677⟩,⟨⟨Z966,(R (R Z5176 u62 62) u86 86),Z966,Z966⟩,⟨Z1948,Z6406,Z1948,Z1948⟩,⟨(R u53 Z2819 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4113 u15 15) u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5228,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z6546,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R (R Z7622 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z4520,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5571,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4728,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1530 96),Z5801,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2506 u128 128),Z7070,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3471⟩,⟨⟨Z752,(R Z5046 u15 15),Z752,Z752⟩,⟨Z1803,Z6078,Z1803,Z1803⟩,⟨Z2715,Z7353,Z2715,Z2715⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4175 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5266 u62 62),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2078 u102 102),(R Z6662 u111 111),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z333,Z4604,Z333,Z333⟩,⟨(R u90 Z1330 90),(R Z5659 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2290 u106 106),(R (R Z6855 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4923 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1595,Z5842,Z1595,Z1595⟩,⟨Z2607,Z7131,Z2607,Z2607⟩,Z3540⟩,⟨⟨(R Z806 u78 78),(R Z5072 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1836 4),(R Z6222 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z7412,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4245 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5307,Z1151,Z1151⟩,⟨(R u42 Z2147 42),Z6722,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2946,(R (R Z7747 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),Z4674,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1364 27),(R Z5692 u102 102),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u42 (R u14 Z2366 14) 42),(R (R Z6931 u64 64) u128 128),(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u14 Z654 14),(R Z4975 u15 15),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5862 u62 62),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2662,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2662,Z2662⟩,Z3596⟩,⟨⟨(R u90 Z892 90),(R Z5145 u86 86),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 Z1881 53),Z6334,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2760 53),Z7454,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4410,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,Z5536,Z1181,Z1181⟩,⟨Z2212,Z6775,Z2212,Z2212⟩,⟨(R u57 Z3011 57),(R Z7779 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4704 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1471,Z5734,Z1471,Z1471⟩,⟨Z2467,Z7009,Z2467,Z2467⟩,Z3373⟩,⟨⟨(R u14 Z670 14),(R Z5022 u15 15),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5978,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2695,(R (R Z7256 u64 64) u128 128),Z2695,Z2695⟩,Z3691⟩,⟨⟨Z970,(R Z5180 u86 86),Z970,Z970⟩,⟨Z1982,(R Z6438 u111 111),Z1982,Z1982⟩,⟨(R u117 Z2833 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3963,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R (R Z5185 u62 62) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2001,Z6470,Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z7523,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4418,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),Z5552,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,Z6787,Z2223,Z2223⟩,⟨(R u121 Z3026 121),(R (R Z7793 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z4713 u62 62),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1479,(R Z5745 u62 62),Z1479,Z1479⟩,⟨(R Z2478 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3390⟩,⟨⟨(R u14 Z678 14),(R Z5028 u15 15),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨Z2700,(R (R Z7286 u64 64) u128 128),Z2700,Z2700⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4142 u86 86) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z5233 u62 62),Z1018,Z1018⟩,⟨Z2052,Z6581,Z2052,Z2052⟩,⟨Z2898,(R (R Z7642 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z315,Z4543,Z315,Z315⟩,⟨(R u90 Z1315 90),Z5576,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2256 42),Z6842,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3088,(R (R Z7839 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4907 u15 15) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1566 27),Z5808,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7078,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R Z757 u111 111),(R (R Z5052 u15 15) u62 62),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1815,Z6122,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z7364,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4184 u62 62) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1091,Z5294,Z1091,Z1091⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4613 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1337 90),(R Z5674 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 Z2328 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z599,(R Z4932 u15 15),Z599,Z599⟩,⟨(R u96 Z1635 96),(R Z5848 u62 62),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2623,Z7139,Z2623,Z2623⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R (R Z5113 u62 62) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z6294,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7428,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4380,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z5312 u62 62),Z1160,Z1160⟩,⟨(R u42 Z2158 42),Z6738,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u121 Z2974 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4686 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5698 u102 102),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2409,Z6961,Z2409,Z2409⟩,Z3331⟩,⟨⟨(R u14 Z659 14),(R (R Z4998 u15 15) u102 102),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1689 65),Z5867,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z7193,Z2668,Z2668⟩,Z3645⟩,⟨⟨(R u27 Z928 27),(R Z5162 u86 86),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6350,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2806,(R (R Z7460 u64 64) u128 128),Z2806,Z2806⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5189 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,Z6498,Z2010,Z2010⟩,⟨(R u117 Z2848 117),Z7582,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z225,(R Z4502 u102 102),Z225,Z225⟩,⟨(R u96 Z1217 96),Z5556,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,Z6798,Z2235,Z2235⟩,⟨(R u121 Z3037 121),(R Z7800 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z526,Z4718,Z526,Z526⟩,⟨(R Z1496 u125 125),Z5749,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2495,(R (R Z7036 u64 64) u128 128),Z2495,Z2495⟩,Z3427⟩,⟨⟨Z736,(R Z5039 u15 15),Z736,Z736⟩,⟨Z1788,(R (R Z6025 u64 64) u128 128),Z1788,Z1788⟩,⟨Z2705,Z7297,Z2705,Z2705⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4163 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5255 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2062,(R (R Z6598 u64 64) u128 128),Z2062,Z2062⟩,⟨(R Z2907 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z322,(R Z4548 u62 62),Z322,Z322⟩,⟨(R u90 Z1320 90),Z5580,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2274,Z6846,Z2274,Z2274⟩,⟨Z3098,(R (R Z7845 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4914 u15 15) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1582 96),(R Z5812 u62 62),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2576,Z7103,Z2576,Z2576⟩,Z3528⟩,⟨⟨(R u96 Z790 96),(R (R Z5056 u15 15) u62 62),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1822 4),Z6174,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4212,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,Z5298,Z1100,Z1100⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z6698 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),Z7733,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4653,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1343 27),(R (R Z5678 u62 62) u102 102),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z6880 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,(R Z3233 u64 64)⟩,⟨⟨Z639,(R Z4936 u15 15),Z639,Z639⟩,⟨(R u96 Z1643 96),(R Z5852 u62 62),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R (R Z7144 u64 64) u128 128),Z2645,Z2645⟩,Z3585⟩,⟨⟨(R u65 Z854 65),(R (R Z5134 u86 86) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z6309,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7441 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4395,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,(R Z5526 u102 102),Z1169,Z1169⟩,⟨Z2189,(R Z6745 u111 111),Z2189,Z2189⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4693,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1435 90),(R Z5702 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2455,(R (R Z6981 u64 64) u128 128),Z2455,Z2455⟩,Z3341⟩,⟨⟨(R u14 Z663 14),(R Z5003 u15 15),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1700 65),(R Z5871 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z7224 u111 111),Z2677,Z2677⟩,Z3672⟩,⟨⟨Z947,(R Z5173 u86 86),Z947,Z947⟩,⟨Z1942,Z6370,Z1942,Z1942⟩,⟨(R u53 Z2810 53),Z7468,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4106 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z5223 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2027 u111 111),Z6534,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2880 u64 64),Z7600,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,(R Z4510 u102 102),Z251,Z251⟩,⟨(R Z1231 u86 86),Z5568,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2239,Z6821,Z2239,Z2239⟩,⟨Z3072,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z543 u91 91),(R Z4724 u62 62),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5796,Z1500,Z1500⟩,⟨(R (R Z2503 u111 111) u128 128),Z7053,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3456⟩,⟨⟨Z743,(R Z5043 u15 15),Z743,Z743⟩,⟨Z1796,Z6054,Z1796,Z1796⟩,⟨Z2710,(R (R Z7331 u64 64) u128 128),Z2710,Z2710⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4169 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z5261,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2073,(R Z6642 u111 111),Z2073,Z2073⟩,⟨(R Z2911 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z329,Z4599,Z329,Z329⟩,⟨(R u90 Z1327 90),(R Z5584 u62 62),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2285,Z6852,Z2285,Z2285⟩,⟨(R Z3103 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4918 u15 15) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1589 96),Z5838,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2598,(R Z7125 u111 111),Z2598,Z2598⟩,Z3534⟩,⟨⟨(R u96 Z794 96),(R Z5069 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1831 4),Z6210,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4242,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,Z5303,Z1135,Z1135⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6716,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4660,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1349 27),(R Z5689 u102 102),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u42 Z2359 42),Z6904,(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u109 Z645 109),(R Z4972 u15 15),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1653 96),Z5859,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2659,(R (R Z7166 u64 64) u128 128),Z2659,Z2659⟩,Z3593⟩,⟨⟨(R Z885 u26 26),(R Z5141 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z6322,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z7449,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4404,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z5530 u62 62) u102 102),Z1178,Z1178⟩,⟨Z2200,Z6767,Z2200,Z2200⟩,⟨(R u57 Z3002 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4700,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,(R (R Z5707 u62 62) u102 102),Z1450,Z1450⟩,⟨Z2461,Z6995,Z2461,Z2461⟩,Z3355⟩,⟨⟨(R u14 Z667 14),(R Z5009 u15 15),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u42 Z1723 42),Z5962,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2690,(R (R Z7247 u64 64) u128 128),Z2690,Z2690⟩,Z3684⟩,⟨⟨(R Z967 u91 91),(R Z5177 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1949,Z6410,Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z7481,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u15 15) u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5229,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,Z6549,Z2032,Z2032⟩,⟨Z2891,(R (R Z7626 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z281,Z4533,Z281,Z281⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5572,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u42 Z2243 42),(R Z6836 u111 111),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3076,(R (R Z7829 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z551 4),(R Z4729 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u90 Z1533 90),Z5802,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7071,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨(R Z753 u111 111),(R Z5047 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1805,Z6082,Z1805,Z1805⟩,⟨Z2716,Z7357,Z2716,Z2716⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4176 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,Z5267,Z1077,Z1077⟩,⟨(R Z2079 u102 102),(R (R Z6669 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2922 57),Z7699,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,Z4606,Z334,Z334⟩,⟨(R u90 Z1331 90),(R Z5660 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2291 u106 106),Z6859,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3203⟩,⟨⟨(R u68 Z589 68),(R (R Z4925 u15 15) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1599,Z5843,Z1599,Z1599⟩,⟨Z2608,Z7133,Z2608,Z2608⟩,Z3543⟩,⟨⟨Z811,(R Z5109 u86 86),Z811,Z811⟩,⟨(R u4 Z1837 4),(R (R Z6230 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z7414,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4246 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R Z5308 u62 62),Z1153,Z1153⟩,⟨(R u42 Z2149 42),Z6725,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2948 57),Z7748,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4678,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1367 27),(R Z5693 u102 102),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2377 109),Z6934,(R u109 Z2377 109),(R u109 Z2377 109)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u14 Z655 14),(R Z4976 u15 15),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5863,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2663,(R (R Z7172 u64 64) u128 128),Z2663,Z2663⟩,Z3613⟩,⟨⟨(R u90 Z899 90),(R (R Z5146 u62 62) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1909 117),(R Z6338 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z7455,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4411,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5537,Z1182,Z1182⟩,⟨Z2213,(R (R Z6778 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7783,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4705,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,(R Z5736 u62 62),Z1472,Z1472⟩,⟨Z2469,Z7010,Z2469,Z2469⟩,Z3375⟩,⟨⟨(R u14 Z671 14),(R Z5023 u15 15),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1761 u102 102),Z5989,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2696,Z7259,Z2696,Z2696⟩,Z3692⟩,⟨⟨(R u4 Z973 4),(R (R Z5181 u62 62) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z6442,Z1984,Z1984⟩,⟨(R u117 Z2834 117),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30372 ok30372)
