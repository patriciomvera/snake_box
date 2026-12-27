import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s21475 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963864886311043116) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1022418281220735008) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 140750776483900) (lf 14966907023) (lf 14966907023)) (lf 2089211)) (node (node (lf 10403045515) (lf 1035940076561678388) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 140752723837016) (lf 16174686353) (lf 16174686353)) (lf 8120901719) (lf 3277113)) (node (node (lf 1677910037) (lf 1144031966787518550) (lf 1677910037) (lf 1677910037)) (node (lf 1515673) (lf 999887088138846228) (lf 1515673) (lf 1515673)) (lf 131407277777063) (lf 3539327)) (node (node (lf 29140078370853) (lf 9372026979807314968678) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 6494001599448057430048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523735087) (lf 131956026155120))) (node (node (node (lf 1335443) (lf 9371981911925203976236) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 1044959919126413348) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16175079633) (lf 17248952545)) (node (node (lf 9961448974183116652550) (lf 1026919679140855860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 999880490666328078) (lf 31339638579221) (lf 31339638579221)) (lf 123710025195735) (lf 3260753)) (node (node (lf 14563877013) (lf 1144046260438679664) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1153040261795479572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108807751488355205487591464) (lf 94566926450732)) (node (node (lf 1368103) (lf 1022398488803180558) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 140748226265120) (lf 5973286983) (lf 5973286983)) (lf 141303419363505) (lf 125352379449351))) (node (node (node (lf 581639) (lf 9371783754641110941742) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1044959920468590648) (lf 97318524477583) (lf 97318524477583)) (lf 729171) (lf 3178773)) (node (node (lf 14026940559) (lf 1008923976758116410) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296319124) (lf 8560009904213916385294) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709622460577) (lf 3309929)) (node (node (lf 87971266199692) (lf 9372026971011221946454) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 999900282412793878) (lf 17114325179) (lf 17114325179)) (lf 1958125) (lf 98964099989511)) (node (node (lf 3825541159) (lf 1022399588717477908) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 140752387833888) (lf 15638077641) (lf 15638077641)) (lf 2023669) (lf 139646433427463))) (node (node (node (lf 1253509) (lf 1144037462332391470) (lf 1253509) (lf 1253509)) (node (lf 62125695688745) (lf 1022425980218163268) (lf 62125695688745) (lf 62125695688745)) (lf 135804653084887) (lf 3260709)) (node (node (lf 12013756563) (lf 8486529196882861523002) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 1153029266276384782) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 13134568226422340206660) (lf 3473785)) (node (node (lf 1288063580436086798) (lf 139652607492216) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1153025970560958624) (lf 1153011674895384602) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 925805) (lf 126457528508518)) (node (node (lf 15637815465) (lf 1022424877619511318) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697860) (lf 1153029268558086192) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8523817079) (lf 1008908582655574060)))) (node (node (node (node (lf 155659) (lf 1080983768879988780) (lf 155659) (lf 155659)) (node (lf 33538393350157) (lf 1022431475360464928) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074081079438) (lf 140753058463804) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 210015244697710)) (node (node (lf 13624369291) (lf 1008923976355463220) (lf 13624369291) (lf 13624369291)) (node (lf 1482931) (lf 140753059471464) (lf 1482931) (lf 1482931)) (lf 123709622509721) (lf 3440955)) (node (node (lf 2214797333) (lf 14631403640) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 7969786154746709934100) (lf 34638710399003) (lf 34638710399003)) (lf 9076870068535266394278) (lf 810742499852582956)) (node (node (lf 88255274414894044227608580) (lf 1022398488668962828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027664485213765386246) (lf 7010555469509138186272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175194287) (lf 14630838392))) (node (node (node (lf 106501) (lf 6862999539014284247086) (lf 106501) (lf 106501)) (node (lf 1062946280693858444) (lf 1022435873809694758) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709085556881) (lf 3178761)) (node (node (lf 2214731791) (lf 9371981916323250487348) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 675618013457858574) (lf 33538661720085) (lf 33538661720085)) (lf 17114603743) (lf 3424599)) (node (node (lf 7969822190145161576596) (lf 119861129707606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 6493974572352735019030) (lf 4094074925) (lf 4094074925)) (lf 1080992019110461640) (lf 112161864065070)) (node (node (lf 10847144907794660253702) (lf 1022408384407977998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 7969876233336327274528) (lf 7047028805) (lf 7047028805)) (lf 132507057660081) (lf 1080990363332509798))) (node (node (node (lf 1630343) (lf 1080976072432812078) (lf 1630343) (lf 1630343)) (node (lf 105015105904807) (lf 124807857881148) (lf 105015105904807) (lf 105015105904807)) (lf 5973254165) (lf 3293461)) (node (node (lf 14027202705) (lf 963872582892437562) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 1153012773601722382) (lf 12416606359) (lf 12416606359)) (lf 1153045214564909216) (lf 3375473)) (node (node (lf 10738630796) (lf 131956429504624) (lf 10738630796) (lf 10738630796)) (node (lf 17248542905) (lf 999903580947726358) (lf 17248542905) (lf 17248542905)) (lf 1941675) (lf 1026922978548154426)) (node (node (lf 7046766629) (lf 1022418280415428628) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 1153022670682914852) (lf 1679563) (lf 1679563)) (lf 2007219) (lf 8486285994806401679404))) (node (node (node (lf 1646737) (lf 1080959576134516782) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 1044959921273897028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 122609976631447) (lf 3457325)) (node (node (lf 10182836929063844724740) (lf 8855473085556978401338) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989973884518550) (lf 1153040261392826382) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 134705812644037) (lf 3375485)) (node (node (lf 15100813465) (lf 1144039664711090276) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 972862187813437466) (lf 13624713411) (lf 13624713411)) (lf 892973) (lf 13691314296)) (node (node (lf 3959791659) (lf 1022405086678351898) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 140752387964976) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800663) (lf 837764096744439852)))) (node (node (node (node (lf 1138821) (lf 1080987067414872108) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1044959918857977888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 140752388079678) (lf 1712209) (lf 1712209)) (lf 1720444884563640382)) (node (node (lf 1206988890464952324) (lf 1080983769416859700) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1532083) (lf 1153009474932572172) (lf 1532083) (lf 1532083)) (lf 119311374549144) (lf 3195205)) (node (node (lf 5972959257) (lf 1035953272311824484) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455803985946) (lf 882786895388966932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62129454243941) (lf 837764097616855084)) (node (node (lf 99517413531813) (lf 124803965485068) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036163) (lf 1153018272367902752) (lf 14430036163) (lf 14430036163)) (lf 2089199) (lf 15033491576))) (node (node (node (lf 1155205) (lf 918836590242381870) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 1022424879364341808) (lf 34637904994319) (lf 34637904994319)) (lf 8855446076609772716176) (lf 3293449)) (node (node (lf 3288473613) (lf 963882482926272570) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 1153006176531857422) (lf 101716973740181) (lf 101716973740181)) (lf 1144037465621479638) (lf 3375461)) (node (node (lf 12550627467) (lf 1080987070233444438) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 8560009908611962896406) (lf 8523341883) (lf 8523341883)) (lf 1080992019110232232) (lf 1080959577006932014)) (node (node (lf 15503532199) (lf 1022424877082640398) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 7969930276531855818784) (lf 13490512069) (lf 13490512069)) (lf 9445818464107210014928) (lf 1144040758115811430))) (node (node (node (lf 598033) (lf 963865985822670894) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 127558583386172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 48934106587207) (lf 3326231)) (node (node (lf 1812127763) (lf 1035947773545726010) (lf 1812127763) (lf 1812127763)) (node (lf 16577405079) (lf 999900281875922958) (lf 16577405079) (lf 16577405079)) (lf 827491) (lf 3482023)) (node (node (lf 2214780943) (lf 1080989269525135460) (lf 2214780943) (lf 2214780943)) (node (lf 12416589985) (lf 1153035863883120662) (lf 12416589985) (lf 12416589985)) (lf 1958059) (lf 1144016568860000314)) (node (node (lf 11342766245) (lf 1022431474555158548) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1153022670817132582) (lf 1663171) (lf 1663171)) (lf 2023603) (lf 918833291573231660))) (node (node (node (lf 7379454317793767374980) (lf 1008908583192444980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 1044959921408114758) (lf 132503030849705) (lf 132503030849705)) (lf 135804116066455) (lf 3244337)) (node (node (lf 810731505810817156) (lf 9372026955618059157562) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 999881590580625428) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 9003074085041039229124) (lf 3473789)) (node (node (lf 1335331) (lf 131956428701808) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1153035864151556122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676941) (lf 1026938371845161046)) (node (node (lf 12550774955) (lf 124809469181978) (lf 12550774955) (lf 12550774955)) (node (lf 14027415695) (lf 1153040264211398712) (lf 14027415695) (lf 14027415695)) (lf 2089207) (lf 1026932876770050092)))) (node (node (node (node (lf 1597575) (lf 8855464070661142249516) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1022418281489170468) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 140753059430504) (lf 16174948557) (lf 16174948557)) (lf 9445881521099197104318)) (node (node (lf 13758734477) (lf 123157382889524) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 1153022669072302092) (lf 12550824083) (lf 12550824083)) (lf 1126021967331868874) (lf 3260743)) (node (node (lf 12416393367) (lf 1080990368097239142) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078634) (lf 999903580813508628) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 66528037642341) (lf 119858311258156)) (node (node (lf 8412490009117514285188) (lf 124809469067276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8560118000500578123808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454063665) (lf 1035953267681312868))) (node (node (node (lf 1105927) (lf 8412553062806469427246) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1044959919931719728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134419) (lf 3244301)) (node (node (lf 5436219409) (lf 1035940076964331578) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 720654009731645454) (lf 134702591025301) (lf 134702591025301)) (lf 141302345490641) (lf 3359079)) (node (node (lf 10805797013) (lf 1026938370838528086) (lf 10805797013) (lf 10805797013)) (node (lf 17114325179) (lf 1153012774138593302) (lf 17114325179) (lf 17114325179)) (lf 892971) (lf 112162266718260)) (node (node (lf 8486285992611741450374) (lf 124809469083662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 999917875270189088) (lf 14027399365) (lf 14027399365)) (lf 9445818464106941382832) (lf 1144046255673950320))) (node (node (node (lf 1187975) (lf 119858445353006) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715618958) (lf 1022431477373730878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104419007622332438) (lf 3277089)) (node (node (lf 14161191059) (lf 1035951072080609338) (lf 14161191059) (lf 14161191059)) (node (lf 16577454247) (lf 140747018305550) (lf 16577454247) (lf 16577454247)) (lf 1859779) (lf 3375481)) (node (node (lf 4228079639) (lf 126458467909734) (lf 4228079639) (lf 4228079639)) (node (lf 104465954111648) (lf 140752387751958) (lf 104465954111648) (lf 104465954111648)) (lf 1663147) (lf 15034056839)) (node (node (lf 11879653541) (lf 140754333892628) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1153049059096592422) (lf 14698504331) (lf 14698504331)) (lf 1728691) (lf 8486313016404165951532))) (node (node (node (lf 9597722763) (lf 9371783757939645825076) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 1044959922079203408) (lf 11879686289) (lf 11879686289)) (lf 9076770979996205891734) (lf 3473717)) (node (node (lf 10268893331) (lf 1026938376475672662) (lf 10268893331) (lf 10268893331)) (node (lf 1515701) (lf 6789122476433113088020) (lf 1515701) (lf 1515701)) (lf 1892455) (lf 3408255)) (node (node (lf 12013838499) (lf 9371981942711529554020) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 738678303845810208) (lf 112713432342723) (lf 112713432342723)) (lf 8523751535) (lf 15034171527)) (node (node (lf 11745452171) (lf 1022407286104293408) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 140750239547452) (lf 16040730767) (lf 16040730767)) (lf 66527500640313) (lf 1144026467081895980))))) (node (node (node (node (node (lf 548869) (lf 9371909854331165917228) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 124805307662368) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845455) (lf 140751447654460) (lf 16040845455) (lf 16040845455)) (lf 2056411)) (node (node (lf 11476787339) (lf 1080976072835465268) (lf 11476787339) (lf 11476787339)) (node (lf 8855234388183685070992) (lf 140754334449752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8120901705) (lf 3309881)) (node (node (lf 2214797335) (lf 15034171596) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 1153009475469443092) (lf 12416622761) (lf 12416622761)) (lf 128108608413863) (lf 117656804573189)) (node (node (lf 55528894341157) (lf 1144040757646000230) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 8560036935707285307424) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194343) (lf 131956026171504))) (node (node (node (lf 1597587) (lf 1080958476622889004) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 124805710315558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709085556937) (lf 141304291786976)) (node (node (lf 783705509597364358) (lf 9371972909123995729972) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 1153002877996924942) (lf 33538930286629) (lf 33538930286629)) (lf 15101321435) (lf 3342673)) (node (node (lf 12416458905) (lf 139651667968120) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 1153049057888632852) (lf 33539064504365) (lf 33539064504365)) (lf 132506789404901) (lf 1144008872278605868)) (node (node (lf 56628003282983) (lf 1022399588314824718) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 7674701306558673305632) (lf 7047028807) (lf 7047028807)) (lf 132507191877809) (lf 125353386246244))) (node (node (node (lf 1171591) (lf 963882482120966190) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 140752723574840) (lf 131403519221927) (lf 131403519221927)) (lf 5973368853) (lf 3195157)) (node (node (lf 11879456909) (lf 8412679170193105797178) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1153009475066789902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 141302345441441) (lf 3391851)) (node (node (lf 87971266199692) (lf 1144031961552978006) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325167) (lf 1153022669743390742) (lf 17114325167) (lf 17114325167)) (lf 1941731) (lf 98965107179572)) (node (node (lf 7046766631) (lf 1022405086275698708) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1153049058693939232) (lf 15638143177) (lf 15638143177)) (lf 2056437) (lf 139647037456504))) (node (node (node (lf 1646725) (lf 1026916380605972526) (lf 1646725) (lf 1646725)) (node (lf 62125695688721) (lf 1022431477776384068) (lf 62125695688721) (lf 62125695688721)) (lf 122610110881943) (lf 3162407)) (node (node (lf 14161240211) (lf 8855464078357723643962) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270038) (lf 1153030365788028942) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 13134568226422340206628) (lf 3506553)) (node (node (lf 1318945) (lf 1035953273654001764) (lf 1318945) (lf 1318945)) (node (lf 140749837828256) (lf 1153012774407028762) (lf 140749837828256) (lf 140749837828256)) (lf 7584194605) (lf 131955086631024)) (node (node (lf 15637881001) (lf 124809469149206) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 1153030368069730352) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147495) (lf 8412553061706957799468)))) (node (node (node (node (lf 286731) (lf 119858311135276) (lf 286731) (lf 286731)) (node (lf 33538124849165) (lf 1022435873407041568) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065159822) (lf 999906882167013438) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1720444884563640382)) (node (node (lf 1155085) (lf 8855401024664405458996) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1152999579327774732) (lf 12550840499) (lf 12550840499)) (lf 123159866687688) (lf 3522875)) (node (node (lf 3825410069) (lf 139652608131198) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115739) (lf 8560081965106489327636) (lf 34638576115739) (lf 34638576115739)) (lf 9076843046387410583718) (lf 810742494416699399)) (node (node (lf 99517413499043) (lf 1022401787203895308) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736542807803314182) (lf 7969786161343779700768) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17114718439) (lf 139652607549566))) (node (node (node (lf 172037) (lf 1008905284254859310) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1044959919260631078) (lf 1433647) (lf 1433647)) (lf 132505178579089) (lf 3211529)) (node (node (lf 3288473615) (lf 1080962874669400116) (lf 3288473615) (lf 3288473615)) (node (lf 11363464596172608782372) (lf 999881590177972238) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14967070935) (lf 3490135)) (node (node (lf 1269787) (lf 1144034166481862742) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 720658407778156566) (lf 1564735) (lf 1564735)) (lf 1080992019110461608) (lf 963865986829303854)) (node (node (lf 11342766243) (lf 1022413881966198798) (lf 11342766243) (lf 11342766243)) (node (lf 5973352521) (lf 999906880153747488) (lf 5973352521) (lf 5973352521)) (lf 141303419314385) (lf 1080990363466727526))) (node (node (node (lf 335877) (lf 1144026467216113710) (lf 335877) (lf 335877)) (node (lf 96218744414351) (lf 124808529051708) (lf 96218744414351) (lf 96218744414351)) (lf 565269) (lf 3162391)) (node (node (lf 1204243) (lf 9371909862027747311674) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 7010555459613533536270) (lf 12819308711) (lf 12819308711)) (lf 1153045214564843680) (lf 3408241)) (node (node (lf 2214813719) (lf 15034171512) (lf 2214813719) (lf 2214813719)) (node (lf 12819243169) (lf 1153025968278323222) (lf 12819243169) (lf 12819243169)) (lf 1958115) (lf 1035930177802911802)) (node (node (lf 3825606697) (lf 124804502355988) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 140748494700580) (lf 13758980291) (lf 13758980291)) (lf 2056439) (lf 783720901215895596))) (node (node (node (lf 1384601) (lf 9372026949020989390894) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 140752723673156) (lf 11879702701) (lf 11879702701)) (lf 118211661586583) (lf 3522861)) (node (node (lf 10268876947) (lf 1035930176930496570) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1044957168870948878) (lf 1515577) (lf 1515577)) (lf 134705812644005) (lf 3391869)) (node (node (lf 1319057) (lf 1080990369439416422) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 140747823611930) (lf 14161584323) (lf 14161584323)) (lf 16175177957) (lf 139651668025470)) (node (node (lf 3959808043) (lf 1022413882771505178) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027648652) (lf 1153049059767681072) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7986798679) (lf 9371783753541599313964)))) (node (node (node (node (lf 1204357) (lf 123156846018604) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 140752723378208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 184723389874192) (lf 8560262135479863541828) (lf 184723389874192) (lf 184723389874192)) (lf 141304358756543)) (node (node (lf 11610988683) (lf 119858848006196) (lf 11610988683) (lf 11610988683)) (node (lf 1466531) (lf 1153011673955860492) (lf 1466531) (lf 1466531)) (lf 123159866572952) (lf 3162439)) (node (node (lf 5973155865) (lf 1080989268585611364) (lf 5973155865) (lf 5973155865)) (node (lf 11584825526706189451290) (lf 972858889278554132) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66527500755045) (lf 837764092583575559)) (node (node (lf 125906229469349) (lf 1022421578413490188) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777987) (lf 828750296393383968) (lf 15503777987) (lf 15503777987)) (lf 17114718383) (lf 139653010202750))) (node (node (node (lf 1220741) (lf 7896044228741662457902) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 1022431476434206768) (lf 34637770711055) (lf 34637770711055)) (lf 712787) (lf 3326217)) (node (node (lf 5435957261) (lf 119860459159610) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 6051252710184853962766) (lf 99517816152213) (lf 99517816152213)) (lf 123710025179345) (lf 3391845)) (node (node (lf 14698111115) (lf 123159664590934) (lf 14698111115) (lf 14698111115)) (node (lf 8523341871) (lf 1153009475603660822) (lf 8523341871) (lf 8523341871)) (lf 1080992018976014504) (lf 1080959577141149742)) (node (node (lf 11745419427) (lf 1022425976594284558) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 999913477223612448) (lf 14027399367) (lf 14027399367)) (lf 9445818464107210014896) (lf 131950321795184))) (node (node (node (lf 335897) (lf 123159933468718) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 17181728828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48934106488855) (lf 3490079)) (node (node (lf 10134659219) (lf 1080983769819512890) (lf 10134659219) (lf 10134659219)) (node (lf 12819259543) (lf 1153022669206519822) (lf 12819259543) (lf 12819259543)) (lf 843875) (lf 3359091)) (node (node (lf 4228128791) (lf 125358956281956) (lf 4228128791) (lf 4228128791)) (node (lf 17248493745) (lf 999917874599100438) (lf 17248493745) (lf 17248493745)) (lf 1859787) (lf 1144016568994218042)) (node (node (lf 11879653543) (lf 1022435872601735188) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 140748628918310) (lf 1794251) (lf 1794251)) (lf 2056371) (lf 981883686356418604))) (node (node (node (lf 1138699) (lf 8486340042399976734772) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 140754334302278) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571270) (lf 3260721)) (node (node (lf 1237015) (lf 1144016568390189114) (lf 1237015) (lf 1237015)) (node (lf 1405189058262892584) (lf 1153003977911222292) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 9003074085041039229092) (lf 3539325)) (node (node (lf 2617548835) (lf 1144046261780856944) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 140752387784730) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 1080981567239487574)) (node (node (lf 11611234443) (lf 138003608715290) (lf 11611234443) (lf 11611234443)) (node (lf 14966988999) (lf 140752388030520) (lf 14966988999) (lf 14966988999)) (lf 16577781975) (lf 1035940076024807468)))) (node (node (node (node (lf 1204363) (lf 1026915281094344748) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 124805576097828) (lf 130304007577765) (lf 130304007577765)) (lf 14027432081) (lf 9408965512754617893054)) (node (node (lf 7527046280383705464964) (lf 1144037462735044660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 140746884087820) (lf 1482805) (lf 1482805)) (lf 1126021967331868826) (lf 3293511)) (node (node (lf 14563877015) (lf 126457528385638) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998078618) (lf 8560172037099036901396) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66528037642313) (lf 1026915282100977708)) (node (node (lf 8412526037914533249156) (lf 1044959917515800588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1153022670414479392) (lf 1646665) (lf 1646665)) (lf 13577312605488510992464) (lf 1080989263820882020))) (node (node (node (lf 122887) (lf 8486340039101441851438) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 140754334122032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14698569923) (lf 3260685)) (node (node (lf 9731956877) (lf 1080976073238118458) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 7010483402019495477262) (lf 134702322458773) (lf 134702322458773)) (lf 123710025113761) (lf 3424615)) (node (node (lf 10805797005) (lf 9371972927815693402198) (lf 10805797005) (lf 10805797005)) (node (lf 1564847) (lf 7010555464011580047382) (lf 1564847) (lf 1564847)) (lf 909411) (lf 1035926879402246196)) (node (node (lf 1384489) (lf 1044959917650018318) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 8560262115688654241824) (lf 14564270277) (lf 14564270277)) (lf 9445818463007429755056) (lf 1144046255204073479))) (node (node (node (lf 1253511) (lf 1144034163797508142) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 972881979761164350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 122610110882003) (lf 3178789)) (node (node (lf 10403111059) (lf 1080987068354396218) (lf 10403111059) (lf 10403111059)) (node (lf 16577454231) (lf 999903580410855438) (lf 16577454231) (lf 16577454231)) (lf 1859747) (lf 3408249)) (node (node (lf 4228079631) (lf 1144040763820064870) (lf 4228079631) (lf 4228079631)) (node (lf 140750240546992) (lf 1153049058022850582) (lf 140750240546992) (lf 140750240546992)) (lf 9224444023323630321834) (lf 125358016864356)) (node (node (lf 12416524453) (lf 1022405086409916438) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1153022671488221232) (lf 114912724082829) (lf 114912724082829)) (lf 9224480056518695862450) (lf 8855247897879028072492))) (node (node (node (lf 10403029131) (lf 963882482523619380) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 140752723771472) (lf 16174686381) (lf 16174686381)) (lf 9076798002144061472918) (lf 3178809)) (node (node (lf 14429659287) (lf 1035945575730430038) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 720657308266528788) (lf 12416622761) (lf 12416622761)) (lf 57731273252903) (lf 3441023)) (node (node (lf 11476983971) (lf 9372026978707803340900) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 7010501426313609642016) (lf 125907840311491) (lf 125907840311491)) (lf 7584210991) (lf 125358956388452)) (node (node (lf 12550758563) (lf 1022408385615937568) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 972885277557686332) (lf 14966939847) (lf 14966939847)) (lf 1693419988264484952) (lf 1008923975818592300))))) (node (node (node (node (node (lf 155655) (lf 123159933452332) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 1022424878290599968) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159878) (lf 140751984590908) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2056379)) (node (node (lf 13624270987) (lf 112162266611764) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 127558584352872) (lf 1466419) (lf 1466419)) (lf 8120901657) (lf 3359035)) (node (node (lf 3825410071) (lf 125358956970084) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1153011674492731412) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 783720902088310828)) (node (node (lf 88253503491431971867082756) (lf 1144046255204139120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 1153012774809681952) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114734831) (lf 14630822008))) (node (node (node (lf 1597603) (lf 9372026947921477763116) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 1022424878693253158) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132505178579145) (lf 3416479)) (node (node (lf 1187857) (lf 8855473082258443518004) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 6124994650483552600078) (lf 33538930286613) (lf 33538930286613)) (lf 140202833862875) (lf 3424597)) (node (node (lf 14563942553) (lf 123159933796438) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 999883789738131478) (lf 4094124085) (lf 4094124085)) (lf 128108608659657) (lf 810743599364210734)) (node (node (lf 10846892702916925472774) (lf 1022405085873045518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 999903581618815008) (lf 5436416069) (lf 5436416069)) (lf 132507057856689) (lf 1144039658604183652))) (node (node (node (lf 1237127) (lf 119860459061294) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 140754334187576) (lf 105015240155279) (lf 105015240155279)) (lf 729157) (lf 3227925)) (node (node (lf 14026940557) (lf 8486466146488078221370) (lf 14026940557) (lf 14026940557)) (node (lf 1098977826827436180) (lf 7010501416418004992014) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 141302345375905) (lf 3457387)) (node (node (lf 10738679956) (lf 125359359737956) (lf 10738679956) (lf 10738679956)) (node (lf 12819308721) (lf 855766396733718550) (lf 12819308721) (lf 12819308721)) (lf 2056429) (lf 1144013270325116980)) (node (node (lf 3288670245) (lf 1022407285298987028) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 1153012775078117412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007267) (lf 6641611587432091074604))) (node (node (node (lf 1253521) (lf 9371972905825460846638) (lf 1253521) (lf 1253521)) (node (lf 11215841098488869093392) (lf 1022435875822960708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311441649815) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 1026922977675739194) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675349635222) (lf 1153035863346249742) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 13134568224772871192612) (lf 3187075)) (node (node (lf 158331889188880) (lf 1080989269927788644) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 1153018271965249562) (lf 4765294659) (lf 4765294659)) (lf 893029) (lf 131955086647408)) (node (node (lf 1400875) (lf 1044959918186889238) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1153035865627951152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479) (lf 8486340038001930223660)))) (node (node (node (node (lf 286739) (lf 1144034163663290412) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 124809469231136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065127054) (lf 999917877283455038) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 210015244697662)) (node (node (lf 9887652990688889487364) (lf 963869284357554228) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 1153003977374351372) (lf 12148170915) (lf 12148170915)) (lf 1008925627905540248) (lf 3350935)) (node (node (lf 5972893717) (lf 15034056824) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051498) (lf 1153018271562596372) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9076870067985174806694) (lf 810742499986800684)) (node (node (lf 125905692565667) (lf 1022405085738827788) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 999895885037305888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958119) (lf 139652607565950))) (node (node (node (lf 303109) (lf 8855247898978539700270) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 140754334040102) (lf 34637904994343) (lf 34637904994343)) (lf 132506252353737) (lf 3227913)) (node (node (lf 5435957263) (lf 9372026952319524274228) (lf 5435957263) (lf 5435957263)) (node (lf 11363464596172608782356) (lf 1153003977508569102) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 17114587355) (lf 3318163)) (node (node (lf 12550627475) (lf 1026943874704900182) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 7969714098252183502870) (lf 4228341807) (lf 4228341807)) (lf 8855486620552901755048) (lf 119858445459502)) (node (node (lf 127004935774371) (lf 1022418280012775438) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 1153029267484344352) (lf 7047094345) (lf 7047094345)) (lf 141303419314353) (lf 126452763656294))) (node (node (node (lf 204817) (lf 1008923975952810030) (lf 204817) (lf 204817)) (node (lf 105015105904783) (lf 118753900298300) (lf 105015105904783) (lf 105015105904783)) (lf 1531272257321074708) (lf 3211543)) (node (node (lf 1543675923) (lf 123159933567034) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 999895883829346318) (lf 12819308695) (lf 12819308695)) (lf 1153045214162190496) (lf 3441009)) (node (node (lf 2214813711) (lf 139653010899070) (lf 2214813711) (lf 2214813711)) (node (lf 17248542897) (lf 999906879482658838) (lf 17248542897) (lf 17248542897)) (lf 2056431) (lf 1035930177937129530)) (node (node (lf 7046832169) (lf 1022424877485293588) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 7969849213937586257956) (lf 14698520779) (lf 14698520779)) (lf 2023651) (lf 9371729710346070769708))) (node (node (node (lf 1646745) (lf 1144009971320422446) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 1022435875957178438) (lf 132503030849709) (lf 132503030849709)) (lf 122609976533143) (lf 3457327)) (node (node (lf 12147925139) (lf 9371981919621785370682) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 140752387686414) (lf 66524279119913) (lf 66524279119913)) (lf 128108474179749) (lf 3416479)) (node (node (lf 1843361) (lf 126458870562918) (lf 1843361) (lf 1843361)) (node (lf 13624729795) (lf 999903581216161818) (lf 13624729795) (lf 13624729795)) (lf 16175177933) (lf 139651668041854)) (node (node (lf 11745468587) (lf 1022424877887946778) (lf 11745468587) (lf 11745468587)) (node (lf 14027415751) (lf 140749836877880) (lf 14027415751) (lf 14027415751)) (lf 17114783975) (lf 963882481986748460)))) (node (node (node (node (lf 1138823) (lf 1144037462198173740) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 140754333990944) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513271052884049936) (lf 140752388227152) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 9445881521099734106334)) (node (node (lf 13758472331) (lf 1144034164200161332) (lf 13758472331) (lf 13758472331)) (node (lf 1466515) (lf 1153012773467504652) (lf 1466515) (lf 1466515)) (lf 122610245066907) (lf 3211591)) (node (node (lf 10268893333) (lf 125358016757860) (lf 10268893333) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 122055723286548) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 57731273498697) (lf 112161729847340)) (node (node (lf 125906229502117) (lf 1022424876948422668) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 7674674284960909033504) (lf 127008023044291) (lf 127008023044291)) (lf 1958063) (lf 139653010219134))) (node (node (node (lf 1351813) (lf 981886985025568814) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 1022435874480783408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14698602707) (lf 3178765)) (node (node (lf 3288604689) (lf 123158994042938) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 6125039686479826386958) (lf 101716973625493) (lf 101716973625493)) (lf 141302345490649) (lf 3424613)) (node (node (lf 14698373275) (lf 1144037465016746070) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 7010501420816051503126) (lf 1564859) (lf 1564859)) (lf 909421) (lf 95665565057031)) (node (node (lf 15503515811) (lf 1022431474152505358) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 8560226086891635212320) (lf 14564270279) (lf 14564270279)) (lf 8892402629997261095088) (lf 131950456012912))) (node (node (node (lf 598041) (lf 1026940573485662254) (lf 598041) (lf 598041)) (node (lf 8781442908838841073806) (lf 17181925436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12618104419557713788998) (lf 3211553)) (node (node (lf 10403094675) (lf 119859250659386) (lf 10403094675) (lf 10403094675)) (node (lf 12013854871) (lf 855761998687207438) (lf 12013854871) (lf 12013854871)) (lf 1876195) (lf 3424627)) (node (node (lf 4228128783) (lf 1144039664308437092) (lf 4228128783) (lf 4228128783)) (node (lf 17248493729) (lf 1153040261929697302) (lf 17248493729) (lf 17248493729)) (lf 1859755) (lf 117661435486294)) (node (node (lf 12416524455) (lf 124809469132820) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 1153040263003439142) (lf 1663115) (lf 1663115)) (lf 1859795) (lf 1008905284120641580))) (node (node (node (lf 1006739467) (lf 8855274923874838855732) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849681) (lf 1022435876628267088) (lf 132503030849681) (lf 132503030849681)) (lf 8191327264458147414166) (lf 3309873)) (node (node (lf 5838659603) (lf 119861130395734) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058262794264) (lf 6051252713483388846100) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 8707908163813707907236) (lf 3359103)) (node (node (lf 11208532131) (lf 139653010145400) (lf 11208532131) (lf 11208532131)) (node (lf 6778593349) (lf 1153049058291286042) (lf 6778593349) (lf 6778593349)) (lf 15906480301) (lf 1080981567373705302)) (node (node (lf 11745452195) (lf 1044959918455324698) (lf 11745452195) (lf 11745452195)) (node (lf 14027382927) (lf 972881979022753852) (lf 14027382927) (lf 14027382927)) (lf 2023655) (lf 1080976072298594348)))) (node (node (node (node (lf 1335435) (lf 9371972904725949218860) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 1022424878559035428) (lf 130304007577741) (lf 130304007577741)) (lf 15101206729) (lf 17249067249)) (node (node (lf 1171471) (lf 8486529193584326639668) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 8560262104693537964044) (lf 33538930286643) (lf 33538930286643)) (lf 1126021967331803290) (lf 3342663)) (node (node (lf 10805780629) (lf 1144040762880540774) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998013082) (lf 1153029266679037972) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 66528037642281) (lf 1080958477495304236)) (node (node (lf 8412526040113556504708) (lf 140752723214348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 855771894291857440) (lf 4899528773) (lf 4899528773)) (lf 13577312605488510992432) (lf 1080989263955099748))) (node (node (node (lf 188423) (lf 8855274920576303972398) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 124806918275128) (lf 97318524510351) (lf 97318524510351)) (lf 14698569875) (lf 3326221)) (node (node (lf 10805715087) (lf 112162669264954) (lf 10805715087) (lf 10805715087)) (node (lf 828761849185206420) (lf 7674566188674247294990) (lf 828761849185206420) (lf 828761849185206420)) (lf 141302345490593) (lf 3457383)) (node (node (lf 10403094669) (lf 1035945570093285462) (lf 10403094669) (lf 10403094669)) (node (lf 2089151) (lf 999895884366217238) (lf 2089151) (lf 2089151)) (lf 909355) (lf 1080962875541815348)) (node (node (lf 2751782949) (lf 140752723230734) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1153040262600785952) (lf 15638012101) (lf 15638012101)) (lf 974899) (lf 1144046255808168048))) (node (node (node (lf 1384583) (lf 1080987067549089838) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 124809469476926) (lf 1450033) (lf 1450033)) (lf 119311441748119) (lf 3195173)) (node (node (lf 12013723795) (lf 123157785542714) (lf 12013723795) (lf 12013723795)) (node (lf 16577257623) (lf 1153025967741452302) (lf 16577257623) (lf 16577257623)) (lf 1876069) (lf 3424633)) (node (node (lf 4228046863) (lf 131956026048624) (lf 4228046863) (lf 4228046863)) (node (lf 140750240546976) (lf 999887088541499418) (lf 140750240546976) (lf 140750240546976)) (lf 1941613) (lf 125358016880740)) (node (node (lf 15637749925) (lf 1022408384944848918) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 140749300006960) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829) (lf 810742498980167724))) (node (node (node (lf 11476770955) (lf 119860459110452) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 124809469689944) (lf 132503030833297) (lf 132503030833297)) (lf 9076798001593970114710) (lf 3211577)) (node (node (lf 14429642899) (lf 1080981572004216918) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 7231844334202947633172) (lf 12416622745) (lf 12416622745)) (lf 108203214782563847118798918) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 1144039658134372452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 8560027928508030550048) (lf 125907840344261) (lf 125907840344261)) (lf 8523735143) (lf 125358956404836)) (node (node (lf 12550758539) (lf 1022413883174158368) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 122058944577596) (lf 14966939791) (lf 14966939791)) (lf 1693419988264484920) (lf 8412679162496524402732))))) (node (node (node (node (node (lf 286727) (lf 1026940573351444524) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 1022425977802244128) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 17181687868) (lf 999913480043151502) (lf 999913480043151502)) (lf 25502253116)) (node (node (lf 11476885643) (lf 1144026467618766900) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 17181925598) (lf 3959857203) (lf 3959857203)) (lf 123709622509769) (lf 3391803)) (node (node (lf 5972893719) (lf 131956026736752) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1153012774004375572) (lf 1531963) (lf 1531963)) (lf 9076870068535266394310) (lf 810742494416699397)) (node (node (lf 88255274414891845003001860) (lf 1022395190134030348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 6789194540624220913696) (lf 1630279) (lf 1630279)) (lf 1974511) (lf 14630715399))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808794668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 1022431475763118118) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132506252353741) (lf 3383707)) (node (node (lf 1140973581) (lf 1035926878395613236) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 6493929531958414721038) (lf 31339638464533) (lf 31339638464533)) (lf 15101321431) (lf 3359063)) (node (node (lf 14564139161) (lf 1026940576170016854) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1153006177068728342) (lf 4094124077) (lf 4094124077)) (lf 128108608659625) (lf 837765197128482862)) (node (node (lf 10847144904496058220550) (lf 1022407284896333838) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 1153025968949411872) (lf 5973286981) (lf 5973286981)) (lf 141303419347121) (lf 1144039658738401380))) (node (node (node (lf 1368199) (lf 1026932876904267822) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 124807723647036) (lf 131403519221903) (lf 131403519221903)) (lf 729109) (lf 3277077)) (node (node (lf 14027071633) (lf 8855401027962940342330) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296204436) (lf 1153011674090078222) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 10738679948) (lf 126458871365734) (lf 10738679948) (lf 10738679948)) (node (lf 12819308705) (lf 140747555176470) (lf 12819308705) (lf 12819308705)) (lf 1941707) (lf 112162669371450)) (node (node (lf 3825541157) (lf 1022408384810631188) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1153018272636338212) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 6862972516317008347180))) (node (node (node (lf 1384593) (lf 9371981913024715604014) (lf 1384593) (lf 1384593)) (node (lf 91882494582086001678942224) (lf 124809469526084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 135804250415255) (lf 3309863)) (node (node (lf 1220629) (lf 9371972912422530613306) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 999917874062229518) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 130307766132901) (lf 3219847)) (node (node (lf 1319065) (lf 125359358935140) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 1153022670011826202) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 13691297912)) (node (node (lf 3154485291) (lf 140754333909014) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697804) (lf 1153040263674527792) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800679) (lf 8855274919476792344620)))) (node (node (node (node (lf 548883) (lf 1026943871886327852) (lf 548883) (lf 548883)) (node (lf 90673421184014633310388236) (lf 138003608764448) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978770662473870) (lf 1153040264614051902) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 210015244632126)) (node (node (lf 1206973497100812292) (lf 123159933517876) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170899) (lf 8560009903114404757516) (lf 12148170899) (lf 12148170899)) (lf 123159866687640) (lf 3547567)) (node (node (lf 3825475609) (lf 139653010784382) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455804051482) (lf 1153022669609173012) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1908841) (lf 837764092583575557)) (node (node (lf 125906229436579) (lf 1022413881831981068) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430052551) (lf 8560081971703559094304) (lf 14430052551) (lf 14430052551)) (lf 16040911023) (lf 15033475192))) (node (node (node (lf 565253) (lf 9371756733043346669614) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 124806381404208) (lf 26941189316623) (lf 26941189316623)) (lf 132506252353681) (lf 3260681)) (node (node (lf 2214731789) (lf 1144013269855305780) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 999883789201260558) (lf 101716973740197) (lf 101716973740197)) (lf 17114587351) (lf 3514795)) (node (node (lf 14698111123) (lf 1035951073959657558) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 999887088273063958) (lf 69823216705583) (lf 69823216705583)) (lf 1049465172316979368) (lf 119858445475886)) (node (node (lf 11745435815) (lf 124804099702798) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 1153030366995988512) (lf 7047159881) (lf 7047159881)) (lf 132506789224625) (lf 126452897874022))) (node (node (node (lf 335889) (lf 8855401021365870575662) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 124809065988156) (lf 105015105872015) (lf 105015105872015)) (lf 1761367) (lf 3227927)) (node (node (lf 1812111379) (lf 1026940574290968634) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 1153018271159943182) (lf 12416508055) (lf 12416508055)) (lf 1859683) (lf 3457393)) (node (node (lf 4228128795) (lf 1035953273251348580) (lf 4228128795) (lf 4228128795)) (node (lf 17248542881) (lf 1153029266813255702) (lf 17248542881) (lf 17248542881)) (lf 1958091) (lf 1080966174076698682)) (node (node (lf 7046897705) (lf 1022425976996937748) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1153018272770555942) (lf 13758980235) (lf 13758980235)) (lf 2023635) (lf 6862999537914772619308))) (node (node (node (lf 1646761) (lf 918836590645035060) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 124809469542470) (lf 11879702697) (lf 11879702697)) (lf 135804653068439) (lf 3211569)) (node (node (lf 12147957909) (lf 1080966173204283450) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119897) (lf 1153049057485979662) (lf 66524279119897) (lf 66524279119897)) (lf 134705543946405) (lf 3441021)) (node (node (lf 15100813457) (lf 1144040764222718054) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1153025968546758682) (lf 14161600707) (lf 14161600707)) (lf 16175177901) (lf 1026938371710943318)) (node (node (lf 11611234467) (lf 1022431474957811738) (lf 11611234467) (lf 11611234467)) (node (lf 14966989003) (lf 8560262128882793775160) (lf 14966989003) (lf 14966989003)) (lf 17114783959) (lf 119860459044908)))) (node (node (node (node (lf 1204359) (lf 8486529189186280128556) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 1022408385884373028) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 140752388292696) (lf 15101206733) (lf 15101206733)) (lf 9445881521099734106302)) (node (node (lf 13758505101) (lf 1080987067951743028) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 1153018271025725452) (lf 12550824099) (lf 12550824099)) (lf 122610245001371) (lf 3227975)) (node (node (lf 10805780631) (lf 1144039663368912996) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 140747420958740) (lf 105015911211163) (lf 105015911211163)) (lf 66528037642343) (lf 119858311241772)) (node (node (lf 6641602578041397330052) (lf 1022431474018287628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 999900283083882528) (lf 15503909063) (lf 15503909063)) (lf 1974385) (lf 1035953267547095140))) (node (node (node (lf 1613957) (lf 1008908582789791790) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 124809469362224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14430134467) (lf 3195149)) (node (node (lf 5436088337) (lf 1026932877709574202) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 6493974567954688507918) (lf 134702591025317) (lf 134702591025317)) (lf 123710025179297) (lf 3457381)) (node (node (lf 981886983751221386) (lf 8486529212276024311894) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 1153011674626949142) (lf 12819325103) (lf 12819325103)) (lf 893027) (lf 837768495663366196)) (node (node (lf 15503581351) (lf 1022435872199081998) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 1153035864554209312) (lf 15638012103) (lf 15638012103)) (lf 9445818464107209818288) (lf 1144046255204073477))) (node (node (node (lf 79791760605869320014184452) (lf 1080983769014206510) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 1022424880303865918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12618104419557713788950) (lf 3244321)) (node (node (lf 12013707411) (lf 1144034164602814522) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 122055320633358) (lf 12819161239) (lf 12819161239)) (lf 1892579) (lf 3252619)) (node (node (lf 1812127759) (lf 1080990369036763238) (lf 1812127759) (lf 1812127759)) (node (lf 17248428193) (lf 1044957169407819798) (lf 17248428193) (lf 17248428193)) (lf 2056395) (lf 14631403655)) (node (node (lf 15637749927) (lf 1044959918052671508) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 140752387883046) (lf 14698504387) (lf 14698504387)) (lf 1859763) (lf 8412526040109193527340))) (node (node (node (lf 1812045835) (lf 837768494790950964) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 124809469624400) (lf 11879686313) (lf 11879686313)) (lf 9076798002144061571222) (lf 3424565)) (node (node (lf 10256777027746147745798) (lf 123159665279062) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 6493974571253223391252) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9003074083391570215076) (lf 3383707)) (node (node (lf 11476967587) (lf 1035953266674679908) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 6789140497428692369440) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584211047) (lf 117656670634070)) (node (node (lf 12550791339) (lf 140754333941786) (lf 12550791339) (lf 12550791339)) (node (lf 14966988943) (lf 122058541875260) (lf 14966988943) (lf 14966988943)) (lf 2023639) (lf 112161729740844)))) (node (node (node (node (lf 1597579) (lf 1035922480349102124) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 1022431475628900388) (lf 792728653582860428) (lf 792728653582860428)) (lf 16174948553) (lf 17249067233)) (node (node (lf 3154255887) (lf 8855464075059188760628) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 140752387670028) (lf 31339638579237) (lf 31339638579237)) (lf 1126020317460381850) (lf 3244369)) (node (node (lf 12416393365) (lf 131955086524528) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 8560262109091584475156) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 108807751456828358694338600) (lf 1080958477629521964)) (node (node (lf 8412526040113757855876) (lf 140754333827084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 122056528592928) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510795824) (lf 125353252028516))) (node (node (node (lf 319495) (lf 837765196256067630) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1022424879901212728) (lf 105015240155303) (lf 105015240155303)) (lf 981902380672499858) (lf 3162383)) (node (node (lf 11879456911) (lf 1144026468021420090) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296319140) (lf 999887087736193038) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 141302345441489) (lf 3211625)) (node (node (lf 10805747853) (lf 1080981566367072342) (lf 10805747853) (lf 10805747853)) (node (lf 17114325167) (lf 1153018271696814102) (lf 17114325167) (lf 17114325167)) (lf 13355938164704931299370) (lf 98964972961844)) (node (node (lf 3288670247) (lf 140754333843470) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1044957170078908448) (lf 14564335817) (lf 14564335817)) (lf 1666396739890462770) (lf 139646903238776))) (node (node (node (lf 1646727) (lf 123156980236334) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 138003609010238) (lf 62125695688749) (lf 62125695688749)) (lf 122610110881991) (lf 3227941)) (node (node (lf 14161207443) (lf 1144037463137697850) (lf 14161207443) (lf 14161207443)) (node (lf 855785096216887446) (lf 999906878945787918) (lf 855785096216887446) (lf 855785096216887446)) (lf 57731139018789) (lf 3449251)) (node (node (lf 1288063580436119566) (lf 1144046261378203760) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 140750240481440) (lf 1153009475872096282) (lf 140750240481440) (lf 140750240481440)) (lf 7584194661) (lf 126457528492134)) (node (node (lf 12416589993) (lf 1022418280549646358) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1153025970023153712) (lf 130306155323533) (lf 130306155323533)) (lf 16443539636) (lf 9371756731943835041836))) (node (node (node (lf 13624254603) (lf 123158993993780) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 1044959922616074328) (lf 16174686377) (lf 16174686377)) (lf 1777753) (lf 3227961)) (node (node (lf 963853893275631750) (lf 117661435363414) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515689) (lf 7969714097152671875092) (lf 1515689) (lf 1515689)) (lf 108203214782563847118798886) (lf 3506559)) (node (node (lf 1351717) (lf 1080990362460094566) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1153011675298037792) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449927727) (lf 126458468032614)) (node (node (lf 6862972516324592599178) (lf 1130500274231050272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845511) (lf 140750642249788) (lf 16040845511) (lf 16040845511)) (lf 1693419988264353848) (lf 8855401020266358947884))))))
set_option maxRecDepth 524288 in
private def p21475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4436746ad8dbe1b7233bc6df0ced1a9636f86a48d471b7c35a468d8d1a1a8a34ec68d0d391a4635686c08ceb1ab433a46678d5a199a331c6e70d2118ce37286628b7f1b4c2df40578c66015a318c63100ad18ae31580568c5318a402b4d0382fe1392640c57709a63202271c4d109c5139626884e499c318046704cdb89ae336a630c04518c1090e0e9824298cf00cc6334c638c0a318a124c1d1049105ee043817a8b57078c2d5433f8c020cfa0dcc04703710e6602483988c2f180430b46198c02186230ac6010c29186e300861a8a5718042954199806a066224ec6030939126e301849a8643181419044998c06126224fc603093d05f626d817c86e313641b8450d89ae143207fc04501fd028e02180a2813700c404d40f1806603c2279c4d509e5142e26b850a8a13135c284450789ae141a0cbc035032d067e01a819e833700d40cd419d806a06721c0c03707010dfe01b837e870b00dc1c24383806e0e0a18dc60506350c76302831c863f181418f44f589aa13d227bc4d509ed339e2b78ce69953180c6544c87808e321a680c209040a2a4a042c39f1989020e0518083010a156a5b1cb63170a05345644cff8aaa07f40fd85db19fb10dc21c802699f705240a2807b013533e62be84fe99ef159c0c1820c88eb012423a4cf5808a011c17446b198421ac2679c1eb19e30cbc2c086f499df159430346798cf219a6368866899db2f2c58b82a717d930b60f58c2c99d7097411a4c6b8b0e10842db46f58c0e31ac37a4685806600c40a446278c4e1a12674c27b04511ade15586b70da219e2673c031006a09b40f6822299a30eac6684ce58306286a515c1bd14553346668805699c7015c668809099c3161430b4cdf866a0b8a66ec587084216c266dc5830a11336614882e099af1b4435b4cd58afa13f2316c6d70c5a015a662c415198a015a11fc23f0371192e372864a8e771d34192873a8c871b9c3214cd38fbe0c943f54cd1999e18aa31bc65702c9036606c8636885f10bc03846d58dbe1b542df463f8dca18fa667c6e70c6d333602180490811332e19383250e1133260638070998f01c40638362998b18b436b869e84fb09f4038465f8dae197a661c12700e13306140827f00e10c460f48327062132fe082811308ad32f617482e101b6046407f4cbb9952127c2ad843d087607cc65cc1ef004d0a6614c8297190532de30085ed0b16185a354c6df0d5132d606480708d171a3c34546bd8da21af22a2c54511251bd637a86850c1632c62de830c911b17a43044545996222bc23d88770aba151421a888d0bd222142ba856d0fba22ac19385791967181c37486f70dea18222a2c5470a8a126425188989963224c25685450a820cf42954caf98821ba2656c59d04ba094a655c5e70afa1822654c5530baa127a642c3d30ab50c6630281f705220c6223dc47b1909329619985811949329e20c8408994b1be43074c85990a224a651c3c907c132861de8070990b1d0c39f8c1f8c0a307418f8c1f052e0a64642462f8c5e015a60ec6050ab207ec0fe8c1c993f195c33fc6d70cfd1a0e3568682993b140c2974c8d8af21822362c5890b6d14fe362853e8dd70f4c64646258c4a1baa313c6270dd2181a64dc60503ee0cdc18e4c998c3e22ba64bc417098d32562ba80990449324e1cb8c1a99230cd430282910635323e175848f84ba0d62245c48b00da123a23dc135112511d623d85cf08e932362c3855a99170f541e880269913179c2be860a990f135c26d81b89847308c3044c8587b20f5c0134c83879e0f2c0134319866e0c62640c51109fd31fe35d86fa98fb136426d80268d9330843644c7b8af2182a63ccc6b0de931c61488c708d771b7c35d4c7783d608d263ac1e704be08d2639c5510a9a0c62361c6c30a7d18463088c69046931c62a8854d066a0c62637c27b044131b604c822698d71bdc374466d8da219b2634c66d0da21bf2633c0d301e1319617a80570d0218be363862e8a030a542ed80df05c5090e0238501048606e2163c03503a205d40cd42bd857a172416340d98dce195206bc0d901ae176a025c04f009601dc0464c6385160c62630c5f701fd317e14482e2983717d460d4c5d88b611842ed443f81c6125421f450589ae14142ad431782ea06640cb830f8bba0b02124c175033107fe193830e82f7092418b817b03fd316e1fd8c5907320fcc1b383e098b30ec41d983e098af18140f8855a98ab16341e4855a98a7011c0ea807098a3072c1784001801600040e38184989f125c2ad4c4d83da15d41e6855a98972f0c2cc8bb698930d241a28b908b570f042d58530988f0d1c1a8835517bd1976373865c8d271b943494c45884601c219fc593067e185a621c3c100e114de29b85390b7e0c3436a86df0d1130d630184a31869310637b868489e313542784c3f8bee176a61ec35902fe09741064c3b8c060f3424f4c3986f6009a61bc167032201c2255c603086a12ac61ac3d309311a1e2b483290c0d0c3e18786270dd230ac343862518671be430785350c0d30c637c8c2f8dda1a1a187c6850dea0c3c2de860c985b0a1c1864c2b862214e43034c298522309e3028318984b0ef42984c238a7e1be4361c6ed0d85308637b86f4983f127c2ec831e983b127c21d843d004d306e26b858f036e1432295c5f10c3514a6294806f0a55) (ReplayFast.packedGroup 6 0x114c4f147a183a606e23a0c0d500f631f239ac133025e009a238c5790bc2182a1b7c3b70e810b5601e8aad007e2b240208ae305aa0b3c56984710bba0dbc57487a1076e0ec4577873515c11e862ee803f15920104571850115c21d0457787358e6a2b1c22482bb154511c60208ae308e20dbc57444719bf62a8c0208ae308922b841d88dfb15460b540208ae306ce1404274847115dd1d060eb8c9c8e6b17e426f87a08a030d9c1c1447185aa00fc56482cf15a617e43a08449054e2b8456384ef07050b560208ae305aa0dbe08d846505bb0ed424842d5807e2b240208ae3137e26f416e846b08e20b5216ecae9007e2b240208ae305ba140c57782d7059e06dc56e8cb715a617e439a83330f810b7601f8ac900822b8c4df89bd06de0b5c16e82cf0a0203fa1b7c06d07320dbc16e82d49bfb318416a4dfb822a319a6fcc175032d142e0e981e10a15309e14885f505c50a5e14b81fb184d37de27b81dd09e137d62b8837b09ed37ce2ba822686f315b4212837907c937c605e8d109bdf16a42d1855a8b770f3424e45b98b7615042dc4ded8ada109c2d84deb82ba2ae26f4c11701fd379e2ec8495183a0c82353c6a70dd137961cb85f308e518de31686369bc714642fd4de18df61ab42fd4dcb9b96138a33bc4a11a6919be0588265011a333c33744439b9617ea156c6770d5a1b5415684430bfd377e2fe86ad0d99377629185830b61185625286149bb707740cf4dd98c0217c46ebc2890bb537560f4830c9ba709742ce4dd18bea176a6e7c4171945344e37e86fb19ae1ab427185fd02fe344a2e8c5d1057d37166e286fc8d5f1abc36546e38dc61bea6e6c51909c1372e35786da9b930a3c07682c09b8f08a4112818b03e6009a6e2c6b50b39370e19286069a070dcc6814dc18466069262acc55073136fe06f80dd0bb5358e1e485951ac536f62c782528c5336e43144d9f8236367a1f5c3eb0a8e0f8a6ddc0e905e21a0c3244db98c66069434ec22b014519d62a4855907cd194615a80f0881b1a743284407880e1032133c6310cea099a6dbc5410a9e0f9a6b1c5751ac536d61d1862c9b6717d42c781b70a110b9e2a3855904410b7e17385d105bd36c60f183c30a6536be08680cd08a603da6d6c3c907cd363605d8d8c9b5713b41c14da981c2176a6d3c1dd0042035c15d8da589d6066a6d1c4ed0a65368607480090119367e23280fe9b3b0b4416485da85ab0b542ed4d9b8c7202326ccc1a70c66196a6cbc173034d36562eb85cd05c930c63058c310619364e0ec819a9b23076c0cc4ca1806e32826c7c3ab016e33126c6c0790135362e1e48d2a8dc71ab42fe46ab8d561b8a6c4c5bf0db129b61d58a78945329b451484fb14fd361e2b4860698ff179c6448c7f0d9d1bb61d886ec9b0b1ab437d4d8382e606126c0c219033111661c38458987f18141488c3e9aff0a441714b5385222d4a6bec5e10c1935ee0db82e89af3036c07f46118b0218426bbc291066a309a6bac58d0be60e5c2834d738bc235ba6b8c18309c535be199860c9adb0ccc6b5430f85f20a241874c2d864a30b26b5c5810c1d35a617c835c9acf0bac171433f8be20cfa6b2c5e30da9358e0f6855a9a9b17c419e8d4c9ac317c46a64c7386820a442f88c728c33164430c4c198bba30626afcc790c1934c620b83c90b1a34c26aec5dd09e1356e03c8026866f0cdc6314d598902115a6abc28b063d3556145831a9aa707f418e4c6383ee318a6a8c0990aea07b413582249a9f16fc3744d4d8b22185a6a5c3ad198931ce63986169a9314ec3044d478b22186a5a9c33906352b9e5a9815115cd351626284bf1771346e2198d1a9a87190c3154d4180ca124a69fc3cd1a5534f609a8c3a9a7707c46134d398516176a69bc1f118c534d61e684989a67105c2654d31872e1012697c36b06fd34b62f6858b0c2933e619b8cf89a5715d404c83e69a53143c1c385069a4f31e4303417982f2065a692c135183d348e2c585ed1a43143428381d70a65347e0a58b4a9a3b036c6304d1b8902115268cc0830811345e5de8baf08a62cca68ac57106fa13c2689c2eb057d344604080a29a1f189436d4d0d824e124a685c1e30a59342628985fc9a0f07c418f4d0597862ef42fc8b9a9833065415f46f78dee306267cc1f7184d33a607b864b0c51338e20b83c9080933561e98498997b1644254861499772b0c0a98aac98eb07640cf4c6d83c214b262dc27904ee01c2624c4a1086a1262203c54f080d1bde5f985f9182d1bb61b383988dcf164430a46e5890217ea042c04101091b7e0148ce28dbb180c65d40838086020a36bccf519790c5e01a83168da7012462d46d189a633e2367c4d319a91b1e2b78ce8847f011c11f46c18af631d235cc57518d910fe22d843e8d670d1c62444e189a21382074c02b01d113f626984fc830f00b40c34185805a06121bbc02f06ed0236014808c811f00a404740918052024207bc03d01ed028601d80a0834f00fc0d341a5807e06920c4c02d031106a601f81a8871701041c5438d80820e321c4c041071113fe26984fe8d5f1bb435945bf8dee16fa353c6f70d711a8637b86a68cc31b1c330463b8d8e18ea339c6c70ce51a6636386a08d2f1b1c34c464f8dae193a322c6d70c891a3e36b86968cd71a3c33546ab8d5e1aaa329c6af0ca514fe368853e8d6b)) (q (ReplayFast.packedGroup 6 0x36f60db8dbc9af717d46bd4ebf9d7e1262768c51712f13b3e29884f29bef37dc03783bd032e13ca75cc563042130961f583e7006e320a27bc4f3184a13da61cc18f187137de27b8df7032d3aa613d856f0b6d17462e085d09b8b37147548eb89d9b335c35a84e3040a16720bec289031605f2765c11901fd3b26287859c82fb07d40d9817c9d8f1594271449b88761cd424d849d087a3b161ec80269d8706d40be443b88760f5c24c4ec1879a02642ba83e89d7f17542ad4d078516341a75ec427013219d41f58d030d7131162148c4485cf0af4173821f027a127a11dcdc508e2098413186fd1d7a19b401f803b04753af623886fd19ae373437d86ad1b8a14642f08eb90bf6044c1d3868118a13aee2c384a308153ae628c8eb78dc611c26e2c5790abe11c428c8dc4995b163c6d981b70a1e32b22c4c58903da09b42b78253058e0882618c6e90a7a30c275ac4171b153ace3438c791ad919de21a86769bbf377c2ce4eb18652079c12f868719ee19ae33586f29d5f349c305442f885a10ba756c5610bc211c428c86fd0df61be466b86ad0c4a138c2fe82a30c0d3aae6e18caf1859375614383231ba93aa612e82eb06b5389e0e18e269c8b047c72240038082000a6ddc10b1b75363e0888d8e99ff181467f42f582260bd222fc1c308bd37466438dd09d4f1784659431783a20c5a74ac1071d2916960f085a499930114664425985f20962719c10b1c6538fe1d48e3e9c2f06f470b4ea583c614c2699c4a31a65351625c8d449a13178c6844da583ba3692751c1151c9539062598e409b4707746d14d83837a360a1bcc3cb06f137362af8dcc9433150c50c4651823e19426eec56b1bb936060ec8d808da3179c36846cf8bce1b3a11fc1d3047d10fe1b5843e9c2702ec70942d580760b52280c3b10a013a061dd8cb6849300d41244cb982a22b42147c28f1d010a666418299025a0c7a36ec09909aa0f3436e83e90ab604bc099837b197130c6620830c832b17740ca86b91bea07cc0f78027051e03b416245358a6a14e46184ea185120be460c4e9f8bea1432661c1df19853a761c0801f01353a6e0ec81969d330f042d781e10a653a5e1df84909d2b114c06880f69d27165468842f58bf20bd2748c03d020e18b26aec1971aba06622d2c5a51d1f086c1414e8d8b2a1022745c1130c593a2605f8d109d0f15442ac840e81b303640b24e858a8215441104e63818a398a4e7c1e1139d021e04480870ab53a0e06481e10b5e0a0a740c28d004d39fe2c383c90ada156a664c117199134e63028d3898af341c62b8e7d826204b463e4e7b848e39e605f808284b30a2415f425184b215441284e778af608da380c7010c1d39d614883351a7539c608b8e7101fe10f424c4e73831a05f21f1c3e307ce15c42804e71822e388c6bc849e9cdf0be462f4e6d8b920b8a650c56d03c216bc65083e09cd715846e14e6998c2388c2ed4ce188da03fa30ec61d19c1399e20386ed1c9e0f242c6840a9ccb02dc31b4e6387ba026a6d4c0e31b51398603a8e6088bf08cc22f4e61814e023a72fc1730349397601783a50c5d396e1da80709cb318f472bc68d0825117e27d81a884530ed4092845f096e123210fc21f0a9208a2206c0f7081a0e3272ac5f50a5d374601081b9052a3742729c3bd0705394609383c30921393e1b383b106fd17be059808e895f17bc2578d469b7f36fc07f4e4d85a60b6c2ed4e4b81a603fa6dac0411b69004e009801700e10ade008801500e10abe15b82af0bb539261cf84129b43333c6d0436986d20e02723c1e30a5d391607882b10572176a03fc58d0a1101f603e807f0ab5390e2318e3a9c830efc08d8463091936ae1de8daa9bf307446fc4e3f86ca13ec1c54e3d80ea023271dc11b1af138e61f883f90ab538de20383c9080a36dc709c5951c25091e11e82470ab538d606283db00fe026a719c0cf054e03a2718c025072606e26d1c3bd1b4538be27582c69c5b046c23180fe9c5700fc714c6310d060bc2713c03f074613ec3188e258cce069a711c46901be03fa621c1b9003a028a34bc1bd02e6061a1c4c1e303b613ca001c6970c5e000c1c449cf8192310a1d3c02f074e18ba4e3c9c709f6273a710c45313c938760408c7c9433155470e49c9808a011c6ca49c5938a286451e82a91391387e05489b49c3b089c4b582249c3716645044e19854a042c074491b877e124a450c4d71142247c48cc5111235228628c85131231227e26a84d7113a228428b889e9c1b19f41784a2b9c1a29a41d28a78942f285c5158a209c2f0aa46c145ad8b5a14a270ac0bb1c2701e40514e11806a00c41134d938c5e17e434082f6939701dc046496b89aa136c6c948a792d6229a4e2ce1113960a8c4e24e11854a0a9c50d4a178392070c50b4e0f805e00b450e4e0d875a0ea45314e0b815e02dc4cb4e098c5a18ac31c8da18c863682703c54b0aa61012702c2b512c9099e2cc8266993b0ed464e496b8a2222aa4b2c4d509b626f24b1c96512c614644b549658a26145c4b24e0389be2812700c5cd0baa11e41f9847694872a2454085f9148537fe26a84db03ba066a65bc4d509b20e0a348c6910c61327626b84d908be0e62133c22f04cd1d06019874094fb1444537ca2113ae0a9c52049e387720e0a218c3b9018a0f7421849bd83b6066a3e0ca6f14fa) (q (ReplayFast.packedGroup 6 0x1be435486ad0daa18946ac8edb01e60bac16f829f05322fd445a832510fd0a7e6fc8bcd053e24bc43845eb91823714444431b83f20c2c429823505120be418d82e10bd636f41988333116a354441b431b85f20a242e085cf0bea17441608f2705be05d40e881b907a6127c09c835d06360d622f5c28910a60c2c2f0823503f239bc30683d30df639c42f588cd1181223e76b837b06e11b4624282ef0bfd1a2621d8ec5093114fe28986d0861708d40fc830b16a6237a185c1f9121e214c2458935061614fc44d45eb88661aa43568d591ace3b6a29fc287064a249429f86890dde0c34343832d111d14fe2f2848108661ab42f586d50dca25bc52d850f065a36cc430430b83f2214c49a8481091608d448783cd06163544695886108320cb43118c0e861707e417c828910a624d42f284810866122c11a890f079a205419386ab167629345fa86ef0dd2188c36a832d18820c2c4308b6904e614fc1ac8e7105bd252636e827b128b154464a492583d607a4447c8611aa22052429c4ab046914fe0958815062e0c4409c832d06b20d74430831b84e6188a11ac53f066a14fc0fc82350916253449284810632214c2588333181908d629f81f90bee0a4469d894d100a17842b48c2906320c6c0f288530b020ccc757860b06521bf4447866d05f20b840d08317046a123e09c848e919b0be41ac835d0c4609ec13987fb109a1a9e19381e90ad233c229fc1f90d4e0cac19d88cd1bee0a6c0fc8903129a214c2f0858103d6182c37e86f919ae189435588051d4215d404c894509a2159429f823b078e25241f48d030d8d392e13583588d4f07e446686a71bef253444785e11b8b0cc419282870c1a14d437c86251b851a9e0fc8903129a1784198860d0df2189435588051d420a644a286231b8a25220fcc1f916a61a9a6a7c319052e06e25a9c13519211a9e0fc83410be218746a782911a762d4c63886d7034236f4402888f0d4e24943438d290ddd36f617c8e4a9acf03cc6b34d4f83f20d0425741f9867a07e22c2c5850db907e60fc85f11a8d34a62f2848108661aa435684551a521b92497c6ab0fa9217621984810bca293436a48118a2e3c44647859c8d570c9c6c341f9867a07e42578f69091623344a48925111e158421984810bca0c941438dc3149a353a342c1ed04d636f20fcc1f90be212bc7b48ea11cde03cc4a48925128a10cc24085e50a32115c35586e483f33da47b781f91022158442e425b819e36ea0fccf6f067a12bc7b485f10b260cfc1a1892f1e3606dc60d84010726094412d835706a607e417086851e0d24be35381a11bee0bac4a48561125e1b6c3128607119a0c9c402492f9db63c444974df785c20a144668805124a251c1938d871e461bba46dc145029201ec09b4897832e37dc767485d919a214c7b5888e9023204446d889710ba15a47b5c32d1d551a9e4028f6b111e1a9c3434f6f9eda3dba7b8c1d305053dbe17c82890be20cf41708e4b862e03bc7258e6e9edb0cf42574f6b929213fc4a34f698be23d9e19e861c9e0f0a4c7834f65818234427b1ccaf06213d862ac849e9e9700d401982c49a8f12b46a34b3b89163d2c49a4acb97122cec0a88aca9ebf32ac22a88d9070e306a7aec1d103713d6e28c8dcd1eb311142fd4d19812e140468c4f57980a2ffc2248b169eab0eec2494f538132051a7a8c56d006e00c46c54f4f810e04da7a6c1351aa93d2e2408c04989b18042c98c4c9e9312b43734f478d5a1b927a2c56d083236b26c5c41907920f9262bc0f31e890a6620c8d8a85170a2c0f88c570d72062c14c4f4585d6317a7a1c3e307d13d0614480ef05fa0b0279fc58b0a0d3cf62f28d890dc93cee05e80829e73109c69f4f378866356279ac3cd07cd3c0e78186f09e6717ec22284e0887303f421c80e49e6317d41704f2f8a4636ca6b2c4d31ac933fe2fb8cfe9de70f9c77983e89e5b216c0db895a9e5716342834f29851e176a793c0ef1c953c9625c8d2a9e4710cc2f5449d87a612720a1c0310066050a790c3ad0c593c7e287837309e13c7640e8511104108e601f803b04713c6e02380490a193b8e2bb8ee29e33145c3724f1782ea0b9278ac175037113fe2bb85170bc613fa789c0cf01d13c4628b85e30bf93c3e25c842308760e0a2f5c4d30bd53c361e984a309393c2e1ec83d7051e009c0c582be9e13159c2704675813219d464a4317862e0af221ac4350bb53c1e14a80269d7f16541e984a3093607d475f4c858b2a3212782c1b705c11b962f286e48a6701b403585329e0719a410845eb8bd61b52780c1a105d60b826f9c0991c2237ca77fc0d501e13bf60c682209c2305a40778ee69be715d42a88db71be638440c88c449df712a46a343e38a8e156411343b187d60ec41f14ef9806a00c410f4ef7826e03540a443438b260d0c2954ef5812e02540514d598bca3562779c42307053bc620b8dac9ddf008c09b4da99b5204da776c09707d53bae061809a9dd3062c1134b4196822e5a65cc19105792d0665c8b409dcf02640a44ee58a1206843604ee38a2e167261cc5dd18711abe2af85191b9a1abc2ce4ee18a823b7e2a783e09dbb15ec2ce4e578292030c67d4c398ae213c461c84f280af395c02b4edb8bca12042ff4ed9824203c276bc049072a009a76ac1d5037134662a885550ab23462769c11b01fd) (ReplayFast.packedGroup 6 0x1b8c22a41ad8ac2165c2ee85c10d96143c28585170a3224143bd877d129e142415c82bb01da03bc34886cd035a0974403808b027a355446781e90d560c9c781450982da17242e081491dce025c17c8691057a0c5c0ec85088a171b2c28785dd12a62424288867512b20be40b685970bba1704348850b057a0524773824903b2030c284c5090b1e0a0a285c7850f1217742e082bb01da03bc366880b035a022c09e883b1aaa1bc446a866903d20c9c75c41ad8a1614041f581ad188a15040e985088a17141c2858c451b6d06b61f483eb0a9e320c62281ad0a111b366f9857518b602641f18c590a0d1b2e2b0861f0b2e17743a6878712a625843c489090f0a05b42bc86750b3a1b3436586a30c4a1384763860706e611141ba844b02fe1f941a982bd01de20ec1f584bf1d3231145f78a9d177606ec057820b021e1b7a41dc099027a202c6aa86ab11a91f962ee869105722c2c6d88b088d5f167435786cd088a1ab46f1474d8c3e03f42bc85e10bba05b43a686e50bfa17ec175847f088a1a4412e86af120a2fd4493474d8af2158437086b50b3a19d612e82f90d2103f62e485c50b86242c07e857b0aee216c4ad8d6319f2214c40688d7192e24aa07ec90b0bba25542b080fd0dc21b6c35a86250b3a166c303825d08223b3433a880c81fb17744aa85c10dca24ac07e85fd0bf60bac222869104ba1aba07ec78d0f16165c2f1895b03f20be473781b5036206dc34880fb01fa09746228c830d5e34ac1b98eed05051a460b683588a431a44290474b8bc23d6a187c8d9053323ac4748561107634c44628d3311da17a445c88d1061e182437e86b50e961d3414c87e51a7e3b042ba84110972108c2cf843b093609741c181ef1df90a66194829910e523ae3108d32907734c44628d3311da17a445c88d1061e182437c86251966361c2b087e51e7223a2187c6030e961d342bc858111d220ec2b68ebe853315a469888c51a6623b445c862111d623a42bc84550dfa1bec3f088e10ae20c3c2ee82989b7b34fc76081951e1d34ce45c88d102da34ca476c61f11d936a630f85f11e91362e1da83989b1306cc0fa82529ae309ec64a4087810e36a26b3c0db1ab3020409b4d4195da05445ac4d31917219dc4684d0f97ce2c342248be09007200c33b880c9a0f10641f04caf8ada32ba1bbc4d506ed340e2108eba85eb073c17a468586761a12678c56d1b1532fe1498ec28acf159c6b84c3787863a92314c03f0c511ade0168e2a8c2b159c6b881830d6d129625285410a8e18542e784988dcf1294373492f86c616dc181892e8dcf30dc2e786e6997305b404c85751dce051c06a8f4e8bdb17b479f43cb884e0f9c1f58db70796394c6f64caf884e16da64bc6ab1a1e1b92642c4ad19a930de2528cd4985307641b147fb9df2180c3fd4c0f80d235025fac4a7192d2f362688d891bc52da60f5830c9677161c2044a5b8af2166a526c12b028d25263018c84911f188444749458c4224d60b68924905b354441649318ada109c1e183bb1dbe37b2492c421124924be182842e911f109c44742558ab20952492c4a30995237e4468127099123361fe855a918305b41af488f8ada0a7a446c4c91d2e132a444c2150436156a43fc139197201c2438c16d06c5218606a8ed890bb3ad44824853894e34c2426ccfd1906223c013482b812a0f3c1f346c58ae2320c3628026902304d478646cf8aee2042363c5170d9d1b161bd83e0841f14d4757412983ce097c10740eb81d604a20a1c1350286307c3628147002a0164683809a8d8b04d40a18145183e005c362469984f632542a8856f04f616cc75483c1013210ac34c86c7186e0d8a14cc0e705311fee4a286dc8fc3146476647d58b0634a236aced70a191b1602d80f08d4b01941414699860a0c0c6608071085616da349c39106e1198e01b803107d117ae1948eae89e304ac61d44e583d20c9c3558caf0619110e28c84431b9911562f08c8c889b15e44464413850e0e2e2198f3c86ef135c2948a88854317d4795429f84e61b1214cc48108661a94356844d1e3e1b9211dc699082508d612482de83f30a2417c82e081eb0a7c19a829f046a07e411d82990bc20cac19d80f5106e21c42c0860b0df61be435286ad0c4a1a1c45a87e11d820dcc255848b118210cc2408edb089a0a84152885c81eb17846e2882b0b02182c37d86f90d4a1aa435686250d5621fc3ea8ec106e612ac2f5843309023b6c3728d59089a073c07a8dba8533180c3ca879311be226c19d88611ed615742b485610aca20544b989691292243a11dc1f9046a0a7c14c85e105360cac11d860d0df61a9435486ad1db60ddc372423b83f208d414f82990bc20a6c195838b0df2189419d88531182213447b86ab03d616043fd8ea1013224b411d8f4512610e2e195860c8533237c255893507161aac48788151d420264760896906e6159414c84e512e6335c28c86e10dc90e2e49a86ef0d4a1aa43568edb0dca24d414d8377839e179424084331ab2115465f80f507460bc46dd867b0cfa1134349866306ca0e2c289837689cb13946e6817f0d8e25ca18dc56b09e10c2e0d982e0853f08d45a9830b10a6178418d85eb0866120414f8331066622d443888371aa21f8434386ef0dd21aa46108f5e853f1204219885309160c2c2f081f914b6303c30686230df6)))) (q (q (ReplayFast.packedGroup 6 0x10a40a183370bba1884432414388520cdc6b8814303e207b446e885f065e35aa214c42912190abe0b685dd0b8e17142e185c10ade09ec77c8363055e0c0c18285bd1d0a10bc21685b31e3614ba214c5c7186a24220a1c6f90c4a050c3c8878f12962434692842311ba1aac4094143866e188437c80030aca0cdc26881430f121e1448486990ada109c447880b10b2079c2c086c3078e0c5635883e0828705b437c86250dfa335c19b85c70b8a170c2e083150ed21d9c0a188bd0d561fdc13d84290f350c560b680030aca0cdc2ee85c90b8e17042b68c3b1a6a3af43ae83cb1c8604f417c83148a7b183c306853d19611e6e2b7827b125d1df619b85c11ecd187619c861c8ebb109c26646b188320f242c3856d000617742e285c306e614042048e790b6a143c6b686b11e111d6e2b683e08c2f18842dc45bd8ade3a142db44f18b8a170c73f44878cc21a0219bc5bd066e000c2e3848719de1e443c7890d187604d446e83270846204a243c4f1090e15e43748c210c1e16f41988b5319560c3c6b6828b107d16f64a583378dc6242437184f1090e15e4001855f0c2e24a42f4860919661bf437c8625000619b43c2878909e215e42af85c10d9616f440586ab1d9a23542878511066e25642c68ee510b1185e37187850f1213c424385790006157c30b860f0dfa1be43128cef0d96202c766851110a62562365c5c50b8605f446246178dc613c42dec32b06660cc442c8c6311a9121e24386e9184213c44ae84ab127e17a42de8608890f25743da87b3123e349447786ab0846208a1cbc58d0bba171c2e084a71bca0e5c2438d208b7b13c42be85790b0225fc14588688aff15e4307450d83ce097c73b450b867a185a278c4730a1613c430f894a8a1711cc2e0850b1e92252a285c4730a0f170465e44f188e6171c642447392c211cc47985c71a7a248a211c0990b8e17142e185c11d8230ec2118d3e88e71f0c3df85c70b8a170c2e0896108e6209c4918ec1187634fc04c842385760ee41578305084511ce239886d12c2171c491832d187604ac0d14473924625d44b086770676142a214c871055e3a121f6c2f91c760c5618b82e48007000c2ee831512fa0cf42e08d4712a50c5600185dd12a60fb43748c2116a623941988c8912ee0a2c431831508510fb600185dd16a6239417c879f0f46171c1f64429800617744a98b5311ca0be43cf87a30b8e160430586f90c4a0fb6355891510360aec61d4315800617744a98b5311ca0cc42e385bd0bce25dc145886303d63294617831509e2245215dc0991a7e3b041dc83ed02920aec077842398b6087a1f6c16702d621fa001c0f507da178400186e9184235bc00186e9184211cc1f685dd1afa0cac21188391e9a2152211c33107d9000e2e38c350005006669f8ec11c22108c21480370a020e0c00c8df300e214340eb85068007000c2ee857f119e1aac403457f8bba21720bec57502f9000e2ee83ed08e6178400185c70b8215fc48288550b020ccc30586fb0d96214c49346cb98e234a22bfcd3d026a1d743ad8c1e88e7000c145c2f906760a2a1f6c00307da03d4239861f1a5913fe19c883a88e703d425483ed8bba171c1f6812b12aa30ec48b43ed908e0cd419582f901ea177447381a3103a1e9c3d2891702da171c2e285c31be638447738cb9057634fc173827718890a2e2e485c11e09068e7b186aa82fb37cc145400390e605f42ee88d10ef61df400189790f321e5c47085e10b020cbc30586f90c4a1aac48888171b7a03d2001c8d111b2234443986230d962344439862302fa15fc2f1877d0ef617742e3832b00061b6c36c86251842182c48b88e71a6a1aac25c8d3f1039000e468834f065621cc31185e30efa1dec0be85dd0b8e1704001897b0a2e17ec372847f12761284239849907da131a001c57f0bc6177414d860b0df2189400188e30f3a244c3cd86ab1b7a2062001c57f0bc6182c37e86b50d7a158428b84ff1e2217ec63f859d0dca068c241848504c6314400186808efb1dec468887302fa17742e285c3119e253c4aa877d0bc615fc197860b0df218943558905100e23a4462862291d3234446cc62101e91dee2e485c105f20cd464881f91a9e1dec0e9813906b12346468833511a217040fc82f91a9e074c1ad48d191a21b3407a48d181ea1b8c19588730bba17142e188cf12aa253c3be8c890df218943558905100e23166f98cb890e7170446180f490cb02642ba83ca82fb177407a817d10e621942e088c38c3e32f2439c0f510e622e630f833e90e70cec0be884781ea1774423897b035a1b32423c6210d9920ee30f861682fb20ec19d883b01ea211c0be85e10bba318c47088cf19121bec45b86771186115e219848108ad05f66be86f90c4a1aac2ee817d120a3544403417d8df2189435585dd0b92170467a850b0cee12843ad87f102fa126a423c83b01ea17742e38331186a0cdc467483b8bba171c07a88550a12211a3f2c2730b691e1e231848a8ef739d418b474d820a38a222bc5c10d521ab422b8c570bfd1d2e1e58e7f1a32373a371c5c718691b360b68d688d9706b42ee86cb0c422542365c6210bba244c33b850a8ceb1bf437d8cd70d5a1d2a2c7c501081106b62e381ad19aa128c0d6450b82da17242e081f905f239bc3488ea302920af410c83168a13128c69a42b98bc2) (ReplayFast.packedGroup 6 0x3214173894b121a0f8c46e85d509e20d0c4098419189a22647b5885e8687252c48685bb02560b9c1f188dd03460cb41a144f1929612b417343d98006180c2a983d91e510d0e1a1885e890b0a1c2724435812a0fa2189c6270625106617384191d82252a20cc78f0f22065420c83b9086910660018383196e0dac6ec437989ae135429742e785ce15a4409856512ce24342ae841912e21e4413d87fb12950b9e20c897105ce0f8c46e832710260c9444c856f04f6000c3c8878f05f209647a08dc90322243404c8dc706f201c421584359a7e252a173c975086a0b9c4ba441992ea106440983e311ba0c9c0f485790ac210d437a441992ea15841f188dd090a226473583250dd233cc610841910bd12162cb862300061e443c78f4105f209644a58dc91e1606444868d2b1d820ee462d8cc6886b0f8c19888dc885b158430344298bd2182a20cc68512da0cc464443e387c632421f6c1dd03310f8e09a894a87970a4400182f9057d0e5e56a8b9d02a22d121bacb4702a22b62173cd270c1e183465585810bd225b442f8c9312650aee2f68d2309d20dc2157c07b004d0a66301843483e314d41078c310c0d050e001803500660b0a001c143000603d430f81f085170cf473741f18a0e000a0d6cad3168605445cd416982e636646c140fd88220f8c1f240198aea3d0a001c169000600640f88cef028603d414581ad085a242c14c88d7066a03f214cc1ad0f161e3419382e6851706b42e387b90f7a24844af8c3b1a7a23c4193882505f20aea0f8c143051607c400c86ef0d5a1b940b481ad0286171c07a8299186a24aa14cc1ad0cee0e5c4ad428b8006159400c86f119ae050c37786ad0bc63cca0f8c0030aca00643788cd709c20dd476386ef0d5a1ad435e8169035a050c14d8921051624742f18577190234242fd859d0b3606f424280b90d6d05a60a180f50dc605a40d6890a82d310640b4837309e215643ad4169828603d40b484270cee00640d681430006171c2b284e10d46335c37786e119de1b9469e8d3f11960c9c401416989e215642a8856d003206b40a180030f1a15940f884e119ae1b8437280f50c4224ac213829907ce32bc04b8ca1091205a43ae41f189e215642b6814306e603d421383e082fb0f341f040198032000c0a18513035a247414580198006050c28c81ad03e225cc0f8817d0006050c289894702fa000c0a185130a1e06b42e08cdb1e5a00646ba892a83e3143c0f883ed03e206b40a180030a32143c6d9886b003235d44a041f18006050c28981ad0a3207c44c0417d8286000c2898519035a05f44c082af084e34fc1e542af8006050c28981ad12de05f62e0850f1e56050c0018519035a17742e3850102fa0aba211c5e51a350abe2878d3d18763b04478812b104a36cc435832d034505f62ee850107a615b468340198846006400181430bca06b4214878d0f1603d40be880d055e14fc4af4429835a235a211c019028617940d6800316a61d4c3a884230fd60abc47883cb01e90abe2b285190af6097c35740198286179424081ad00060abc3728de30a1e00644af83ed01e900660a182af0dca143c24080030bca378c0d685dd0b8e170461d812b00321bbc37487d5085231043dc87bd06560c44211882480331aac07a83ed00322092157c003035a050c37086db0db2335c31286a10d5603d4157850f0a320fb43de88250f72108c4af42af800615942708ec706e605fc17c82bd0066113c0d681430b92171c2e08ea305ca011c0da82af05cf1b2c40642af806617941e68c3b1a360e1c1b88734851706b40a180030b8e14f448586b1120212042f2828b10960abc49082f90a32378c17386e0855f160c29e81ad0d62240427f88bf0286170469486ef0d561fe4157890e8d6306b429e84ab12150b9e2bd856519ae1ad4763859d02fe097412f82e70ff114f6439814289ff06b42e385c10d62162c29e84ff120514f62e3853c8d6314f448546998b0e101233ac675097e13045e04675982a130c5d945bd81320f8c695453f884e15b42ee85c50b8639fc77883c91b9e07dc77a85011675123e2b285e10a2632ac37e86fb19ae1ab479943ed8b060a663108dec83cb0e4420241ad835a050c2f080030aca0fb407a82990c1a1bf437d8cd70d5a3ccc28981e4853306b40a183ed01ea0cac0f28cab091e1bea0f2c77b053106b60a180f50b8e0a2c61a814301ea14fc3668621035a0fb442b81e511a514fe0a185e107da03d4001832b066a1834459867503e2234a29ec1351ec2355a247c6ad0d76050c00185c90b8214fc7808d0887db0fb40a185e100060cc46af8cee88e7043c0b28c9f05e1115e1e98d0287db0cc40a180f507da0abc1f681430bc2000c306867501ea10b448387830f021b2a216c1430dc603d21f6c1430bc218340018675064e03d42e383ed186a20221f6c6e303e21fba1e5c16d0c4217742e485c70b8215b461d867707961d7409e83ec8853115c0a1431785f221c2157c621055d079619981430bc217242e08e75066a324417c81f91aee068418b81e5091e18421b7ccef0dd20cde6208c21066214f218acc790c1d050e3be847308520cdc2e285c3028610b473f83c90832204c2b685dd0b820dbc18a885e86df161c139833b0b6a07e41b7824b081110b619b81f1911e1884213856d0bba17142e1874a8287)) (q (ReplayFast.packedGroup 6 0xbe413d89650441198e3318cd28cdf15542a18c6e8cc70ca41938878899f135426b81e3077a14ba134c98d13fa081c4fc419b83ae06e20a1c9f914020a8c501409380ce066c04985cd0bae09a41a582e08127066c04989c90b9a15542eb85c502da050c17182bf1aee133c2bb889a899f150c2aa82210b8a175c15f84d50fbe1fac40e8723138a0c942b280d3027e286c51e8a2f1ed631f44c881c700e619ba0a1c19b012615542eb84d50a861714195834f06760cd415f8221028617142eb82bf099e15de4e28329027e286c5178207132109a626b84db04fe09cc0dc419b8126019c2eb85c5057e09a4370827b033615dc3ef419b8bae1734033826904e609fc64382e1069a0cac2aa8d770126066c2e280930bae0afc267c879064e294a134c5551aee171404985d7057e019c26a854304420d8c1ac862106560cec0a1889b0337135434383290dd2286c62081831baa239a0a1c81d0fbe1f343f585651d55024e4e482ab00ce165c2e6854b0bae13542a184db09b200d40a1896b033606741638dff0376080417082e5148216cc51c834f143229445088269021e19c433f82f1054a024c3a589d68287019c26a84db0cc6050c4e4854300ce152c2d98621006a133a134c1cb016a09a213ec4d509b600d40ec827d0331186626b84d908ca0e62155c54b0a86143c03382ab0b66135430c862112d10aae26a861912fa1e94155850f0db6019a30cc2ab0a1e019c26b879b0f2218644c186db8b9a175c13f82730f42321c36d8a428cc7076413d81988c330aac3c8851300ce17342eb84d509ae136c2e2827f04e609ec0cc8c870cc60b8419a88f3057e0c9c67286188f431b8408d89c90b9a152c2eb854304fe09cc6608c87077e0b841a685b08f371ec428987be8f23019c28785430a9616cc3c5c6210c150ab62fc8c6485570aac15685430aaa135426b84db05fe0be40cd86190442198c1948ce48cc7209c2898820899f1b8c4a642ad8556135c26a897912fa178c2a182eb0aaa133c26d82ff05f2066c30c8d770442239c40e8325050e1a1c15686ee85570bac03384d509ae097417c835304f6186433182ab103a0ca452942ab8f16144c18782ab10411e2e41388f305570ca4155477d9cfa0c7a370c5cd0bae135c26d82e3047e3652365ce0313f11b0e51082a314a115de6fd89c4828727242eb81430aaa13542a184db0b8a0afc6e483ed18fa024c112451581a601e463e40678a2a155426a854309ae158403382eb05f2259429486cb0d8635dc528832506520c3c47987eb0aee178c110825d1bbd1b0e36584d709aa14a44b282eb0ac215542a188a3115222bc2bb83771e220d4c3708a5104421f843ef40678a2a136c26c89c900ce1d6c361877d0f1629044eb879114de28840e38dbb019e27d439a88948f23155426a84db12d606745288c95054a221a3c5c6cb0a291df626a84d7006a1d143d28a7d0f611dee1538dba8eb7175c2e282c080cf135426b852900cd1b6e1a682e080cf019c26a8515006627242aa85c50d961d6c520816d0efa28440878d7711ce0c944518dc918fa245c0398095133602bc06c808e886b154c2a1843480cf1e2c28a85cd0aaa175c26a854309ae136c6fd82e31b2a1dec19d823f058e06e4033806b01e2006c06a80a304421e4428886db11523ac4433479193ca27d40ab89ba8f1700cc4e485150aa613542a184d90b8a372463e86cb0eb61b8c48580951de51b8e26d84d90dc51e1605a84728efb135426b852914a11dee2e685d705c6365419d87528eb7188c1bb475383ae321a3a5c0d3004d1b2e26b86ca8dc71cd465446db89aa135c78e46cb8d96146428889828d97135426b8ed112f91ac62e685d7048a090417046af83b2066233cca111c3627f2155c28703d2060c67b867905551a8e2a984d50a861364340c3b90c2b0f9c1c2451589aa25ec26b89810aaa150c26d86af1aee23c436186b10a2a0bfc17c861503361a8a28ac4d512f61edc3dd84d713021a0451e8a03145e29440e7810f016a144c28a8c648d031a0419288ac8d0313544bd84d713021a0428985068d030a6c5088a411472043c0e580b518a21a04339832704d11ac636184d512f6135c4c086db0d960d3435846db8aaa35dc47884d512f6135c4c085d709b61714137826b0332209430a82bf115a0c8c67246cb8aaa35dc47884d512f6135c4c085cd0bae136c36588250c2a1b363d082e08c2b0bac17c8507115a144c19182870c291b2e36185551aee23c426a897b09ae26042e68277190e07e44568507064a144c52846c389aa135c29446b781b63872358c5070a262a22357c50702da03d2351c2211049198e2aa8d768c4f0f041bc4619915e228c28988a88c1f0efc21784928c1703d4173441987a610622f6c5870092010c1e48ca68bd7161c2a383ef0b61177612380828b93012472d45858ab21524331456f895a16442aec33d0a55154608c8d788a0f0b9c283895c87c712a41f1453f883a131a29ec1df050514d62b485ea8a0f128c786812b1b521ed43d98135093623bc28384ab127d141e4c283310bd2183437c8c2f0c4a30ac0ff8325104622ac0c5c0030316096227fc0a31a22354a278c14d15b510662c8840e87c7187c30c434387660e62173c94b0c061e443c782e7121a0d0c2ae85650ad215844b388130b0a25c21a1c94b05ce) (q (ReplayFast.packedGroup 6 0x1adc4f680cf04ca03a2002c2570c8e117c518812314c60a7c0ea8045002228fc085802b054e38cc07489ed000a003435b862b006219744ca82070309117e0088a3f01ce1e9450e8e3313da1ac4744429f817202dc51887b51409095e0918a630cc20a7c05c80ad04ae28c44d88a250753074c1208c86853f00ac0918a6303aa004451f810b0c5e00ec4d8804114c2100453341d587360eac1cf87a714c9048e0ea89ed053e28140a68122853f1ed451881d513da033c0088a3f0216077c07486490d06004451f810b18a1077e0088265147d07560088a3f04ca004407385d709b613642e281d5132a077c50e82c3148e2864105870d0e121cd43e941df83aa0044073855509aa150c26d87a503be08940ce41d583aa04ec50241d583aa02a40914265854a291a0eac011147e042c0ea816483bf0044073875a83ab004451f86570cb219cc0ea8a1d04ca0a6c0ef4265802228fc07387a51462072c085802b09aa136c6ff819d058e29a41008a251b6a0994530822f07ea26c20efc011147e039c0ea8a1d0f4a28c40e586570cfe042c17841d58cae19fc029c10b038e0a9c178401180a600445028a6b0692295c0aa812394ce0fdc4d8401183aa28c409180530022333c2a985d50a8604ec523899507d20824058808d00ea26c41fb84991206131453541d58246004432184d509b607544ca803100f6360450e8a47055204ec502810901d2032c0668c7d008a27820eac011199e077c0ea89b100ea02341008183045228720eac1df03aa004422f8a1d06a228140848da10453082c52341df815e0a7a0eac29b12ca08a20d2c2451a21048e0d28a050022333c4f68123132a07541a88a3083ab02c41d489ca824727b40ea81df1462048c52380cf0022190c074829b0552259450e41238246014c062803100221974086810114ca27841df8c53199228940ed8a1d148e081470b41df80a600c406780110c86077c2d580e9021a040453289e1077e33222d5c4db09aa3604114ca1d0552291a0eaca05034b27b40d2814d1361069602983f714cd014e1148a3103aa2894015803f0022197412b81bf0b5628140848a63034a014c66244158d3e10522d5c2291462004432e81d5144a095c66785530a8616ac4ca813b07c232a422387a3120516ae04883a989aa136c10082071b222872114c0110cba07545128257199e08a44d885ab132a01d4046820103060ea450e45ab89b613546c08a1d03aa2894008865d0c86291c1548e17040216ac03d89ed019e03a4084829e8b57154c2a183e11dd508a6008865d03aa289412b822908bf010c0ef8011199e135426d803512ca06646c0829b040226546d089cb020227b435b89e08453004432e81d5144a287411489950753291c1058e1684531e841148a4684af298c26a84db017202b40598a31136226546c087a1148e2874114c2011c2d06961cd81a483ab0b3c4f082cb14ae054c502835514d50046015854b0aaa193400881d5059e0b2c3dd87b7190e27841148a3104ae040406680f714ce113c1fb840114c6298405c8daf0c5629940e68e5114d10a7e1a88a0484530e6c0d2829f14d20e8c53083f314cd069626a84d71c8e28aa029c4d509ae165c2cc852914d1004651286650f620b34008805314d2070c11481a502e6287417c89648453295c535822d06a628c2029c54b14d6154c26a84d70b56391c1db840480230b3452b866509aa135c0088053021204345028a65045238b4530801b075229a41e18e468753117c27d89b1035202f434e4011859a295c332802b09aa136c2d6801114d20ea43dc87b302e6287401a896503b6066469b8a470c4e26c405580a70f7d189e02284d70d6e27b41848627061d1ece6e081a71362189e27d840114c100463de82cd14ae0464022803f0cca078c3138a1d02e637040d289b1045608b40518a31002201e415b899507361ecc315462783c6135426d803500e2189c1cd8a630c5602cc05c87bf932a360451845ad837e070c51885ad14d11ef608c804509aa135c03487bd037a06fc0e18a1d146229a413e8d0a8f7b0294034803f09aa135c31583a91c8e29a23d8ca25007e00ac2e685d713c20ba40808345146206fc53387b1068e26c40a88a048f630d1c50280b50c560fdc53184010f611eee0ef82cb190e0b3c1208a5713c205744d847b9807e070c31547b7807e00f451282cf13c116b626a84d70b5a29aa3dac35714d51ece05980a714c626c402189ce8017002c04647b1873e29821d4c39b07520e8c3d3c61914c11e962eb85c5058225aa3d1ca65098629aa3d0c5530a860f846c646c38d8629023cdc0a9016a26aa3c8c5130a22141a3a9c753029605344d1477d89aa135c31085288ea7276c0ab89a48e9700cc26d84d90102035401346db938e275a338c671140d1b2e36583af075a29d2365ca6d14fd19c64fd84fb14210ea61d483af14c919be3658a10899f15542eb877c8557152c2a98ccc83c30f0c0f0429f83c6189a0f0c1e106f1060e26a84db0d5d024e4fe82051405019e04982ab03c6019c2cb854b0aaa13542a184d705f214bc31384cf12ca0edc1e18e0f0cde35dc3318a1b1496293c524804103060a7c2db875306a2288c50181bd1b1d060e4b28a1b0cde135431089691136060c40a42ab81260aac2aa867105f229446bb86628ce3024c03385550a86) (ReplayFast.packedGroup 6 0xd3c1df841d136e11e4229892c869f02a44d180050412089c4dd84df014a135426b834f136e380422989370ee213ec4d481d308921b84038811f13410d3e05480050412013c0528343135238fc27d869b0cce365a1a1c04719861b82134c0a9044a0fcc4dc4225844a010c3a083f713aa099e2258004844b01e41fb82248453091405142258412029411289f0844f0f042624225829e028c1228a5c841302d43cd80b714660fdc51b41a5816a0592033c39f0c5d00160028e8100cd067605f81a48307135426b85190a2e1e62033c00509aa13647298066820f0e8431b4067800a14542a580050c2a060c1738107033a058c2e684c70412089403342098412060c002803700861b8c26b89588413041c0c18005033a010c01b86e309aa32ac37e8cd712a6159427086210f21060e0838183000a067402180370dc6058c2e6855309aa13641c28d2b01ea131c104822500ce15f42f186e3091e135440384d50ad232cc19384cf119d08963098efa8413135426b894f05d608943108208844b146415c861f00cd082626b8956833b058c2a58543099a18f20c1c1830339077e0dd8c87142d072605b8e1e833b13542a980050a96163a0c1c183000a0d0c2eb85c509b6135465b806f0aa634ac0cc82c30d463bd44e2819d039229fc22389d6833b152c2a187e48307001465b806f0aa6135426c83851a5609a46fd8d950b9a175c26b84db0372093c171412394fe38845384107800a189c083812303060d541148043017a099c08e813f044a150c2a584d509b609a40ce8357069e08243618cb7077216d40b684d509ae15dc0ef8507103e144440d4225806e154c2aa84d50a861364112822703b21a0403842698bae135426d85c504d20afa104c267027e155426a854309b60d5c112820904d306640378cb684130d5c0b685cd1d021714133813f0a96175c26a84d9057e08241dc83f70702186c7a286228413152c2a186cb0b6a072453f8a4114a229c453c8a391336044c0e580410172082436f4267808600dc2a585530bae13542a184db0b8a0d0c65b806f077234ac415819918fa0b14065835706aa16d44e281c9148228e44eb81cb1b75072626b889f0c9a1e4428c88a48307048c08386270c3200140c189bb03920d0c4d0855509aa136c1ab83550eb626bc4d58c95135a067415289a7040a1f4a0e4c03709ae136c26c8ca90e6a04d44d78047009226a44d984fb06aa1d6c39d41838a2a099a091c44f0009041e3138619000a135426c89a51ca61454508818313f207240168043006e28241d6864b1d02282c08389fd0cf2140405c81230cbe3a444ed80d318fa01e413482cf13f6360c20ac29b1bf5048e05c8414820f192c5048043006e136c26c81070166263403c802701a60d4c3704107830627e41d489fb02e602fc3258e811416048c5088a09075a07240168043006e136c26c8661131a01e401380d313b6041c314466193f600fc4f48a1114120eb44fc81c9005a01dc330862b199e023a330ce811416044c1a98a008c973a044e18447141514065008a110bf219820c1ca110c9628040e7851514120eb426a84db1d02282c08985f90cc236040c1898d040214040598a0700821b7a330c54b0a8619e42da85068c97145426a84db03b606642a98d2b0685189e5098005089e189c0b6864a8c9b135c453889e8c97150c2a5863d8b620abc54446278a2a001230cc0050a2a001404e854b0c2b154c114840884cf04fc133434b82b60d2c4c945af86ae26722d6c54b0aa61022262c4d509ae13122d5c3a11d1514561dc8cb6898b16bc636444f89aa1364729434389aa13641c242678aa613542a184d90c2908a626a850080e7045c6bc40058452099c039822904ce113c002829f8aa6152c2054073896a29aa002c07313c2010c00289cd0e960a7a039c34314c6010c00289cd045200cc0698c7d00e601e44ca80b3011e18f43468e4914c2118e1da8618889f12fc535429f93da0a7c0a58a04845308a41a1c26714ce12e4535422994ca0a7c5028005139a298c1d580b7045227b4091813d1362265472c8e6084530a7c5028343000a27340198228868704ac0a3829f82da099a114c229029a27844d880450a29099e00289cd04ce034c14f844f08be00cc371834288bf17342ea8045009211e2227c29f14ce118c133c9e104ce00144e685530baa04e424f82658aa6150c1324343806631f421a8902855f077c173429f800a273475189e1053e32a409c8266853f00144e685530a860a7c5028265827e099214fc005139a3a8c11489e084cf08a4502426587d2240a12bc0431ab508a600289cd029605444f681231361077e26a84d712c507560698e2c8247010c3a5401189ae13641a14005800a004451f80e70396071c51887a5143900160918a63002228fc085800513c203340ef80e903aa02e43708a3083ab033401e8a63002228fc085802b09ae136432086470c9618bc1cd839f14c20e6422780f6800b048c5318011147e042c015804503aa095c323829f000a26c401d862b0cba099450e82a71c6603a44f680cb001a061413382291329099e26d84d900620aba132c12314c60a7c0ea8011000a26c407385d70b8a0b0400880e70f4a28c401d8a3f021600ac26a84db058e37fc0ce8a2514d20804133400584ae191c0228011147e042c0028a1d006a))))) (q (q (q (ReplayFast.packedGroup 6 0x43c2ff435782aa054c555434f882e338c2038e131b6d0d0e16985da867f100c46642c380060b0a191c1191c46367218fcd6109610afe00182be80e7036c0398df101020c642558136853300c46228d2a847f0b8c11f82e48443007c1e7882b13c60fa2030cab704662e02019cac1045e2e0a018c03100c200cc3c942098ac23daa030c33d0be23bec03041c982aa057459440fd8be20d0466c40f58be2142a030c0f50f1d00de5e38a9704162f7201ac2a3054a2c12018c221006216146bb40318412158414c8061039200c418f8710806308842ba8031006a00dc7a1406180c203f40e4872481fb018410487271cd61bc435a822105321c142ba85610af200c401a80371df2097407e859e853308242b0857900c20a64393832703d20cc437a4299844208242b08579006a00dc353825f03921cdc14c8eb10de21d2435a85711d9213d2110c323066608243b384710df230bc312822086470184394431f999633ca163c5e10bfd099e19386f48413082416382670bc23d443b342c7806200dc37c8c2f0c4a33c4110c1c900c21ca439c82210d0e1d1c73a871484cf18340308d6f06621c9c5a9872c841308243748c2100c21cc46b9850684430cbc61642098ec6088438e82090f0108860308731006a1a9c343874f07961cf2104c0371d81018e2bc859c80c308240308221006200dc163848f0dd2308422a80630a1e36cc3d48cf10ebd018e03082210bc20b1c37786ad0de2335c10480631eb23c22104c061058e1ba46108cab04420b1c3748c2104ce08242b580f504e6188463542098442018416386e918421154104850f0dde1ab43cb86e519261dba163c0630ad20c640e4829884cf018411085e108aa182430682090f5214ec195850f0bea06dc1338c9303f21d3c3b984130e79082601a80371b661ea43cb856b09e9018e0318209193604d438b406380c6082438881c91995018e03082210bc2018c157c5790ac232ca031c031006a0abc0f68ce704d6018c3b142af806200dc38a87170e3a0f342b683e8844308841048720844315a4030833b0442181c37886e919ae308465587ad1b6606dc2fa850f03f21cfc2b3879f1e5e141c2268c930eed088619481c90e7d00ce019803104410a663438607064e1cda134c03d19d1099e64d8291192606dc2fa86d6844f055c597422396ee0aa45c940638aea088a030c319044e1d441338033006205241348061006e018c223844b17fa2fec25b849284d301840198031006e018c5888b15088a1dac58983eb0966124a133c1c904121d141918722844f0cfc113861f0f1d089e30f80f4844b2c7c2258c12844305b40a4420f8bee000c1448298841309ac77c41d786620a1c192820e8393000c1448f4a8287011c02285d90b9e0ba2072c0bf1ee1024e0eb83b70a0614b2026c1cb0f0900460e48005002201344ed813f08962702026c011039200141b985530baa13542a184db01ca04fc09e849f012636041048a0907c202b44d2804d01da284c43e8353028508260e4801101ca04fc049813d13d21d4c26d84d51b0200141b9813f044e19bc2eb813d0aaa0c7c50184d7075201341fa867101da0c3c192889c81270044072813d039204fc2eb85d50aa6127c00285cd09aa27f405580b9134a282402680ed088a282c10485430aaa08844fc8093069e2012104ce05058e0b92072c01103920014072813b0896270a072c011039217542eb80e5009a08242ea85d701ca095c0088031014a154c24f8269015a02ac11284c1077e0abc1138343000a0dcc26b8947120610d463e804904ce1b6a157c15713d509a6002804d0896268212bc00504d2112c4e9422582ae27ba104c75313d1013601884db09b2095a008c209016208940088269146900463708209014e072400883a906a22692008c6e1055e089c1128e01002207240268051009e00141ab8351141627ec3388a0706ca114c1c6840d0d36003471243578dc207241a889da855f082405880b303922824519835714f5089610480b3044a29ec05981c9141202c41ab8a32844b0e1410480b1014e26ac1fa82af024a0efc1128380870b0abc1a886e0870317342ea83f708fa1232157c209014e07244d283f703922832112c2090392089415784c1069f12cc50642af8166072450484c314f508962e685d5044a129c23b4225841202c405381c9000a0894157834f088a135c50589b7146a12ec11383a90f8228a447d434f800a0dcc1a5c5530a860fa2157c209016629d4134c4450009089610480a7016600444da840114ed082610482671311082610489970172263c0e485af131908260e4898d0412261c055898f02720d2c4c541c9839202bc05489871c1608261fb89988393082405b80a5044a072402180790752292c5138269055e27bc114814f14b10abe26d84d51b02287c00283730aa6150c3a089d11c2e08041f0809a84d302dc11284db041213546c08a1f03920ea4513817300f2013c0528db90cb50896054822504d2082426d84d51b02269c018854b0aa6103c1a78e410062089426d820909aa360405489a704d20d3c02289b3000a089c4dd80a5136e0abc1c089a903a601c408a844913410e0600284df1c7e1a5432e8697053611246fd89a0855f107420f80a9044a082411382af13750d3e05489b3000a082411389bb09be17342ea84d51346) (ReplayFast.packedGroup 6 0x88409b43e987720fa2078c2f901e119963f3832910e906de0db82de86431994190474f8006375a339c5c11cd917460898672893f031404d43b387720ecc1b843d7857e17442ec83d7093d1d2e18082ff00e11d261cf8e2888571894355442588561094038474782ee07646ae474583de009a2a7c0c500f9057655f815d165d151e2a3854f0b6d199619886648e830f0c1df85b487d70eec1f547018d161c0239fc0430092101a13ac1b5004d09c6138827500e11996199883c864323c4196886a844f089c19086648dab27dc0a589e68be71cfc50745df9a822f022d6c57705c50c562bc83148443025411040df8bb2037a048c0b30121089e0958226891b158c2ef429f8b5a0a7a21ac5f10da902ae05a80aa83a3074424643d187a210d2285c5730a15162e2f9858a8e7f297c0a789f28e7b2e1459c81511591072656581c9154e054c55b473b83560b9239ccb8702162bda39bca1513ce05444df472d87923b84202451f875a147a36dc6db0e591b2663d86c900c515062a0854904a51cd65df8b8d0b322eca358c6b11729067e0ec81998332067a398cbc116e6052c5ac472d92322452394c13d0d351c9e05680b9159d1c960b6848a87c30f845df424d849a020a058c0b101662f92391c1c703822f1234bcb8d0d2e2cf2390c109021e2c3a1f5c3bf07d51c7618787d91d561f221bac37517411a263448bc28e3702a40578a8a8d2b1a545db46dd8dba353238bc3c91d191c363868bea8e2b040c0878b428e232d6c59f859916a11c365e784fb17c517762ee8b5f166605645d345dd8bba2dbc0a98b268bbb053c68f43fd87fa1772384c14d15b91c16586844b17c11a6e34d8705156205445934705829a052c55646f598962e42371c15302aa2aa2340c02b0c6d0f863408aea813701ec04d42bd8a86154c1f041998582066415e46dd8c3e122a037c06f0db91b86034806509211b760358490891b05d424645ad993a16b2118c22d04622ad236dc5190a2e244215bc55f1b96378a009c013056e04da36bc4ad08111b561a08d7e8d970c943f4422384462bd457c82a315f51b0e00e86c28d8b007c77746c3804204da35dc0b7075a18da35bc14b02a62db2055c0b901551ac65c3859917311a966dc867a8d472acc1518ab8854f011c0e980708447088c15282a716f11a7e2008be282af2b3c5b28157167d1a765c88acf02a22cfa23bc47715ba2e9c0a88b4a8ce7073c3394693816e1a4a31ec0430c791a6e5af8ac302ae2cca34bc15115991a56572815116a11a4e0548ae48d1b2dc45db814b16a102ae0558abc838b071436f468996b60544577468182a22d5a33cc15115e119ce1d78d928aaf180430184b08a9b15342ab8404868737ec00183428567000c15985da8ab70864775449797a206fc5ed40878ab6125c0434671823616aa337c1cf1e4114ee148853a88f317cc23c434388ba0d0a113c665044e052c555466596ba089c55f4207838e072c5e34037806e3404103426783d2099a330c177032d197e2a685570811196e00d80a28c9b00ac704436982ea090c02383bd09da0924444848f06d1089e0a682268c9701ac352463d817e01c2314c4ed1bb5189e022804705bd13f605f835e898301a4037828286432c940a88aae849b09341f8855a851b0cb44174235846a0a3419a87e2851b203c146862102da2494403428d846a0cac40c828d0df61be435683210ffa206c17087d705120be420f84130c1203fc12486e505ca145c2fa88168643201c33b87f0851b08d419584fd0afe207211ac71b046a1f8c1488807026a13041904235900e203c27e881d0fe219dc3fe85e90662183437c82e10fae0a2417c82c1057e3a8c11a4199851a066227ecd4d0c3e203a1ecc1cb0c6d0f5e1eb83d888a3179435d86ad1aca13f422885fa8937128c24d461b9e361eba30cc1ef1ce518562fb85f50dd9184e1de838386d60e0a067c0cf0ef5183e0668e1885c30c9417044af895e03fa304c289057d162619d85888bff17c446145e38756044c714459183a23c5203ec07d013514ae2c8852a8bbf097c76e41298ac604a22e4c0c30505095612a8e8c81af035c76c4129805200b409445c5854a36ea018c0310dc516be018860e87b300c41ec45ab806217222c9c0311b79163e018884c8b1700c436a458580621b122bbc0311e0d155601886888a7700c467f4539806230e2296c0311cad14560188c44893700c424d442f806210ba0cac03103290a3e018828e8a2300c4661450b80621b72280c0311a4913d6018873489c300c44e744df8062379a267c03119f913160188cfa898700c462d44c18062307225dc031198112b60188c8a891f00c464140278062009a038c03100e1081e54d820717950c5618a842c891b164c2c581b888fb00c41df8cb488ef32ec0ae81551665019e0208066889f01042d54169837a05a2074c10101d109060678e18845302fc11440e58482039221cc1bd1cbd0a2e2f8828a886b10dc3494419895a106214ac2950871107e0018f40883b000c69c425980060962209c0031b910b1600182c48583000c160440d8006177a1e7c0031b490f2e2e185c50b8e170472243b78006344a1c2c5e11d6d03a606680e88703000c7174067816e019a186cbc11822055457642e18c4a30bc1438dc30a720c3206fc2e905c2037c76543658222)) (q (ReplayFast.packedGroup 6 0xfcc5f1401f9d46175407f811905922f9c08483ab0bb6007c03582d5159e05545ef82d7092e175a035cbe7075602dc08c8bdb1d462c34015806500d601b40848a3b014610045f18c1b00820214125833f0bae073c1038beb09ce14ba042cbe30082306c1158be7075601ac0368bcf092e18c404286670b2e06a4298870c8bb7175407f8065008a176c5ef814f02aa2d9456780811d2634446c480268bb70b245f383ab0baa03fc08c8ea302120b5c5e78497007e175e05b868116191756164816301b62d940a68acf07ee0b46266860a8593042416482d117d22f7c5ed8e431c5a2d9406982d7029a2c345e78497159e00fc1e583f708022f945f1839f0f0a2f721e5c0b707ee2f92168c2c9059a2f7a164c14f16ca390c5f4410994760444087810302122f9c5ed8b3f161a034c75182d105920f2c22e83768b9b01f42b58e9c8b6f1bdc17345b3864a0c9c3e243fb87f6142a106c5691b0e19ac10645b1800614ec6bb450186ba0d8c1958cea88eb011423a42a19d46099213ac2a1009209d20e8cd7d0faa1bea07ac5b31202140447b861f051617c419e80f503f20a2417c8ea303a114062d888fd0ac21404458887b0b66240447b8f6b1172210a2d9c5b111fa15e42b085b30a0222c4198803119e61fb4421868511f6179c75745b38b66140445845b38b6223f42bc8561066200c419287ed10f60a2475088f911fe0ede2f083b708e116c647a894511ed14063aa850111e90cde19882e1864a0cdc17086e9186516b617c87ac86a30d4c1a8847680ff17d403f42318e4e02cc70a8a9683e707cc3a24061846201822abc5570e6112b625681e5004d11266068c0b08922c622abcd110bbd001600287808aa700142ab454f800a3cea2a5c0051c990fc600283f0856700141594543800a153a294c0050e9d0936002824c87fb00141fe4343800a0d0a043c005010d0da6002836880fb001403e40d7800a035a191c00506450cfe002833e8a170014444420f800a083a278c0051cf5136e0028e7889b300144a444d7800a39fa20ec0050839091e002824689ab001471c4499800a39a2244c0051bdd121e0028dfc88c7001462a445f800a369a1d4c005187d020e002808286f3001462e4377800a176a1a5c5690f1d0c4e1b28636857b001468e8dbe80a7121c02942ab8cf22c0214fcae7177109f66d9830e84e317842fe426784ce13c45ae815b157d099e2788ba484cb0be43b5425786561dba11fc6270b590786192831283bf160438041838bd6101a091c0430ee1037e301850a819f173c06f40318ad2099a008c1c7019d00160188123002200141b987590ef20d2c09d8ca8806300c40088183024a048c48d40318062048c0028373057a240a0c1c2570062048c008800506e60992091c16d0023182c0f080110246152c0248553008612cc20741238246109c0ef412386f2012402380050b9a152c091879d03061114514861a83c30aac00841df80920de422f8755008e135c3b48761090228a2008c1df00221dd40f084bf0a86152c2d9877d077e12ec2e685d709ae136c08d823e83c300141b985431b9e12fc25985530baa12641bb41df8022135c26a85290a861dd425f81e118d500463ba84d709b216dc2d88c9d1b160ed423187b5091200141b982bd053e0044017854b0a862a143d585970b6a09f413883a9017e077c3d785110f4e352c53b45b19c0e16dc2a585430eea12d42d8800506e60af401883778f560dda2dbc77503c216da3bac7750c421dd43d984b9000a0dcc2a18dcf0aa6175424c84d709aa14a43d847b58baa30d23d9c00506e60af426b84d50a5200c43d8c79d0f57135445089048f3b00142228a7e8eeb1ec4002412388be0de4024804509aa135c3ba879d0f561e44091477d81920efc28845b78a9613542a184d70a521df42db47b1888a2a023d7c03f007a277212ac59504a91eb662f860905be17d47ae47a9875e3a421bcc05f00ba0de23d3c7a7140204144ed47a78206043c4ef46eb820a043c59945578aae1baa3d2c56b0d5d1e7e087879e8f03180c62744978f02125a3b7c76f02aa053c55847a395e6054455147a18f36074c16f479f820a044c59646eb8dd612c235bc6b705c51e6e16f8c2703711e662fb82e48b5b17dc2d6477b8e361dec54845039016097c42c42378b0208da0cdc503033513a62748e468f2f2ec42fc8bb48f272e2c2fc8b8e8e030cbc3808b688f1f16040f38c2284eb17d4150807f072609d222cc1f7195908462b1825f03ce084215bc519056d0b0e60d84591af507460e882c288b303cc22c46b79daa0ba22b3c5190acd02b667786070ad208d202bc0ad00ad17ae2f58b3a8ba7174c35b8ba48f0b00ac6a182408f0307040e58bce8ef71c6c0538ac28eef05dc1e741db83b6065a0ccc1dd03311dce1dc8d2e87e30fc42d485a31cf51dc603c8e150366009a2e9c6b70ba510162028e93080d1cee2e785d90e751dae14482c089e31dac0a784f08ed72db40aa8aae8d6f1dac35b8b248edf2d7c561815b174d153e2d1854e8ed7053c0a58b488ecf30440a98b588cf319e4550476395b62d240a88ba4876f14641db42b98a3215e422a82b90dfa0bac35a8dd306b10c4e14383128ebf08640cf475b839e36d2078c0f106b1174e5ae8159165d172e2e585d305c5153e2d4827b0a9d1d4e311835e8ea3) (q (ReplayFast.packedGroup 6 0x107c0fd82bd0b59089e2f08534840f046c0ad40c783d60782009c013018d07fe00985b083e7004c25641bd80261b5a0ddc013084906a6009874a832b004c1eb4177802630920b3c0130935058e009829882b7004c23e4159802616ba0abc0130b25050e009858e827f004c2c2413b802615da09cc0130aa904d6009853a823b004c29c41198026145206fc0131be501c6009842e80d7004c0ca405f80260a3a02ec0130a21016e00980de80b3004c27040498026137a023c013099d011600984c28087004c25d40278026123a00bc013004d00560388013802a0c6402f856100261044024857900ba17a464686fd0d6a167c305801510221cbc12f8e750e310056009860b02da005c00a8043008a011c09b822709721a6a023c60b02da016402d8047008a128c61a85d90b9e050c17283491119017e3058013082e10843b2405d80b2182c009841701e90166022805f0026010c02e816d00b2177a02fc4a700bb12ac3bc4059897e12e423a404980b201740b68049002e0054021804509520f8c20c8339026e089a02ec76d0026105c02cc7950092010c20c87788073041403540138c160114021803902da177c2518043007201140b6847700ba016c02f869b00b20cd400940ab864a02ca01cc60b0e7e046408e8cab0df61ab437e86b50d7a179c27c84bd096a012402380390086011402e805f026a165c2b085310946129c3c486c71e22145c771879f0bf60974055825502720e84395870307b200ca09cc6ad0bce145c2fd8f110afa0abc228829d08a6013459841358e7e128c09a83c70092010c59d8782826b046408e85e709a61d5c02480430bda3ad438b871f06961cca08ec61f0e7e128c3c641198e7e046402480470b1a3a7a08cc4a30efd04362af82b881f7051c430814881a317846f08470818f000c1478376817b160421440b3817a02cc17386e7112502f617388930c0611ec43b80b30a8a22bc19880bd0a0e15e401887dd1d6a221205ec3d308ae161c2788c6a8167224c44280bd05ce16ec0958135193221dc19881ff01661f7205ec4a305cd02ce2a28743079a05b40598ec101323d4c1b5843d09ea3bcc0f9818d0d7102ce1e68f251a6902c65d58adf02a22d32050c2db06863a8a047c10f016a0f62042c1cb039e167203bcba70e122dba039c4ed0c260aca036c4cd09960de4728406b838209a2027c3ab022618c2025c5870861007e00f8b91009e01b40ab8be907ee012c31c864f00d5012e0368b65003e2e44025813f152e01dc08c406b80da2d9400f8b91009604fc54b80770052013c0ab80bd023a2cfc0ac8bdf068e2f6c0828be9008600f41fb840117ca02c45f180851d2a023c5f386390c5a19bc0dd806a8097007c5c8804f00da055c59f8b6502b22f7c1a38bdb01a22c340258a971c2a2f7412782a5092e36ea025cb0d003e2e44027806d167e2d940ac8bdf068e2f6c0688bdd054a059c6dd8b0d003e2e44027806d02ae2cfc5b2815917be0d1c5ed8bdd0c1e191c31d80bd008606ec24b8207039e012c038824f17d608046218525033101b600f8b9102ce08ec0368be702723d54382406d803e2e4409c8447161901ae03883c317d5013e0278be5018e01ac58681170142036c09d8073152e2b3c05380b317ba2a5c02280710e9606ec5ed835b021601b415282d70cf619f46dd8bcf0c6636840068447006e069c5f381dd1b3e1c32050c06b009e2f940508bdb01f602ce1df80b281f7013c5f280c7008a1d2a059c3b91a1d02865b2804f17ca0284324868301660efc1e08be705ea2faa059c117008a013c5f280c700e22d9405086490d0601ac58680b317ce004417a8bc703ba2faa059c1170476124a050c06b161a09045ee404f809e01ac58681630d662f6c5ee80a116ca0904324868300d9013e03580a1022e2c345ee826519220d6c16782ff16ca2f7c0b580b3052a01143a5839b179e00fc208802b14762fa40ad8e2d19c20c8c5678be7021a03ec5e382a9037a3c4c32086470c66013c31740fb81f600740bb80a30a820cfa07dc3cf137a13bc1e240b396ca2f7c184823b01fe033c5f4815b063e2b3c61d865b0a8213640f68661178e0aa443740a182762a5c0358b0d00e62b3c5ee8e610c7219fc0508bdb00db042c03640a180e62b3c09d8a971cc218d431f807501660b3c0508c4680db0bac152835b00da0bc2050cbcf04660282035c1a917b628ec0698117046237a4630813f06860b5c54b8be7179e125c01f806b159e03ec17680b107ee2fa207dc3ab074203ec5f2406b8226029c1648be505da01ac5f442ed822600a420a8e288593029c0148cd11cc108c61ad81a981a6045c16682cf18c207e46fd404f979e28ec02782310e4e08ac2a08401087206a419f8bc70eee1c32125c51d05da377a11dc16d003e2e4208cc0b1011d04260c9860881f70fd45f1401f82c6007c34e8be907ee2f9404283cb0212059411d8658810b0e7c34f401f97d20b245f3801f08d211bc2368be3010a2c3401581190742010408480fb0c6d046605b80a917ca0fdc56740fb803e11a42ea8a3b02322f6c24b81cf040e2fac1c080fb090d04660b182cd06bd021651d85291bf501b616b8496803f007c5f283f705922f9c00f8be500d63a8c2ea80ff02322f6c586802b02120b5456780a902aa2f7c16b84971c520a945ee406b8742) (ReplayFast.packedGroup 6 0x15d404c816307ca06ec311407185f2104c46b8289005e0c9c4068c19121607bc2ba8750808708cc46b82f90c1205fc209804312be242c4a6816d047a203411d825d04be07541ac40438512107c0a2894d02da0c5c0388043077613320a2c6211299047e1ca847880af04840ad403b8076015a078c3c3024e0052069c4a30a7d02ee0a385f304ce174c70a80bb023e36340a280d3022a3a8c07881f504de18f410b838f1c6d047e0f6826b023e0b3c1ac42fb98ce0502166c2cd1d461daa149c2931e2d0bde264815b0995042620f80030ae2040c1c4810885db181c3748c21089a1bc435a83151ada32ac195885108b224f216dc07d02910b1601e874c857b0db400b42b7984235242df42b197e2111c587406f8a1e145c037428d8a1e145c6d987d884fb01fc187406f84fa01ba13fce4f06fe1dcc034840484a309445d4844715f903ee18c8d77192231c414b855903fa04b407d80170722103a06fc603079a037c70883170a160062136c3d1002d077617c81dc84af0be414485f506763c1209cc2190b9103862ec829301c204e20f7c099006e051a0c6c1ef05260632128c44508962bfa112c225088e0942129c767178109462228b1a849f1e5c5ca423d84d2009670885750132046414a817680470094011813f081907d670a823d04da07d2126c1210089091e33e82f6843b08640ec8e350b92150c24485a907ba1d1a10bc3df07b60264123828283eb135c6c641e588ba0932004c0091b35077619d80b483ab0cec42d41cd986a182a038c0710c420ada0e5c2fb05fa005203bc25700ed07160a88ac6837f04ac19581a2834b19dc25183d30c0615c42dd8d351b9e0d3c20b83e7087601ec071837d08c604fc73381f51c29060e149830a823f0944709825281f702047b281e5002d01f608f8efe802706940908043077609fc0ad82810b5609ec01b848b030616842d384071946197c59d83d108c2116c03e83d5002603ea0c1c12104fe056c02183c3050216ac0c141a58242010c1e1827f02b60a042d58621030505f67448146829f188c01740838b0e020a092c0cd0b8901b604c806c80e701cc3b541038ae205f2080c34506a1030620180bf07f902d601b835c811f0a5c18c879a80db15d401383e91a55019e026828d10f1013619883330329006604c821f0b7a00641dc804480830fe4060402f80823014017804c8083019c0818ba1016a01045a3802f162e0404015803d06ea052c0a98b6b17f2067400f808f0c6e040c020806d1806301c1ba839f0589040e0b68066811f06fc0e58bd305962fb2033c08f18060104017810306ea019c05d814880cf01045a38ba102a62fe41ba814b16d6067400f8c07005e2c5c080802b1a2210041278c0117a606fc03386590349040e092802f162e112c7aa8bfe811f0efc249812500db01041768374805f00bc01bc16d0c1500be5d0802f16d601040a58b46805f00bc6028c0700822d1c5d08103007a035409e8a9b005202bc0a9837517f20fdc0ce8c03003e0eac0478bed0ca22f2c01b81c4805f2e840208b47029e00bc5ff83bb180e182c090813d087e03ec2488c0701aa010423084a1083a35641ba402f974201045a381d5180e182c2598c03074a00bc5d080b500822d1c081803d14aa2a6c0a380fb01aa000c0a9837517f2067400f808f17da0ac40368651181200dc0e686de83ab04f40a7c14b16d502d605b8c03016a02bc0548bdd15362b6420b82168083301c020814f096e1e1a0a7cc050082045c7118a55009a03761848ea2809b111c58b4041863e2e841918041180210040208c01009a301410e8ba1063e0af416a8ea303b901360208c011c862dac5d0814d08022b62020cba114aa010419c811b1c862dac0ea8b1700560c745f6814d029e38b47118ad917f2008400d80dd05b60ddc114801f011e01341d18ced079e302218ec3391c862dac18e8ba086730c7c7518c0507422e84020831f057a0774191c55116d60c760a7831c83bb2c5c0158ba1180a04447ab863717da071c0ee8bca863f129c305431d859a2fe2184c24d1bf508761d583f31805085e6c68a55042e087426a42ed87ee301a0eecbed14aa07040e581cf17a62f740ee8c08858b100460042bd816e02a460183f715b10ae610d84e707d90ade1818c29057d0ace1e0841b00290abe66786be80970f741dc80c50096173421841dd9b56008c1b4407980f208a2039c3bd0c1201cc0ee84ed1ca90aa65468a8b02a22a4214cc4270c2d06ae0fe81310639065641b806f906201bc41e883f035620cc24084330532179441a82a9055e20e40ca841f02f906560018303032606546fa82bf0266017a0bec11902fa3cd41be809700290abe5e682b708860a140bf8373058a0afc0be80ef06060462154c06f107a20d441f81ab106612042f285711072378c36c8c21089a210430f84a480df20c414c862102da06ac3ae86e100de24c420f801485330a6430f88410c4220f42bc8561105220fc75383290f8e3ad441842998532128c41a4299835620cc41f8835106216ec2408c170dc238ec0b68556835720dc41a8677106106360c68619197e06ac27b429583de3ba2147cef7028d09a617d81910c1109362fb85288183030412641f985f207e416f85f71d450956198803084770c9c0f4820c84670c64118c0030c0a35dc648833503fe)))) (q (q (ReplayFast.packedGroup 6 0x69c11b8c691955029e04581c7069a00bc15184728003197466782a3041600040464093869a029c1a6802f04b200dc049808b05ae1c8c0a38dfb1609044619480b2820b1b2c05940938152024c03c8ac6814f2cdc0a8814b158e06745b0409396fe02bc5494007821e00b415182f10cfa19740c28d83000e38a405480af008b2b2403c8a94806b0804045834d005e00dc01a819d022206b45998b7f020a00b415181c705e219f4321865d0312360c26e8b85008a183c0ea4045833a0d3401b8ac305aa0114053813d1521011613d808b069a0d1401b8e29073601140908bbd03460e840498bae835b00d40ce820101160d34017810f035a04f438d81650caa195c667867f038a0a8c0e382f0838b2b1c71e8a92835b044401a819d0402022c1a6802f006e043c0d682a3038e0bc433e865d030a00346dd81d4835b071459b4111869a00d40ce8201011600bc1a2803704b20b5c6fd872300a6043c0888ac7160a02a40a3c2a508e5044615182f10cfa190c32e811080a72dfc5c28b030446014c6c1403584b209ac100808b069a00bc01b80350d3638540a340359bf60b5c008810f006a1c8c178867d0c8619740888b0504822d82088c1851b06003470c8b0680232c0c5af801116fd022e1a2834d01162a6401b8b9b02222fcc03c8ad3029a2d9c721834d068a022c54c813d0561022e1a2834d006e022c088cb43173606b40a5819d16cd022e1a68345006e2e6c057811102ca1954667808b0292182c1a2834d005e00dc5cd80af03c2082c5e481d91d46291408a82f708d20372088ca4502221c8438a80a117e107864e5808d16ce01d40ce8ad28273076409c41d58f462c0a0dcc5970c45050e05d8e8906b20be470a8142836f020406d829703e635e403283191a2101de23b8e4300ed068e5cd8bbd0ba22f0a063c23f036e0e6202dc0c7104e0c9c02d802e818f3544491405b9246031c31085070ac207544798d51104e07a402d80b303c204ac786896080b7075447980c71aa2209c1938d870de219a40f486210a0e15840b681a30256051c045805b0425068e19381e903460cac0dc40c78c42141c2b0816d03aa23cc4368023104e248c7738099028e04ac06a80c7047a02ca0eacb5312c1074633a84b5096612dc5db406b80d615d404c8221051d06061b286ba82ff0704239417d84b20be4209823d00e2092414484ab05420b942e785088213145c238838501a21bec220829d1ac900962818597004615843e58b530fd20cb410480b3041e0be41448259004a0a840bf828b104e02f437e82e719ae1fdc08482350492138c17287910bea207a0b1ce1502f9056e0e082c4829f2dec59a81511589045e744830c8047058c0a781e70af6097c2b1811702b602cc1948eb1085a3dac106897d0de223cc0bf86b51aee3244246859f0a9207f40fd812d0a1e104427980170046248a0adc23304b223cc0bf823a822f079c12f8333022e00942f4861103421a9c75980b305f20a2411982e705420b942e78c3511a9045e19986a702b602cc194811682b7083c0ff88d4822f079c2bd825f0ac61a1c75886f11d5e0834334866d0d6a179c0c08211046e123408b859e829f058c2b1859710da15e40ad8195066a08c40598329029e0bb40dfc4a701f5056e0b1815b10d906e617c8c3d04b1045e73082af0a3d016e0bf8258804b045c46481b91286009402d850702b715e412a405b8372250c08b88c902b6016c1b7893880b700940dc8943022e232435388511e5e24f42be8254804b20040dc894302b6045c46480250166016c28385611cd633cc374885118421a14655893c80b7045c46481b9128602cc0ad805b12721594679858910a1016e07a81b91286045c464805b065e3544428405b822e23240dc8943050e056c0f885e7127a160c02d892882b7045c4648325064e056a0dcc56f1251058e2ff82e682b7009405941178466045c4a180fd8be2187407e4117816639d418c88011d662142012c80105ce0094494815701e9009608b827705ce0be4209802501e9045e18b82e681fb0c641a082911a7618046398d77192231c42ae82970ab207f4096801702b6045c1a9864b098210d407e84991c4633840e982bb0371056e6bb8c910a9231c411986011c2a153c0a1cd1100ca056a08bc11718e60a446bb8c7106820a5c648812d0be20ba435b843505fe0c040a1835503fa005c2ac82331a7638c4204849f02b73bfc0a4414383fa005c2ac8e3108120acc13a413583fa04d40a1840c822f32440968341022e0c042574117992204b41a08359022e12ba0a2c145117e06fc45d88bd02c603d40ad81ed061e075429188b709a217d42f084330dca0e2c0e886d9050a0cac19986a1058606520f6c145117e32ac7a386fa83ab051445f81bf03aa22ea0adc145117e058c07a81bf117622f4287815b061e07562fa8db3032a0ccc0e8415b837e22ec28788bd0a2622dc2b5815b116906fe0a288bf02c603d422686fb0d5a06fc1878f19117906fe0a288bf02c603d445a88b3089a30d42e786fb0b1a34a445e4163895622ca0adc62119b905162ff88b480e315c4132841f04b203b40c781930232010e415813e804f08cc46b82f90c1205fc0388027101a15a4355823b064e07a4378825d0cd2084c045894d02da1a440df8146804f0be4209841f008609a40c5890b004e) (q (ReplayFast.packedGroup 6 0x2c5518ae515c600ac1528748801300dc56189bf001a070408782d503b22ba40a38aa3022a003c5458029002203247418283002a0024577859707362b8c27d803480232ba456182d515ca0eac31b400f806e26fc01682d0801b1dec0168692801711946cf82a100423a6a003c08b069a00dc561810f05aa001400081d9005e080413c82190ef62a2c16b8ac90382001c571867115d2002455182a50c9a36842418246801326fc751846b01b9001e045834d0002001416b8ac90382086454580370ef609ec1008ac3021e00bc0038aa3054a0b5432683a3073a2bbc6d18ae0800f0d340008219151600a401b877b01162b0c08789bf05aa001405082d715d22b241d081c10c6d001600081d901160d3401780370dd60014100826b04f2086410d8215000e00f42ab800d02a2003c06080090ef61a6c15486890052073c00581750b2204940ea80d500222b8c1d18c651c5217e414d8ed915d1004628280890579002e0e78029007a1bac39e812503aa002c571801115d20ebc1564011824216aa005c0290eb6389c31c800a801f26fc0ce86d48013001c0068151069a00dc002827904d6155c000821504360864100808b0dd600bc060877b0d360aa4007873d038204940ea8011003a2ba457181c1005200f41d08453007218b4004400f82ea0b641c08243066a021a006c34d006e001413c826b0aae001c000821b0432080404586eb03b200bc50a8a91018200a43bd8ac300ea023431c868f0c8a193c3078b03001a2f0c0088bbd007e03dc007801d175e0e84227838d038213e42c88b84807f285468b801d87fe0fea008c3c30499003601e81cf0cde1ea45db80571779001e1a68037166600040028219151a02bc4f3821b04f209ac100808b0dd6155c0608aad00ea03640464005800207641a6833b000a279c00e808b069a00140038b39038200fc01b8b33001a2a3405780290dd6004431b40358bf21482008c005067600041a68345006e00d45a88e8316b600441d78b54802300d45a881d900ae00443b58660806b279c1d683a516b62d3c0398628802303242ef89e703b20a0c0088b5107de122200ec0bf0506028c041801d0f49001e000834d067616446fc829b066a00dc16c80051666003454680af0116001c0e78472800f09245ad804f0a460392002c33b0002022c1a68037000e00140e780350b22092416c83350296013c0ce80e50a462dd2027cdf9000605d434485df0d361cdc15c824302f6021a01ac08b000a07041a680370e7a0d34045800503820cec0e78bd90002076401b80bf0506169401a4005806e0d3404586eb0002014463a829b05e21a0c357801d068a067c003803d067600340ec815100a60a0c0518013000a1dec1548ae90b5200a4027869480a702942394051800e00f419d800d006e0d3404586eb00020764028864b09820a0c31e80a50192054415486950052059437586570cb219bc72e868909da2b82028c56b000900d651680830e790016003833b001a00dc1a6808b005e049401a877b08e60a0419d800103b20d3419e8345006e0a6c74d86611bf205e419a87990aae1a6c0ea85530d86004c26685a3000900d6140834d033a052c4fb8082800f0cec0068037069a022c375800103b2285401a80bf0506001c028856b0105014605f803718ea0924357829b170a00740b886a505e1001e0e0800704922e1201ac037069a2a440148a150002022c1a2877b006a01440e781c117862e140ba8df905b2066c121876b08be06f2028c037069a2a44014877b006a2edc5618075007a00040288bc300a60e7c1d28baf175a0d9c6d54053805218ac66785ee80a300dc1a68bb715222b0c3bd8029011619bc31c8e60806b00f400081d901160d340178345006e032474182831786073c0928b0300262ef468283af18c900461cd83ab075a0e9400a8b550d122d3c09084ed0331003619d8079000204e4006808b069a00bc008803500f604f40288e83005a398c2e1831a80a300dc3498ddd0b22075439e82a502fd00d601b869a805b3a0c10e4011869a0d1401b819f0d5e004c00e855b0eba182a006c037069a2ccc19d80790e52000409c808b069a00bc1a2803716061d7c06685c5000f073c0e08bc3170a148c2c8400181160d340178037000e2dfc1518053160600d4016805100aa000454880c30736071c19a82f1002236ec33e809b01960034066865d11b6061c5998447089613745de8bad1c5a0e0c69a4053806e001c1a6808b005a014402a80011522014c09e80791bf61a6a029c3450c1100065bf81c7005e0a8c0008e0c805b0d14304802c808b165c2e4402d811600dc1a6800716fe071c01782a3005a00d419e834506760cd4331804504162a4403c82d51586014c714809f0b660652029c10b0dd637ec5814045866a00bc19d8b7f038e0a8c19587c50f9e07ac0298b85008a360c0b4850f0cba179c644867d0df60bc417986ad022617ea029c5810342140433686fd1ad901165e18b7f038e00bc1518b8500a6360c0b4865d09f619f45d782f105e61bac68284651d45001e0458093038e0d3401782a3021e00d419e803706760cd412c82f10cc619f432180a7014a014405b80af0152001c2ab80450d360aa4556813d01d20752022c19d07ee1a32003c10f038e0a8c178867b0c660cac12e82d7000e080c02281730872) (ReplayFast.packedGroup 6 0xd62fb80350d6d009619582970356324409680171aee1564638802500ae08cc73a84b902da0c6401c8043007a0e4c204804f9c2a0b6a01ec16d06560c6401280571cea0a44648803900860bfc1a980fd16a635dc2a482970466353c35b85c100f201f419581491c2a072401e804e80870cac14b83190f420d6201cc5511af2020c1ac40258656004473a816d06320cac64888c11d12007401280c90145009603b84cc8017128c1e98f0d1022059c61a8c49025e173c461802502da00e475185511c7603fc0c18265098e01940208d110ee6002c128844902aa02a4033403982da009461a84a308763c3409783d3189202bc2e785d9019e0b8c737812305b5009661a85cf0bb2171c251843b1e1a04cc09783d31892059c021816d000202f41a4833b008209fc05f80251d4638ec07f8149098e127c01c809304ea1b6c112402589460f4c61a843b1e1a3124020827f0b9e17640b3873b05ca0a4c0da802502923854058844b0555009661a85cf0b8e010c78684a30c0604f406b821f098e034c7b280610d2e0a7c5a083e10bf2009205fc2cd05260afa05ec16d07a6312425188df0039014e0038052816f08bc561409b823635e47b28df11d121174232852b016e359c1e98c350112026a05bc11b01f635e2057c76306ae0572056ced90291029e1cb86e3014d02a656882a51541029e6f58b2a814b03bc08c404380ae0292008c0430021003e2cb800e814b24d40084007800e0042051c5970a7900ae01580108073165c01c409b8d320042049c5970a6502362a38010811706ec00840898b2e1d4a043c7410021020e2cb864a80f7165c26040798b2e225a03ac159002101ce3ae801080d7165c61b40618b2e14c202ec56d00210166213801080af188400840558b6a0042029c5b90021014603e84c5001a1b82021c0070085013e42d8859021a2152021c621118101061e48417069e0ec470a840b0b1a1bb4770403f80461f2a01ec06102a605541168aa4807315cc0c64035886e047a015c007053100a60f180f080270be400940218ae2063c0214011804200b40158011112200a419b88d2805339d46bb880903ee3acc42b4021805a00ac008860b0466234c0148809120e05b4035401196a600b401580210072231c2f48433006a0654305833b00221bbc37486a9184200f2008c8bb1aa205f43f380111b0d00f615b8cab050a0b0c1874039805a00ac01e85e90c1605b4016802b066200d4170860d0df210ac01f8f0d025e00e411e882c8073220c01c8848807f1f6c0be87f4807b008407a860b004200d4427802d00560cc46a8817d0ffe1214445403986760be47254035807a00b40158035060e00e419980bd0df21894305817d1d6a069400880ac807b182c016802b006a00e419980bd0df230bc61684a302ce127409583110fea062c4414039806a0084016802b00721a9c3ff4039806a00b401583330042182c170888b01ea055c06f4035804200d45a988c6806b00b401583330c1602f437d86a90d5a141c79b84231db603cc1c382eb0946127461a834f01c2173c66f88ba805b17fc305402b92be2d4c305802b02fa2482015c8f10042250421988ad064a0a1c016803510d630b4345802b0de614dc303403591e222b40168921050e35442728824805b0734010860b06560c8406781b302cd00ae2f2850680433db4305802105f212ac1198413004e234c0148809047a241a014c6a704aa215c2be825712ad00867b680210956257a010c60b001a00a40158331004100ae25588d2805312ac44840218956182c48384851d6a202200ec363000202d2009c413047900463328325064e1f6a007c62300ee0c32006c335037d002e5cf8ad702aa2fda004c0db01c6172c16f86731ba1001e3c580070502000401b80b50c16109c266893100b9001e30584210c4209ec13980370a5a13340b18012800b04440824001800e00140ce82d701160d340178001145a27dc54381c10022276418f8ea2800300dc1a6800103b20014003819d00f208a41228009017e0b4402083f11d1d002600d80bf040e046c3388e2d1da615340f282fa800f000400282d703b2022c1a6802f068a00dc16a80070012003410382d301420b0400580db1c86367c203400b800a00040ec8207001e3a6c00580211c5a101a007c001006e08640a0400d811600dc1a6800f000a0b5c01782d5000e00240068bc080230a9412d400d800a00dc1a68bbd088e0034581400f806e0d34017808b000a000416b82d5000e00241a280a9001e00ac07382a50022051c2e881c116c62f5c5ec80db066a236c24a81490a9613ac3af40118152022c00282d7069a2f540e08147005d003e003808b006e0d34017800505ae0b540048011001e2c840068c16802300dc1a6802f0116001416b82d5000e00240e08b07001a2f5a007c00701520d3416a800f0116043c000834d068a1dac0b286570cb219fc1d382f5163a2c8c314827b1b45003e003814d0116043c01b834d005e001400082d705aa00240ec8345022a003c5b9813d153e0bdc16485b700b23052007c005001b045471180dc801318143018a15145a043c054814d038227dc54380db026e390c03d8a83133e051c01489d91d4611b40838a72800f0cec01b834d00022b0c4df8007001a022c00282d71592070408782d503b200bc00480a1040e))) (q (ReplayFast.packedGroup 6 0x7c13080210a1e149c52d838501a20bbc1d585f51cca009c01d82eb0536058435180f30071009e04e8e15149a057a010c333003e0984131829b0bc205b40108a5b070a034417782a3075639943168b7d0c7237e404880331c2a2a3a010c26104c6146c2cc831303a2008401380431181009e0b683490596312c2648b8507ee02da010c16d003a093c25c8d450bf22e5a00fc5e10af205b4364801f0b3e092c287841103022e2435980528007003400a833300321be4312842d00461bf435a860b0006009a00dc7cf0e3a31dc0d0807e8007146411a850f0006182c00587d28007005419980190dfa1ad42b0860b02da000c0088021005a345418283030036072c0818097051d009e199856100c6296c1c280d104c6098408983ab004e0a241db803580aa08d2013c70b0e0e38a2011c023001a00d4009c80b11aa004c05540198afe00563058015002205f40134015801a005c025842d0dd23084305800b002a00342b0804500323dac0234017802e182a00ac015004b354400840158022182c0068025002a0cec02d804b085a1bc466b800b009e01142b3803c804b014402440158c1615c4006833b00b6012c21686ef0d5205b400583c9082e328c6d6882b06f60df404b813b03520174012805f1d1a005416f80f31e6e010200ac1af0246005407c80ea80bf185478286ec80bb129c5fa823f08ca0d3a02dc26504b201c412481f880ab01c400840538e6a1ac425a8792809b068413e40438a3a05b4131859906262e8c25c8ba48043104c001816d0ae200b42878a5b0822008441582bf1bea017a016c5710006047427980951056064c052814880332164021804d08e1004e00c80130021006601a8903013215d414a805301de03b400c806d02ee0ad40c88015011605ac016801c80a7026401b8148805b00b40dc4051805a016a013c02d004d013e016880c809700b43314049805a23ca023c02d11ad01160168894808700b442d4041805a24aa01ec02d12a900e61498196804b009424584b5007201040084039867600e2012c725004a007201cc48b0dc200943928039007a02bc25a8476807b002c006803d0d8a0204688801d00860ed406340438b2a12d46718010807b174c25a85dc8073122c39280251c76007425a80ba806b002c3054025804a00d402b848a806b00940938e511d2e014a012c2f9004900be00588d4804b049c248800d00220fac04c83bb05ba3a5c24582eb08fe009439684b5005e00141638d8508a9009609382dd1d2e004424883bb001a0fac04c848b0dba198c01784b50e59005e75a80118c1617fc008800b1215004600681450c1605b400882f9003a015c2bc8255002e3a8400587ee802f182c00581450662182c0b6801105f2007402b8561051224241db89048023182c0088145002e0c9414381df0016211200bc0170c1500460a283310c160cdc00885790afe095437e86fb0d6a1ab42b0833b0c1605b4012825705f21a4412e826b00c61fdc28b87f2804b158419d87d101661a1436788808023002c008887c802f002c43e401180ae0772007c05d07cd00366488605001e35dc63885490ab200342788101002100360078335004a0a5c1198e7502da003409681ab002e35dc2a48c71052233e45a9800906be0d6401e84b9096a00d402780a70392053c0de820507261b4c3f74025806e03f400780250372001c096833503560a5c00b8d770a9231c41488cf916a60d6401c803d828602ba01cc4b1006a021c68640259aee152400783350c0a00dc129835f018211da008c33505be074c047400f806e036c19a82911cea0c6400782971aee00e42ac81fd0bee011c00b83b30022127c0628135035200f2008c335052e35dc0fe8e75063200e40238044801f0c6419a8e750c0a06ac6bb829718e200e42ac8047001e11b420480dd1c2a0522007c33501f500266bb81fd0ab231c4648832b052e0a4401b8009063203f40128011015e010c18082ff16a604b42588017072200d4204800f00e90046024832b052e35dc0fe8c9101b6005c1b3801080930cac18c80371cea324401c829701b635dc0fe826c807300e42a88048802335dc01280111d0d01260038358808b1814022401186560a5c6bb81fd1922036c00b80250ab231c473a8037001203f4302801116a612c41c8840907a2012c022c0dd029100966bb81fd0ab215246388c9106560a5c148803700120c6407e860509b634447b28359011201a40328055004a036c0db82cf002e12647118ce11d3e13a41b840259aee0c6401b8009065603f46488d11052e07f4148806716a604b42588017181e00d2008c04908d212c2006c1db1d360d62004c16d0022009418c832b017600242638f65015e39d4006803880130cac01280bb0022002418c805100c201ac022405180a20cac01280af0632050a028ce75097e0cac01280bb00120c6406d8e3b0522119c119845d0752103414b8131007a04fc028406186560c341958f6501363a2437a81530e210046195801080130cac14b8009004a0c640308355017604c403380af0aa2036c1678c710b15019e195814280c3009418c832b00c213fc0b784fc80c305b41864045822e0d82004c16d065600241488f3080130cac05a80571cea0c641ac807b010600940d882a71922011400480c9046602b4263403d8d9a0d62012c00d0049) (q (ReplayFast.packedGroup 4 0x164039808d000a00a2003c001000d00160008097001d000e00080570c150006000802500060004305833b0035000e00a80030bc200042bc856108aa1bf437d86b50d5a001412a833103ae007c383870b051a166c03182710bf602e42f140058c160054000800308aa1bec35686fd0d6a1584006822b02da01bc19d8063191e09c2001c0150af2000c12a800d005e182a001c00d002a182c3f4833100321be4312842d0016004a000c0170012000c3058001000a006e02d8010800b1584004800304ba005419980190dfa1ad437c8625085a182c000800d000a3b8c00f80630a1e15e42cf866d04721bfc32986fb0d5a05b4010801b0062013436040218bc20eb41998f6b044e1c3c0c0802715761b4401d4009802a002400c86f90c4a10b40068015001215840ca80170b6600fc0108289076d002600483310329008600a85790c16065412a8325002e00d43e2401f8af2021428e83848007007c00b8002803f005419980190df2189421680230bc21bec35686fd0d6a19b433485790ac2182c0b686870252097c360850d091a08e42cf81c3013e143c28d8181171227fc3598b871c521e4c0ad873901422ca2001c0150666006437c8625085a008c37f86530df61ab437e86b50ac2182c0b6800d00060a6c7b58ead0e261c3c11a81090e3a) (ReplayFast.packedGroup 0 0x370006007400880370c16001c00180010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21475 : (runProg 6 (evenMask 217) (s21475,get4 s21475 0) p21475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h62 h64 h78 h91 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s21475 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5162 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z6306,Z1076,Z1076⟩,⟨(R u103 Z2021 103),(R (R Z7753 u64 64) u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z212 65),(R Z5358 u38 38),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),(R Z6686 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u42 Z2245 42),Z3585⟩,⟨⟨(R u4 Z548 4),(R Z5679 u38 38),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z7079 u47 47),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2646,Z3886⟩,⟨⟨Z875,Z5865,Z875,Z875⟩,⟨Z1761,Z7411,Z1761,Z1761⟩,(R u53 Z2821 53),(R Z4634 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),Z6394,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u103 Z2064 103),(R u96 Z3310 96)⟩,⟨⟨(R Z304 u39 39),(R Z5405 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1291,(R Z6898 u47 47),Z1291,Z1291⟩,Z2428,Z3692⟩,⟨⟨(R u68 Z587 68),(R Z5704 u38 38),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z7166 u64 64),Z1499,Z1499⟩,Z2691,(R Z4178 u124 124)⟩,⟨⟨Z917,Z6030,Z917,Z917⟩,⟨(R u4 Z1827 4),(R (R Z7452 u64 64) u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2894,(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5234,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z6526,Z1161,Z1161⟩,(R u46 (R u42 Z2137 42) 46),Z3412⟩,⟨⟨(R u68 Z367 68),(R Z5552 u48 48),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1337 u94 94),Z6944,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2498,Z3799⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5813,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1592 91),(R Z7245 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2737 117),(R Z4303 u124 124)⟩,⟨⟨(R u4 Z978 4),Z6102,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R (R Z7487 u47 47) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2930 121),(R Z4727 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5297 u48 48),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1189,Z6602,Z1189,Z1189⟩,Z2221,Z3493⟩,⟨⟨(R u65 Z430 65),Z5572,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1389 91),(R Z7015 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2581 u58 58),Z3862⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5836 u45 45) u124 124),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1657 96),(R Z7319 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u62 (R u53 Z2755 53) 62),(R Z4496 u38 38)⟩,⟨⟨(R u68 Z1015 68),Z6202,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u110 110),(R Z7666 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3000 57),(R Z5108 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5168 u45 45),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1090,Z6326,Z1090,Z1090⟩,⟨(R u103 Z2026 103),(R (R Z7768 u64 64) u94 94),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5383 u48 48),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6710 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2275,Z3593⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5684 u38 38) u45 45) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z7113,Z1450,Z1450⟩,Z2661,Z4126⟩,⟨⟨Z890,Z5958,Z890,Z890⟩,⟨(R Z1787 u39 39),Z7425,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2836 117),(R (R Z4640 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5194,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1128 u94 94),Z6430,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2071,Z3351⟩,⟨⟨(R u4 Z339 4),Z5411,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z6907 u94 94),Z1305,Z1305⟩,(R u103 Z2435 103),Z3719⟩,⟨⟨Z595,(R (R Z5793 u45 45) u124 124),Z595,Z595⟩,⟨(R u62 Z1518 62),Z7190,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2713 u124 124),(R Z4206 u38 38)⟩,⟨⟨(R Z942 u27 27),Z6050,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),Z7463,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2901,Z4694⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5254 u38 38),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1166,(R Z6542 u94 94),Z1166,Z1166⟩,(R u42 Z2151 42),Z3418⟩,⟨⟨(R u68 Z379 68),(R Z5556 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R Z6970 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2503 u110 110),Z3826⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z5819 u45 45) u48 48),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 Z1639 96),(R Z7262 u47 47),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u117 Z2741 117),Z4398⟩,⟨⟨(R u4 Z986 4),Z6126,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7521 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2934 121),Z5068⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5307 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z6622,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2228,Z3531⟩,⟨⟨(R Z461 u14 14),Z5577,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1393 91),(R Z7030 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2600,Z3873⟩,⟨⟨(R u78 Z797 78),(R Z5842 u48 48),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R Z7357 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u53 Z2762 53) 62),(R (R Z4504 u38 38) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z6234,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u110 110),(R (R Z7686 u47 47) u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3011 57),(R Z5112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5174 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,Z6342,Z1100,Z1100⟩,⟨Z2030,(R (R Z7795 u47 47) u64 64),Z2030,Z2030⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5393 u45 45),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6792 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2292 u106 106) u124 124),Z3633⟩,⟨⟨(R u4 Z564 4),(R Z5693 u38 38),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u61 61),(R Z7129 u94 94),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2667,Z4134⟩,⟨⟨Z901,(R Z5990 u94 94),Z901,Z901⟩,⟨(R u103 Z1802 103),(R Z7433 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 (R u103 Z2846 103) 117),(R (R Z4664 u48 48) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5223 u38 38),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z6462,Z1137,Z1137⟩,Z2082,Z3357⟩,⟨⟨(R u4 Z346 4),(R Z5523 u38 38),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R Z6931 u64 64),Z1317,Z1317⟩,(R Z2450 u79 79),Z3775⟩,⟨⟨(R u78 Z633 78),(R Z5798 u48 48),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1569 15),Z7200,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2717 u124 124),Z4238⟩,⟨⟨(R u91 Z952 91),Z6070,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z7474,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2906,Z4706⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5282 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,(R Z6562 u94 94),Z1176,Z1176⟩,Z2191,Z3430⟩,⟨⟨(R u1 Z398 1),(R Z5561 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1377 91),(R Z6989 u47 47),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3830⟩,⟨⟨(R u15 Z710 15),(R Z5824 u45 45),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1649 96),(R Z7282 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2745 117),Z4418⟩,⟨⟨(R u68 Z999 68),Z6146,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7587 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2938 121),(R Z5076 u38 38)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5333 u48 48),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1215,Z6646,Z1215,Z1215⟩,Z2235,Z3547⟩,⟨⟨(R Z490 u106 106),Z5583,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7050 u47 47),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2607,Z3877⟩,⟨⟨Z811,(R (R Z5847 u48 48) u124 124),Z811,Z811⟩,⟨Z1706,(R Z7387 u64 64),Z1706,Z1706⟩,(R u117 Z2785 117),Z4600⟩,⟨⟨(R u117 Z1058 117),(R Z6282 u47 47),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2007 103),(R Z7726 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5132 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5179,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6358,Z1114,Z1114⟩,⟨(R u103 Z2059 103),(R (R Z7852 u47 47) u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3261⟩,⟨⟨(R u78 Z274 78),(R (R Z5400 u48 48) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1280 121),(R Z6838 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2342 u110 110),Z3647⟩,⟨⟨(R u68 Z580 68),(R Z5698 u38 38),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u94 94),(R Z7142 u47 47),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2677,(R Z4160 u45 45)⟩,⟨⟨Z913,(R Z6018 u47 47),Z913,Z913⟩,⟨Z1815,Z7442,Z1815,Z1815⟩,Z2878,Z4676⟩⟩,⟨⟨⟨Z88,Z5229,Z88,Z88⟩,⟨Z1154,Z6486,Z1154,Z1154⟩,(R u121 Z2125 121),Z3375⟩,⟨⟨(R u4 Z353 4),(R Z5527 u38 38),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z6936 u94 94),Z1330,Z1330⟩,Z2488,Z3784⟩,⟨⟨(R u78 Z679 78),(R Z5804 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1583 96),(R Z7226 u64 64),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2725 53),(R Z4266 u38 38)⟩,⟨⟨Z966,(R Z6090 u47 47),Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z7480 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2910,Z4718⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5289 u45 45) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1180,Z6578,Z1180,Z1180⟩,(R Z2215 u47 47),Z3472⟩,⟨⟨(R u65 Z422 65),(R Z5567 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1385 91),(R (R Z7000 u64 64) u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3858⟩,⟨⟨(R u15 Z717 15),(R (R Z5829 u45 45) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z7291 u47 47) u64 64),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u117 Z2751 117),(R (R Z4488 u38 38) u48 48)⟩,⟨⟨(R u68 Z1008 68),(R Z6168 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R Z7632 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2944 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5339,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),Z6666,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2239,Z3568⟩,⟨⟨(R u91 Z522 91),(R Z5674 u38 38),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z7071,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2613,Z3882⟩,⟨⟨(R u65 Z845 65),Z5856,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,(R Z7401 u94 94),Z1739,Z1739⟩,(R u53 Z2808 53),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u117 Z1065 117),Z6294,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2013 103),(R (R Z7740 u64 64) u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3072,(R Z5137 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5164,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,(R Z6310 u94 94),Z1081,Z1081⟩,⟨(R u103 Z2023 103),(R (R Z7758 u64 64) u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z213 65),(R Z5359 u38 38),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1231,(R Z6688 u64 64),Z1231,Z1231⟩,(R u42 Z2256 42),Z3586⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5680 u38 38) u45 45) u48 48),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R Z7081 u64 64),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2649,Z3938⟩,⟨⟨Z882,(R Z5867 u124 124),Z882,Z882⟩,⟨(R Z1762 u106 106),Z7421,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2833 117),(R Z4636 u45 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5187 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z6410 u94 94),Z1125,Z1125⟩,Z2067,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z328 u79 79),Z5407,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,(R Z6900 u64 64),Z1299,Z1299⟩,(R u103 Z2429 103),Z3696⟩,⟨⟨(R u68 Z589 68),(R (R Z5706 u38 38) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,(R Z7172 u64 64),Z1505,Z1505⟩,Z2693,Z4186⟩,⟨⟨Z924,Z6034,Z924,Z924⟩,⟨(R u4 Z1828 4),Z7455,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2895,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5249 u38 38),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R Z6530 u64 64),Z1162,Z1162⟩,(R u42 Z2140 42),Z3413⟩,⟨⟨(R u68 Z372 68),Z5553,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R Z6945 u64 64),Z1338,Z1338⟩,Z2499,Z3803⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5815 u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1597 91),(R Z7247 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 Z2738 117),(R Z4304 u124 124)⟩,⟨⟨(R u4 Z980 4),Z6110,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z7488 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2931 121),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5300 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1192,Z6606,Z1192,Z1192⟩,Z2222,Z3498⟩,⟨⟨(R u65 Z431 65),Z5573,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1390 91),(R Z7021 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2582 u58 58),Z3863⟩,⟨⟨Z758,(R Z5838 u48 48),Z758,Z758⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z7331 u64 64),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u53 Z2757 53),(R Z4498 u38 38)⟩,⟨⟨(R u68 Z1016 68),(R Z6222 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u110 110),(R Z7672 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3001 57),Z5109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5169 u45 45) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1093,Z6330,Z1093,Z1093⟩,⟨(R u103 Z2027 103),(R Z7773 u47 47),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z228,Z5386,Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z6730 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2289 u106 106) u124 124),Z3596⟩,⟨⟨(R u4 Z560 4),(R (R Z5686 u38 38) u45 45),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1459,Z7116,Z1459,Z1459⟩,Z2663,Z4127⟩,⟨⟨Z895,Z5966,Z895,Z895⟩,⟨(R Z1788 u39 39),Z7429,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2843 117),(R Z4646 u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5201 u48 48),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z6442,Z1129,Z1129⟩,Z2072,Z3352⟩,⟨⟨(R u4 Z340 4),(R Z5412 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u58 58),(R Z6914 u47 47),(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u103 Z2438 103),Z3722⟩,⟨⟨Z599,(R Z5795 u45 45),Z599,Z599⟩,⟨Z1553,(R Z7192 u94 94),Z1553,Z1553⟩,(R Z2714 u124 124),Z4220⟩,⟨⟨(R u91 Z945 91),Z6054,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1836 4),(R Z7465 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2902,Z4696⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5257 u38 38),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1167,(R Z6546 u94 94),Z1167,Z1167⟩,(R u46 (R u42 Z2154 42) 46),Z3422⟩,⟨⟨Z387,Z5558,Z387,Z387⟩,⟨(R u91 Z1372 91),Z6973,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2504 u110 110),Z3827⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5820 u45 45) u48 48) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1640 96),(R Z7264 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2742 117),Z4402⟩,⟨⟨(R u4 Z987 4),(R Z6130 u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R (R Z7530 u64 64) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2935 121),(R Z5070 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5309,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1210 96),(R Z6626 u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2230,Z3534⟩,⟨⟨(R u78 Z467 78),(R Z5578 u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1394,(R Z7034 u47 47),Z1394,Z1394⟩,Z2601,Z3874⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5843 u48 48),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1694 65),(R (R Z7361 u64 64) u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2780 117),(R Z4510 u38 38)⟩,⟨⟨(R u53 Z1038 53),Z6246,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u110 110),(R Z7687 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3013 57),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5175 u48 48) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R Z6346 u64 64),Z1101,Z1101⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),Z7810,(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,Z3247⟩,⟨⟨(R u78 Z262 78),(R (R Z5394 u45 45) u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6805 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2294 u106 106) u124 124),Z3642⟩,⟨⟨(R u4 Z566 4),(R Z5694 u38 38),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u61 61),(R Z7132 u94 94),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2668,Z4135⟩,⟨⟨Z905,Z5994,Z905,Z905⟩,⟨(R u103 Z1803 103),(R Z7434 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2847 117),(R Z4670 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5226,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,Z6470,Z1146,Z1146⟩,(R u57 (R u42 Z2086 42) 57),Z3359⟩,⟨⟨(R u4 Z347 4),(R (R Z5524 u38 38) u45 45),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z6932,Z1322,Z1322⟩,Z2485,Z3776⟩,⟨⟨(R u78 Z634 78),(R (R Z5799 u48 48) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1573 15),(R Z7201 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2718 u124 124),Z4240⟩,⟨⟨(R u91 Z954 91),Z6074,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),(R Z7476 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2907,(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5285 u45 45) u48 48),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,(R (R Z6566 u64 64) u94 94),Z1177,Z1177⟩,Z2198,Z3465⟩,⟨⟨(R u65 Z415 65),(R Z5562 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R Z6991 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3833⟩,⟨⟨(R u15 Z711 15),(R (R Z5825 u45 45) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1650 96),(R Z7284 u47 47),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u117 Z2747 117),Z4420⟩,⟨⟨(R u68 Z1002 68),Z6150,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z7596 u64 64) u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z2941 121),(R Z5080 u45 45)⟩⟩,⟨⟨⟨Z175,Z5335,Z175,Z175⟩,⟨(R u96 Z1217 96),(R Z6652 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2236,Z3548⟩,⟨⟨Z493,(R Z5585 u124 124),Z493,Z493⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z7052 u64 64),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,Z2608,Z3879⟩,⟨⟨(R u1 Z814 1),(R Z5849 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z7396 u47 47) u64 64),Z1712,Z1712⟩,(R u117 Z2786 117),Z4606⟩,⟨⟨(R u117 Z1059 117),(R Z6284 u47 47),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2008 103),(R (R Z7731 u47 47) u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u121 Z3039 121),(R Z5133 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5180 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R Z6362 u94 94),Z1115,Z1115⟩,(R u103 Z2060 103),Z3263⟩,⟨⟨Z277,(R Z5402 u48 48),Z277,Z277⟩,⟨Z1288,(R (R Z6847 u64 64) u94 94),Z1288,Z1288⟩,(R Z2344 u110 110),Z3649⟩,⟨⟨(R u68 Z581 68),(R (R Z5699 u38 38) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u94 94),Z7150,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2683,Z4168⟩,⟨⟨Z914,Z6022,Z914,Z914⟩,⟨Z1818,(R Z7443 u64 64),Z1818,Z1818⟩,(R Z2880 u64 64),Z4678⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5230,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,(R Z6492 u64 64),Z1155,Z1155⟩,(R u121 Z2126 121),Z3376⟩,⟨⟨(R u68 Z361 68),(R Z5528 u38 38),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,Z6937,Z1334,Z1334⟩,Z2489,Z3787⟩,⟨⟨(R u78 Z680 78),Z5806,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7229,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u53 Z2726 53),Z4296⟩,⟨⟨Z970,Z6094,Z970,Z970⟩,⟨(R u68 Z1859 68),Z7481,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2911,Z4719⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5291 u45 45),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,Z6581,Z1181,Z1181⟩,Z2216,Z3488⟩,⟨⟨(R u65 Z424 65),(R Z5568 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1386 91),(R Z7006 u47 47),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3859⟩,⟨⟨(R u15 Z719 15),(R Z5831 u45 45),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z7292 u64 64),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R u117 Z2752 117),(R Z4490 u38 38)⟩,⟨⟨(R u68 Z1010 68),Z6174,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,(R Z7642 u64 64),Z1954,Z1954⟩,(R u121 Z2945 121),Z5084⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5354 u38 38),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),(R Z6670 u64 64),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2240,Z3581⟩,⟨⟨(R u91 Z529 91),(R Z5675 u38 38),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1422 91),(R Z7072 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2623,Z3883⟩,⟨⟨(R u65 Z849 65),Z5859,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z7402,Z1744,Z1744⟩,(R u53 Z2810 53),(R Z4626 u45 45)⟩,⟨⟨(R u117 Z1067 117),Z6298,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),(R Z7743 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R (R Z3073 u58 58) u64 64),(R Z5158 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5165 u45 45) u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,Z6318,Z1087,Z1087⟩,⟨(R u103 Z2024 103),(R (R Z7762 u64 64) u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z5360 u38 38) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z6702 u47 47),Z1235,Z1235⟩,(R u42 Z2258 42),Z3589⟩,⟨⟨(R u4 Z554 4),(R (R Z5681 u38 38) u45 45),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z7094 u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2658,Z4122⟩,⟨⟨Z885,(R Z5870 u124 124),Z885,Z885⟩,⟨(R Z1763 u106 106),(R Z7422 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2834 117),(R (R Z4638 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5189,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),Z6418,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2068,Z3331⟩,⟨⟨Z334,Z5408,Z334,Z334⟩,⟨Z1300,Z6904,Z1300,Z1300⟩,Z2430,Z3710⟩,⟨⟨(R u68 Z590 68),(R (R Z5789 u45 45) u48 48),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u62 Z1507 62),(R Z7185 u47 47),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2695,Z4190⟩,⟨⟨(R Z938 u27 27),Z6042,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R Z7458 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2898,Z4690⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5250 u38 38) u45 45),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R Z6532 u64 64),Z1163,Z1163⟩,(R u46 (R u42 Z2147 42) 46),Z3415⟩,⟨⟨(R u68 Z373 68),Z5554,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u94 94),Z6950,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2500,Z3806⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z5817 u45 45) u48 48),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1637 96),(R Z7248 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u117 Z2739 117),Z4310⟩,⟨⟨(R u4 Z982 4),Z6114,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,(R Z7500 u64 64),Z1865,Z1865⟩,(R u121 Z2932 121),Z5057⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5302,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z6610,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2224,Z3500⟩,⟨⟨Z436,(R Z5574 u124 124),Z436,Z436⟩,⟨(R u91 Z1391 91),(R Z7026 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2585 u58 58),Z3866⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5839 u48 48),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R Z7342 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u53 Z2758 53) 62),(R Z4500 u38 38)⟩,⟨⟨Z1023,Z6226,Z1023,Z1023⟩,⟨Z1973,(R Z7677 u64 64),Z1973,Z1973⟩,(R u57 Z3002 57),Z5110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5171 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,(R Z6338 u47 47),Z1098,Z1098⟩,⟨(R u103 Z2028 103),(R Z7788 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z249 u14 14),(R Z5387 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),(R Z6763 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2290 u106 106),Z3613⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5690 u38 38) u48 48) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u61 61),(R Z7117 u64 64),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2665,Z4128⟩,⟨⟨Z897,Z5970,Z897,Z897⟩,⟨Z1789,(R Z7431 u47 47),Z1789,Z1789⟩,(R u117 (R u103 Z2844 103) 117),(R Z4648 u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5204,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R Z6448 u64 64),Z1134,Z1134⟩,Z2073,Z3353⟩,⟨⟨(R u4 Z341 4),Z5414,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u58 58),(R Z6916 u64 64),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u103 Z2441 103),Z3756⟩,⟨⟨(R u78 Z631 78),(R Z5796 u48 48),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1567 15),Z7197,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2715,(R Z4222 u45 45)⟩,⟨⟨Z947,Z6058,Z947,Z947⟩,⟨(R u4 Z1837 4),(R Z7467 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2903,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5278 u48 48),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1169,(R Z6549 u94 94),Z1169,Z1169⟩,(R (R u42 Z2160 42) u58 58),Z3424⟩,⟨⟨(R u1 Z389 1),(R (R Z5559 u45 45) u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R Z6979 u47 47),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2506 u110 110),Z3828⟩,⟨⟨(R u15 Z707 15),(R (R Z5822 u45 45) u48 48),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1641 96),(R Z7269 u47 47),(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u117 Z2743 117),Z4404⟩,⟨⟨(R u4 Z989 4),Z6138,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z7534,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2936 121),Z5072⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5311 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,Z6634,Z1212,Z1212⟩,Z2233,Z3540⟩,⟨⟨(R u78 Z472 78),Z5580,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1409,(R (R Z7035 u47 47) u64 64),Z1409,Z1409⟩,Z2602,Z3875⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5844 u48 48) u124 124),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1698 65),(R Z7367 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2782 117),(R Z4512 u38 38)⟩,⟨⟨(R u117 Z1053 117),Z6262,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2004 103),(R (R Z7696 u64 64) u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z3036 121),(R Z5129 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5177 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z6348 u64 64),Z1103,Z1103⟩,⟨(R (R Z2055 u39 39) u48 48),(R (R Z7841 u47 47) u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,Z3258⟩,⟨⟨(R u78 Z263 78),(R Z5396 u45 45),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6817 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2334,Z3644⟩,⟨⟨(R u68 Z574 68),(R (R Z5695 u38 38) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1473 u61 61),(R (R Z7134 u47 47) u94 94),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2669,(R Z4142 u38 38)⟩,⟨⟨Z908,Z5998,Z908,Z908⟩,⟨Z1805,Z7438,Z1805,Z1805⟩,(R u117 (R u103 Z2848 103) 117),(R Z4672 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5227 u45 45),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,Z6474,Z1151,Z1151⟩,(R u121 Z2121 121),Z3372⟩,⟨⟨(R u4 Z351 4),(R (R Z5525 u38 38) u48 48),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z6933,Z1328,Z1328⟩,Z2486,Z3778⟩,⟨⟨(R u78 Z635 78),(R Z5801 u48 48),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7206,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u53 Z2721 53),(R Z4243 u124 124)⟩,⟨⟨(R u91 Z958 91),Z6078,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),Z7477,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2908,(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5286 u45 45),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1178,(R (R Z6568 u64 64) u94 94),Z1178,Z1178⟩,(R Z2210 u47 47),Z3470⟩,⟨⟨(R u65 Z418 65),(R (R Z5563 u45 45) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1381 91),(R Z6992 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3837⟩,⟨⟨(R u15 Z713 15),(R Z5827 u45 45),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1651 96),(R Z7286 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u117 Z2748 117),(R Z4480 u38 38)⟩,⟨⟨(R u68 Z1004 68),(R Z6158 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7626 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2942 121),(R Z5081 u48 48)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5336,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1218,Z6654,Z1218,Z1218⟩,Z2237,Z3550⟩,⟨⟨(R u15 Z506 15),(R (R Z5672 u38 38) u45 45),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7068,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2609,Z3880⟩,⟨⟨(R u65 Z840 65),(R (R Z5851 u48 48) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1726 42),(R Z7397 u64 64),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2789 117),Z4608⟩,⟨⟨(R u117 Z1062 117),Z6286,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2010 103),(R Z7736 u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 (R u91 Z3040 91) 121),(R Z5134 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5182,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,Z6370,Z1118,Z1118⟩,(R u103 Z2061 103),(R u96 Z3299 96)⟩,⟨⟨Z281,Z5403,Z281,Z281⟩,⟨Z1289,Z6876,Z1289,Z1289⟩,(R Z2345 u110 110),Z3651⟩,⟨⟨(R u68 Z583 68),(R Z5701 u38 38),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u94 94),(R Z7151 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2684,Z4174⟩,⟨⟨Z915,(R Z6026 u64 64),Z915,Z915⟩,⟨(R u4 Z1822 4),(R Z7444 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2881 u64 64),Z4680⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5231,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z6494 u94 94),Z1158,Z1158⟩,(R u121 Z2128 121),Z3380⟩,⟨⟨(R u68 Z365 68),(R (R Z5529 u38 38) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1335 u94 94),Z6940,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2490,Z3789⟩,⟨⟨(R u78 Z683 78),(R Z5808 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z7235 u47 47),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u53 Z2729 53),Z4298⟩,⟨⟨(R u4 Z973 4),(R Z6098 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z7482 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2922 57),Z4720⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5294 u48 48),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z6590 u47 47),Z1182,Z1182⟩,Z2219,Z3489⟩,⟨⟨(R u65 Z427 65),(R (R Z5569 u48 48) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1387 91),(R Z7008 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2560,Z3860⟩,⟨⟨(R u15 Z722 15),(R (R Z5832 u45 45) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z7304 u47 47),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,Z2753,(R Z4492 u38 38)⟩,⟨⟨(R u68 Z1012 68),Z6182,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R (R Z7651 u64 64) u94 94),Z1963,Z1963⟩,(R u121 Z2981 121),(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5355 u38 38) u45 45),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,(R Z6678 u47 47),Z1224,Z1224⟩,Z2241,Z3582⟩,⟨⟨(R u91 Z535 91),(R Z5676 u38 38),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1423 91),Z7074,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2634,Z3884⟩,⟨⟨Z859,(R Z5861 u124 124),Z859,Z859⟩,⟨Z1750,Z7409,Z1750,Z1750⟩,(R u53 Z2817 53),(R Z4628 u45 45)⟩,⟨⟨(R u117 Z1069 117),Z6302,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R (R Z7745 u47 47) u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R (R Z3074 u58 58) u64 64),Z5159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5166 u45 45),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,Z6322,Z1088,Z1088⟩,⟨(R u103 Z2025 103),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z5362 u38 38),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R (R Z6708 u47 47) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2273,Z3591⟩,⟨⟨(R u4 Z555 4),(R (R Z5683 u38 38) u45 45),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z7106 u64 64),Z1447,Z1447⟩,Z2660,Z4125⟩,⟨⟨Z888,Z5954,Z888,Z888⟩,⟨Z1765,Z7423,Z1765,Z1765⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4639 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5191 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u94 94),Z6426,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2070,Z3341⟩,⟨⟨(R u4 Z335 4),(R Z5409 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z6905,Z1302,Z1302⟩,(R u103 Z2432 103),Z3716⟩,⟨⟨(R u68 Z592 68),(R Z5790 u45 45),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 Z1509 62),(R Z7187 u64 64),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2696,Z4198⟩,⟨⟨(R Z941 u27 27),Z6046,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),(R Z7460 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2900,Z4692⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5252 u38 38),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R Z6538 u94 94),Z1165,Z1165⟩,(R u46 (R u42 Z2149 42) 46),Z3417⟩,⟨⟨(R u68 Z378 68),Z5555,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u94 94),(R Z6958 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2502 u110 110),Z3823⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z5818 u45 45) u48 48),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1638 96),(R (R Z7256 u64 64) u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2740 117),(R Z4374 u38 38)⟩,⟨⟨(R u4 Z984 4),Z6118,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z7511 u64 64),Z1871,Z1871⟩,(R u121 Z2933 121),Z5059⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1205,(R Z6618 u47 47),Z1205,Z1205⟩,Z2225,Z3505⟩,⟨⟨Z440,Z5576,Z440,Z440⟩,⟨(R u91 Z1392 91),(R Z7028 u47 47),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2599,Z3868⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5840 u48 48) u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1689 65),(R Z7352 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2760 53),(R (R Z4502 u38 38) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z6232 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u110 110),(R Z7681 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3010 57),Z5111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5172 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1099,(R Z6340 u47 47),Z1099,Z1099⟩,⟨(R u103 Z2029 103),(R Z7790 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5390 u45 45) u48 48),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1271 121),Z6791,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2291 u106 106) u124 124),Z3620⟩,⟨⟨(R u4 Z563 4),(R (R Z5692 u38 38) u48 48),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u61 61),(R Z7127 u64 64),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2666,Z4133⟩,⟨⟨Z899,Z5982,Z899,Z899⟩,⟨(R u103 Z1796 103),Z7432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2845 117),(R (R Z4662 u48 48) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5207,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z6454 u94 94),Z1135,Z1135⟩,Z2076,Z3355⟩,⟨⟨(R u4 Z345 4),(R Z5416 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R Z6929 u47 47),Z1316,Z1316⟩,(R u103 Z2444 103),Z3763⟩,⟨⟨(R u78 Z632 78),(R Z5797 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,(R Z7199 u47 47),Z1568,Z1568⟩,(R Z2716 u124 124),(R Z4224 u45 45)⟩,⟨⟨(R u91 Z948 91),(R Z6062 u94 94),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),(R Z7473 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2904,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5281,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z6550 u94 94),Z1172,Z1172⟩,Z2189,Z3425⟩,⟨⟨(R u1 Z392 1),(R Z5560 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R Z6981 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2507,Z3829⟩,⟨⟨(R u15 Z708 15),(R Z5823 u45 45),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1642 96),(R Z7271 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u117 Z2744 117),Z4406⟩,⟨⟨(R u4 Z990 4),Z6142,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R Z7577 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2937 121),Z5074⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5328 u38 38),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z6642 u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2234,Z3546⟩,⟨⟨(R u78 Z478 78),(R Z5581 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1410,(R Z7036 u64 64),Z1410,Z1410⟩,Z2606,Z3876⟩,⟨⟨(R u96 Z804 96),(R Z5846 u48 48),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1700 65),(R Z7369 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2783 117),Z4598⟩,⟨⟨(R u117 Z1056 117),Z6270,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2005 103),Z7725,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z3037 121),(R (R Z5130 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z6350,Z1105,Z1105⟩,⟨(R u103 Z2058 103),(R (R Z7847 u47 47) u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3259⟩,⟨⟨(R u78 Z269 78),(R Z5399 u48 48),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),(R Z6828 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2336,Z3645⟩,⟨⟨(R u68 Z577 68),(R Z5697 u38 38),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R (R Z7136 u64 64) u94 94),Z1487,Z1487⟩,Z2671,(R Z4158 u45 45)⟩,⟨⟨Z911,Z6006,Z911,Z911⟩,⟨(R u103 Z1808 103),(R Z7441 u47 47),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2859,Z4674⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5228 u48 48),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,(R Z6482 u47 47),Z1153,Z1153⟩,(R u121 Z2123 121),Z3373⟩,⟨⟨(R u4 Z352 4),(R Z5526 u38 38),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,Z6934,Z1329,Z1329⟩,Z2487,Z3780⟩,⟨⟨(R Z651 u79 79),Z5802,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1581 96),(R Z7214 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2722 53),Z4258⟩,⟨⟨(R u91 Z961 91),Z6082,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R Z7478 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2909,Z4717⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5288 u45 45),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z6570,Z1179,Z1179⟩,(R Z2212 u47 47),Z3471⟩,⟨⟨(R u65 Z421 65),(R Z5565 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R (R Z6998 u47 47) u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R u15 Z716 15),(R Z5828 u45 45),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1652 96),(R Z7290 u47 47),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u117 Z2749 117),(R (R Z4484 u38 38) u45 45)⟩,⟨⟨(R u68 Z1006 68),Z6162,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R (R Z7631 u47 47) u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2943 121),Z5082⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5337 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),(R Z6662 u47 47),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2238,Z3566⟩,⟨⟨(R Z517 u27 27),(R (R Z5673 u38 38) u48 48),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1420 u32 32),Z7070,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2611,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5854 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),Z7400,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2807 53),(R Z4610 u124 124)⟩,⟨⟨(R u117 Z1064 117),(R Z6292 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2012 103),(R (R Z7738 u47 47) u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z5135 u38 38) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5184 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1123 u94 94),Z6378,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u103 Z2062 103),(R u96 Z3300 96)⟩,⟨⟨(R u15 Z289 15),Z5404,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1290,(R (R Z6882 u47 47) u64 64),Z1290,Z1290⟩,(R Z2346 u110 110),Z3691⟩,⟨⟨(R u68 Z586 68),(R (R Z5702 u38 38) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u94 94),Z7165,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2690,Z4176⟩,⟨⟨Z916,(R Z6028 u64 64),Z916,Z916⟩,⟨(R u4 Z1825 4),(R (R Z7450 u47 47) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2883 u64 64),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5232 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,Z6502,Z1160,Z1160⟩,(R Z2131 u106 106),Z3382⟩,⟨⟨(R u68 Z366 68),(R Z5531 u38 38),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1336 u94 94),(R Z6943 u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2497,Z3794⟩,⟨⟨(R u78 Z689 78),(R Z5811 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1588 96),(R Z7237 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R u53 Z2736 53) u61 61),(R Z4302 u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z6100 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z7486 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5295 u48 48) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,(R Z6592 u47 47),Z1186,Z1186⟩,Z2220,Z3491⟩,⟨⟨(R u65 Z428 65),(R Z5571 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1388 91),(R Z7013 u47 47),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2576,Z3861⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5834 u45 45),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z7306 u64 64),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u53 Z2754 53),(R Z4494 u38 38)⟩,⟨⟨(R u68 Z1013 68),Z6190,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,(R Z7659 u64 64),Z1966,Z1966⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),Z5087⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5356 u38 38) u48 48),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),Z6682,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2242,Z3583⟩,⟨⟨(R Z541 u79 79),(R (R Z5677 u38 38) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z7077,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2635,Z3885⟩,⟨⟨Z864,(R Z5863 u124 124),Z864,Z864⟩,⟨(R Z1760 u106 106),(R Z7410 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2819 53),(R Z4632 u45 45)⟩,⟨⟨Z1070,Z6304,Z1070,Z1070⟩,⟨(R u103 Z2020 103),(R (R Z7747 u64 64) u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R (R Z3075 u58 58) u64 64),Z5161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21475 ok21475)
