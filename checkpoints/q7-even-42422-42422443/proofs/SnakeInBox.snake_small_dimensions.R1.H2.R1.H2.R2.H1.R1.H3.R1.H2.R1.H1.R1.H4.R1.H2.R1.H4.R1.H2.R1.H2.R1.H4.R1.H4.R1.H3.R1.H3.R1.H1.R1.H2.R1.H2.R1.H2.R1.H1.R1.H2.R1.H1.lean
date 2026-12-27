import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s21701 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139653412798566) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 5903651735997144842254) (lf 105015240155279) (lf 105015240155279)) (lf 5973368901) (lf 16577781975)) (node (node (lf 9731956877) (lf 139650460008506) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 114359142055956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510338135) (lf 3293461)) (node (node (lf 2214813711) (lf 1022399588180606988) (lf 2214813711) (lf 2214813711)) (node (lf 6778593349) (lf 10335535130) (lf 6778593349) (lf 6778593349)) (lf 66527500755045) (lf 3490145)) (node (node (lf 3825541157) (lf 1022435876628267088) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 120958090969136) (lf 51132727140365) (lf 51132727140365)) (lf 8523735087) (lf 113261375242286))) (node (node (node (lf 1253521) (lf 9371783753541599313964) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 90169483231246) (lf 97318524526761) (lf 97318524526761)) (lf 119311441649815) (lf 1121531563521802424)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 7010483406417541988374) (lf 68723570860085) (lf 68723570860085)) (lf 53332555800609) (lf 3408175)) (node (node (lf 6375530511) (lf 1044959918052671508) (lf 6375530511) (lf 6375530511)) (node (lf 127007083520195) (lf 104464342564896) (lf 127007083520195) (lf 127007083520195)) (lf 1049465172316979368) (lf 3506539)) (node (node (lf 3959791659) (lf 6493893502061884063756) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 12617236540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958515) (lf 1671244))) (node (node (node (lf 13624270987) (lf 139649654702126) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 8560181040999756775438) (lf 1482805) (lf 1482805)) (lf 123709622509769) (lf 139104597409980)) (node (node (lf 1252047977019793426) (lf 8265060181606887161914) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 8523341871) (lf 101165136543766) (lf 8523341871) (lf 8523341871)) (lf 123709555343520) (lf 3440955)) (node (node (lf 8338730055520019054755) (lf 1022438072430329888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 127554087092256) (lf 7047028807) (lf 7047028807)) (lf 1958091) (lf 3473785)) (node (node (lf 33538124849165) (lf 87970325725196) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 990899676470018116) (lf 131405532684431) (lf 131405532684431)) (lf 1728691) (lf 138550948364346))) (node (node (node (lf 95667176464522) (lf 9371783757939645825076) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857885867424759956) (lf 7674566191972782178324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14765670554) (lf 3514795)) (node (node (lf 5973155865) (lf 8486529206778466173004) (lf 5973155865) (lf 5973155865)) (node (lf 855787295642878112) (lf 7674566195271317061658) (lf 855787295642878112) (lf 855787295642878112)) (lf 9003074085041039229092) (lf 3359055)) (node (node (lf 1324083581899038754) (lf 1022435874480783408) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 15638143177) (lf 7674674288259443916838) (lf 15638143177) (lf 15638143177)) (lf 7315497005) (lf 95669054717996)) (node (node (lf 8707709974640019669132) (lf 5534689832924518449166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 15570108510) (lf 123709085573321) (lf 123709085573321)) (lf 16980549861) (lf 139651802185806)))) (node (node (node (node (lf 1204363) (lf 95669054717996) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 8117261024846317568014) (lf 105015105872015) (lf 105015105872015)) (lf 6241689621) (lf 13872496543863466164312)) (node (node (lf 10805715085) (lf 125358016593996) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559987) (lf 127553281785876) (lf 105016045559987) (lf 105016045559987)) (lf 69825364418639) (lf 3244321)) (node (node (lf 4228128791) (lf 15234859020) (lf 4228128791) (lf 4228128791)) (node (lf 125907840311491) (lf 7231871362397781671968) (lf 125907840311491) (lf 125907840311491)) (lf 66527500738633) (lf 3424613)) (node (node (lf 7046897705) (lf 13959454800) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 103366441533496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911023) (lf 1474612))) (node (node (node (lf 1646745) (lf 9298194935630231552044) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 792711606051405838) (lf 11879686313) (lf 11879686313)) (lf 1108004270019068054) (lf 1024123)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 720658410059857942) (lf 12685107381) (lf 12685107381)) (lf 12986944728738600517664) (lf 3244337)) (node (node (lf 6509830169) (lf 1022431474689376278) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 8560172043696106668064) (lf 127007486173379) (lf 127007486173379)) (lf 909421) (lf 3441009)) (node (node (lf 12550774955) (lf 78074720927756) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 936853182406590526) (lf 1695823) (lf 1695823)) (lf 811059) (lf 1867876))) (node (node (node (lf 1206988890464952330) (lf 9298077843139431333934) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 33538661720085) (lf 120955809267726) (lf 33538661720085) (lf 33538661720085)) (lf 136903762043033) (lf 2089087)) (node (node (lf 117657945956498) (lf 9298086856935755857978) (lf 117657945956498) (lf 117657945956498)) (node (lf 140200551866543) (lf 855766398881218582) (lf 140200551866543) (lf 140200551866543)) (lf 1876195) (lf 3277117)) (node (node (lf 10773348927599370633253) (lf 1022408385884373028) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 5973352521) (lf 7010609514903689986084) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 3391869)) (node (node (lf 97318390292621) (lf 96766418878476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656526) (lf 114362497499206) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8121131109) (lf 123158993305676))) (node (node (node (lf 113261375774858) (lf 8265069185507607035956) (lf 113261375774858) (lf 113261375774858)) (node (lf 1515577) (lf 7010501419716539875348) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 3211529)) (node (node (lf 14563877015) (lf 9298194953222417596492) (lf 14563877015) (lf 14563877015)) (node (lf 104465954111648) (lf 87971265249306) (lf 104465954111648) (lf 104465954111648)) (lf 108203214782563847118798918) (lf 3490127)) (node (node (lf 127005338427555) (lf 15235219512) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679563) (lf 104464745218086) (lf 1679563) (lf 1679563)) (lf 16980484301) (lf 112161729380396)) (node (node (lf 26941189316623) (lf 7231790287708884205582) (lf 26941189316623) (lf 26941189316623)) (lf 1008921229322191048) (lf 2023543) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 9371756731943835041836) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 6789122473134578204686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 52232775721031) (lf 136905775456473)) (node (node (lf 14027071633) (lf 139651667968076) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 7231817313704694988822) (lf 105015911276699) (lf 105015911276699)) (lf 1843297) (lf 3260709)) (node (node (lf 6375858209) (lf 1022435872199081998) (lf 6375858209) (lf 6375858209)) (node (lf 125357748953282) (lf 792721501656055840) (lf 125357748953282) (lf 125357748953282)) (lf 136904835916005) (lf 3359079)) (node (node (lf 15637749927) (lf 1044959922616074328) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 12348801080) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712428351662) (lf 117659824472116))) (node (node (node (lf 1006739467) (lf 112161863598126) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 7674692289463813898254) (lf 3959857203) (lf 3959857203)) (lf 6510288983) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 6936714444521079078934) (lf 12685058221) (lf 12685058221)) (lf 123709890961617) (lf 3473717)) (node (node (lf 15100813457) (lf 15234940950) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177416278210) (lf 108862389141536) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 909355) (lf 3539313)) (node (node (lf 12550758563) (lf 7010438364923710062604) (lf 12550758563) (lf 12550758563)) (node (lf 52232104501263) (lf 1044939574134685758) (lf 52232104501263) (lf 52232104501263)) (lf 2007267) (lf 2080894))) (node (node (node (lf 94567664820362) (lf 9150548926545760272430) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915996995749) (lf 5903633724897170210836) (lf 103915996995749) (lf 103915996995749)) (lf 1008925627905540248) (lf 14093884496544365527102)) (node (node (lf 1677910037) (lf 9372080998813587701818) (lf 1677910037) (lf 1677910037)) (node (lf 12819341473) (lf 114359276273686) (lf 12819341473) (lf 12819341473)) (lf 1876069) (lf 3227973)) (node (node (lf 125906229502117) (lf 15235055652) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 7674728330355460833316) (lf 14027399367) (lf 14027399367)) (lf 1024109) (lf 3506557)) (node (node (lf 103915728511117) (lf 107761535320076) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 120960238452816) (lf 53331750412365) (lf 53331750412365)) (lf 1024117) (lf 138552156323916))) (node (node (node (lf 3288473615) (lf 8486529193584326639668) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 7010591491709087449108) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3326217)) (node (node (lf 12416458905) (lf 8486529212276024311894) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 101165404979226) (lf 13356277955) (lf 13356277955)) (lf 135805324288199) (lf 3490133)) (node (node (lf 126455515512999) (lf 1022431477776384068) (lf 126455515512999) (lf 126455515512999)) (node (lf 13893197963) (lf 127554489745446) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 125355869110316)) (node (node (lf 91277957943850287122169870) (lf 5903633721598635327502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1008921229322158224) (lf 8523800679) (lf 136354475212896)))) (node (node (node (node (lf 598033) (lf 123156845821996) (lf 598033) (lf 598033)) (node (lf 3288719377) (lf 7674566188674247294990) (lf 3288719377) (lf 3288719377)) (lf 103367511432038939215151174) (lf 136905641107641)) (node (node (lf 1543675923) (lf 136353267253326) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 84672461881366) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332690018385) (lf 3391789)) (node (node (lf 4228079631) (lf 1022407285298987028) (lf 4228079631) (lf 4228079631)) (node (lf 56630687948871) (lf 101165807632416) (lf 56630687948871) (lf 56630687948871)) (lf 136904835899593) (lf 3359083)) (node (node (lf 12416589993) (lf 1859678) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 108864268189756) (lf 121509793800333) (lf 121509793800333)) (lf 13577299093589848621104) (lf 136351522422836))) (node (node (node (lf 11476770955) (lf 125356003328046) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 855762000834707470) (lf 12148170899) (lf 12148170899)) (lf 8120967257) (lf 114852565098911132447113276)) (node (node (lf 98966248267922) (lf 139653412798566) (lf 98966248267922) (lf 98966248267922)) (node (lf 1564735) (lf 7010555464011580047382) (lf 1564735) (lf 1564735)) (lf 123709823844560) (lf 3277113)) (node (node (lf 11208532131) (lf 1022413883174158368) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 990879885260718112) (lf 1646665) (lf 1646665)) (lf 1941731) (lf 3375481)) (node (node (lf 33538124898317) (lf 84671790792716) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 936856480941473860) (lf 114912858300559) (lf 114912858300559)) (lf 2023635) (lf 123157785346106))) (node (node (node (lf 5301985295) (lf 123157382692916) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 82473304375316) (lf 134702591025317) (lf 134702591025317)) (lf 1117015867454455960) (lf 17114775742)) (node (node (lf 3825410069) (lf 9150512914241415659596) (lf 3825410069) (lf 3825410069)) (node (lf 12685090993) (lf 10067099670) (lf 12685090993) (lf 12685090993)) (lf 107598678076771388835266596) (lf 3375437)) (node (node (lf 1026919682631049378) (lf 1044959919260631078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270277) (lf 11006623780) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 3408255)) (node (node (lf 6936768500368374268044) (lf 990868890144440332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 14496284760) (lf 5436448785) (lf 5436448785)) (lf 958517) (lf 125358150811726))) (node (node (node (lf 5435957261) (lf 117660227125306) (lf 5435957261) (lf 5435957261)) (node (lf 1116994424494424216) (lf 855765299369590804) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 139103322218701) (lf 3293453)) (node (node (lf 12550627475) (lf 9298194966416557129828) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 107762474844186) (lf 14161600707) (lf 14161600707)) (lf 9076843046387410583718) (lf 3318163)) (node (node (lf 3288670247) (lf 1022435875957178438) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 104465416306736) (lf 44535388921869) (lf 44535388921869)) (lf 909359) (lf 139649520484396)) (node (node (lf 97318524510351) (lf 7674521152677973508110) (lf 97318524510351) (lf 97318524510351)) (lf 14430134467) (lf 16712130791) (lf 138553766936676))))) (node (node (node (node (node (lf 286731) (lf 138555109113976) (lf 286731) (lf 286731)) (node (lf 131404458762415) (lf 7010456380421731205134) (lf 131404458762415) (lf 131404458762415)) (lf 6241853509) (lf 1144050661371723990)) (node (node (lf 10805715087) (lf 113263388508236) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 118757188632596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825498701903) (lf 3326229)) (node (node (lf 4228128795) (lf 1022401787203895308) (lf 4228128795) (lf 4228128795)) (node (lf 6778626117) (lf 127553684439066) (lf 6778626117) (lf 6778626117)) (lf 8121032807) (lf 3514795)) (node (node (lf 7046766629) (lf 990906273875329104) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 11811930160) (lf 51132458639373) (lf 51132458639373)) (lf 7449731119) (lf 117659421818926))) (node (node (node (lf 1384593) (lf 9298077842039919706156) (lf 1384593) (lf 1384593)) (node (lf 11879702701) (lf 747675609777618958) (lf 11879702701) (lf 11879702701)) (lf 135804250415255) (lf 9187586568371679461560)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 7231844335302459260950) (lf 68723570860077) (lf 68723570860077)) (lf 53332555735073) (lf 3457327)) (node (node (lf 6375858199) (lf 15234924564) (lf 6375858199) (lf 6375858199)) (node (lf 118211393167559) (lf 7305793446681575456800) (lf 118211393167559) (lf 118211393167559)) (lf 9150634525732254580904) (lf 3285391)) (node (node (lf 3959808043) (lf 7010402336126691033100) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 127555966140476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974947) (lf 1687630))) (node (node (node (lf 11476885643) (lf 9297996778346138517550) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 108861181181966) (lf 33538930286629) (lf 33538930286629)) (lf 136904298930391) (lf 139104597278908)) (node (node (lf 118207768879251) (lf 8412634134196832010298) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 846759199626461206) (lf 12819325103) (lf 12819325103)) (lf 1013430876934635680) (lf 3473723)) (node (node (lf 1351717) (lf 124805307940896) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 91270471270436) (lf 5436416069) (lf 5436416069)) (lf 1958059) (lf 3187075)) (node (node (lf 90673421238059478307651620) (lf 90169349013516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656582) (lf 120959433146436) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1108019663920054450) (lf 139650460008506))) (node (node (node (lf 113259362508938) (lf 7600977391653600460852) (lf 113259362508938) (lf 113259362508938)) (node (lf 9002839869819446395028) (lf 7969714097152671875092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14765605018) (lf 3547567)) (node (node (lf 10268893333) (lf 9150611993433217990732) (lf 10268893333) (lf 10268893333)) (node (lf 104466222612656) (lf 8117288053041151606810) (lf 104466222612656) (lf 104466222612656)) (lf 9003056068993060733092) (lf 3408207)) (node (node (lf 96218610196643) (lf 1022438073504071728) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302231115) (lf 101166210285606) (lf 5302231115) (lf 5302231115)) (lf 16980484325) (lf 98967589650476)) (node (node (lf 8707709976289488437388) (lf 5682263785514463297550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709085573265) (lf 16980549813) (lf 125358687682646)))) (node (node (node (node (lf 1335435) (lf 8486285994806401679404) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 693632414249074702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308438262711205956) (lf 13872496543863466164280)) (node (node (lf 11879456909) (lf 126457528238156) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 5903651740395191353366) (lf 105016045559963) (lf 105016045559963)) (lf 6376054863) (lf 3277089)) (node (node (lf 6375612439) (lf 1022405085873045518) (lf 6375612439) (lf 6375612439)) (node (lf 125907840344261) (lf 7674593220167616217120) (lf 125907840344261) (lf 125907840344261)) (lf 66527500738601) (lf 3457381)) (node (node (lf 11342766245) (lf 15235416144) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 104465953177656) (lf 114912724082829) (lf 114912724082829)) (lf 17114718415) (lf 102266661453876))) (node (node (node (lf 1646761) (lf 9372080991117006307372) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 96766553096206) (lf 11879686289) (lf 11879686289)) (lf 1108004270018969750) (lf 1040507)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 8560009908611962896406) (lf 12685107373) (lf 12685107373)) (lf 12986944728738600452128) (lf 3260721)) (node (node (lf 6509830161) (lf 1022435872735952918) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 107762877497376) (lf 127008023044291) (lf 127008023044291)) (lf 893003) (lf 3457393)) (node (node (lf 11611234443) (lf 5682272791614206427148) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784583) (lf 114361960628286) (lf 52232238784583) (lf 52232238784583)) (lf 679987) (lf 1884262))) (node (node (node (lf 1207006482650996746) (lf 8265069182209072152622) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 93091568025198314593337380) (lf 9530228750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 136904298930377) (lf 14093884496544902529118)) (node (node (lf 14362542231) (lf 9150548933142830039098) (lf 14362542231) (lf 14362542231)) (node (lf 139650796044462) (lf 8560145016600784257046) (lf 139650796044462) (lf 139650796044462)) (lf 1892579) (lf 3350935)) (node (node (lf 95119098552483) (lf 1022431475628900388) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047094345) (lf 103365099356196) (lf 7047094345) (lf 7047094345)) (lf 1071986468854513834) (lf 3416479)) (node (node (lf 103915460059277) (lf 103363488743436) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416623758) (lf 13288325190) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 991349) (lf 125358016593996))) (node (node (node (lf 1187857) (lf 9150548929844295155764) (lf 1187857) (lf 1187857)) (node (lf 1405154423310975000) (lf 7674584206371291693076) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 6510321741) (lf 3227913)) (node (node (lf 10805780629) (lf 9371981929517390020684) (lf 10805780629) (lf 10805780629)) (node (lf 103366442483872) (lf 90170288537626) (lf 103366442483872) (lf 103366442483872)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 95668787273890) (lf 1022431477239513148) (lf 95668787273890) (lf 95668787273890)) (node (lf 13758980235) (lf 114360350015526) (lf 13758980235) (lf 13758980235)) (lf 16980484269) (lf 113261241024556)) (node (node (lf 34637904994319) (lf 7674512145478718750734) (lf 34637904994319) (lf 34637904994319)) (lf 8265082710607389065360) (lf 8523817079) (lf 139652339056726)))) (node (node (node (node (lf 1597603) (lf 102266124582956) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 6936696425724523053070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232775720983) (lf 136905775456441)) (node (node (lf 14027202705) (lf 117661569302606) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221098) (lf 7674539171474529533974) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690051161) (lf 3309861)) (node (node (lf 1812127759) (lf 1022438071222370318) (lf 1812127759) (lf 1812127759)) (node (lf 125358017388738) (lf 96767761055776) (lf 125358017388738) (lf 125358017388738)) (lf 128108608659657) (lf 3408231)) (node (node (lf 11879653541) (lf 15235481688) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 855787289602146364) (lf 130306960662733) (lf 130306960662733)) (lf 7047094321) (lf 123157382692916))) (node (node (node (lf 1812045835) (lf 113261375242286) (lf 1812045835) (lf 1812045835)) (node (lf 3959840787) (lf 846754801579950094) (lf 3959840787) (lf 3959840787)) (lf 8120901719) (lf 14020088513050675347516)) (node (node (lf 1243022086067363858) (lf 138553766936676) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 16980091061) (lf 90170020102166) (lf 16980091061) (lf 16980091061)) (lf 123709890961569) (lf 3522869)) (node (node (lf 123156108083344) (lf 1022431474957811738) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035945575462789314) (lf 936836689732173856) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 811051) (lf 3359091)) (node (node (lf 12550758539) (lf 7674521151578461880332) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 12751454270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007251) (lf 112162668904506))) (node (node (node (lf 112159850864778) (lf 9298122879135705120814) (lf 112159850864778) (lf 112159850864778)) (node (lf 103916265447589) (lf 6789077440436839301140) (lf 103916265447589) (lf 103916265447589)) (lf 1117015867454570648) (lf 115457101795695841518534718)) (node (node (lf 2214797335) (lf 7896134317226884448332) (lf 2214797335) (lf 2214797335)) (node (lf 12819308721) (lf 118757322850326) (lf 12819308721) (lf 12819308721)) (lf 57731139018789) (lf 3162439)) (node (node (lf 810742502202319010) (lf 1022413883576811558) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 107763145932836) (lf 14564270279) (lf 14564270279)) (lf 893005) (lf 3539325)) (node (node (lf 130304007577741) (lf 108861046964236) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 13959413840) (lf 5436465229) (lf 5436465229)) (lf 8389566517) (lf 139651667968076))) (node (node (node (lf 5435957263) (lf 9372080995515052818484) (lf 5435957263) (lf 5435957263)) (node (lf 16711622837) (lf 101165002326036) (lf 16711622837) (lf 16711622837)) (lf 15101305037) (lf 3195149)) (node (node (lf 14563942553) (lf 9150611998930776129622) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 103364428267546) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 3424599)) (node (node (lf 126455515504802) (lf 1044959921273897028) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663171) (lf 101166881374256) (lf 1663171) (lf 1663171)) (lf 909415) (lf 126455380754476)) (node (node (lf 91277957943849737030778894) (lf 6789077437138304417806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1008921229187940496) (lf 8523800663) (lf 139653010145376)))) (node (node (node (node (lf 598041) (lf 138550008840236) (lf 598041) (lf 598041)) (node (lf 3288703017) (lf 8117288046444081840142) (lf 3288703017) (lf 3288703017)) (lf 119311441748167) (lf 136904835801273)) (node (node (lf 1812111379) (lf 138552290541646) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 6493974572352735019030) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690018337) (lf 3440941)) (node (node (lf 6375563279) (lf 1022413882368851988) (lf 6375563279) (lf 6375563279)) (node (lf 12027664488512367419458) (lf 846764697184600096) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 136904835899561) (lf 3391851)) (node (node (lf 15637815465) (lf 15571116136) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 114361826410556) (lf 130306960629901) (lf 130306960629901)) (lf 1657385143260282928) (lf 138550545711156))) (node (node (node (lf 13624254603) (lf 126455514972206) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 8560145012202737745934) (lf 12550824099) (lf 12550824099)) (lf 8120901705) (lf 139104664395965)) (node (node (lf 12080816274) (lf 138555109113976) (lf 12080816274) (lf 12080816274)) (node (lf 4228341807) (lf 96767089967126) (lf 4228341807) (lf 4228341807)) (lf 1013430876934635680) (lf 3309881)) (node (node (lf 12013838499) (lf 1022420480244023328) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 120957017227296) (lf 4899528773) (lf 4899528773)) (lf 1941707) (lf 3408249)) (node (node (lf 33538393350181) (lf 6493974566855176880140) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 114362363281476) (lf 114912858267791) (lf 114912858267791)) (lf 2023603) (lf 125356808634426))) (node (node (node (lf 9961593105863934074890) (lf 125356405981236) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025301) (lf 5903651739295679725588) (lf 134702591025301) (lf 134702591025301)) (lf 14832787611) (lf 17114710206)) (node (node (lf 5972893717) (lf 9298086866831360507980) (lf 5972893717) (lf 5972893717)) (node (lf 12685090977) (lf 127553416003606) (lf 12685090977) (lf 12685090977)) (lf 134705812644037) (lf 3391821)) (node (node (lf 1026919682631073957) (lf 15235072038) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638012101) (lf 127554355527716) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 3441023)) (node (node (lf 8707709976289488486564) (lf 120955675049996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 127557845188696) (lf 6510223433) (lf 6510223433)) (lf 16980582645) (lf 126457662455886))) (node (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 104463537258516) (lf 1531963) (lf 1531963)) (lf 138553499295948) (lf 3244303)) (node (node (lf 12550627467) (lf 9298276031209849946212) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 936833391197290522) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 3375457)) (node (node (lf 3825541159) (lf 124807858077766) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 107763951239216) (lf 42336231399437) (lf 42336231399437)) (lf 8523735143) (lf 98967723868206)) (node (node (lf 105015240155303) (lf 8117243010447808053262) (lf 105015240155303) (lf 105015240155303)) (lf 14430134419) (lf 16712130775) (lf 139653278580836))))) (node (node (node (node (node (lf 548875) (lf 139654620758136) (lf 548875) (lf 548875)) (node (lf 131403519221903) (lf 7231817309306648477710) (lf 131403519221903) (lf 131403519221903)) (lf 6241853461) (lf 2039929)) (node (node (lf 11879456911) (lf 117661435084876) (lf 11879456911) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 120956211920916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510338127) (lf 3227927)) (node (node (lf 6375612443) (lf 1022405085738827788) (lf 6375612443) (lf 6375612443)) (node (lf 11953940561512800755778) (lf 90170691190816) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7047274569) (lf 3375461)) (node (node (lf 3825606697) (lf 124808529166416) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947140) (lf 127555160834096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718439) (lf 125356003328046))) (node (node (node (lf 1646737) (lf 9298167914032467279916) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 91268994875406) (lf 11879702697) (lf 11879702697)) (lf 1108004270019068102) (lf 1121531562716496056)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 7674566193072293806102) (lf 68723570810925) (lf 68723570810925)) (lf 53332287299617) (lf 3506479)) (node (node (lf 6375858191) (lf 1022405086409916438) (lf 6375858191) (lf 6375858191)) (node (lf 127007486189767) (lf 7674728328156437577760) (lf 127007486189767) (lf 127007486189767)) (lf 1117020816129196200) (lf 3375473)) (node (node (lf 11745468587) (lf 7674485122781442850828) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 107764890763326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974931) (lf 1753174))) (node (node (node (lf 13624369291) (lf 7600977388355065577518) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 114358739402766) (lf 33538930286613) (lf 33538930286613)) (lf 123709622509721) (lf 139104060407996)) (node (node (lf 10201784466) (lf 9298077849736501100602) (lf 10201784466) (lf 10201784466)) (node (lf 17114325179) (lf 103364159832086) (lf 17114325179) (lf 17114325179)) (lf 827491) (lf 3522875)) (node (node (lf 55528894341157) (lf 1044959918857977888) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 96768029491236) (lf 5973286981) (lf 5973286981)) (lf 1859787) (lf 3219847)) (node (node (lf 90673421184014633310388236) (lf 91268860657676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936862535504150670) (lf 13154107460) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157) (lf 113263388508236))) (node (node (node (lf 927837190414786698) (lf 8265060178308352278580) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9002857884217955877012) (lf 720657310548230164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 120960373571738) (lf 3383707)) (node (node (lf 10805780631) (lf 9298185946023162839116) (lf 10805780631) (lf 10805780631)) (node (lf 104466222612640) (lf 720660609083113498) (lf 104466222612640) (lf 104466222612640)) (lf 9003074083391570215076) (lf 3440975)) (node (node (lf 127004935774371) (lf 1044959919931719728) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893214411) (lf 103365233573926) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 1409068)) (node (node (lf 1433647) (lf 5903624714399380570126) (lf 1433647) (lf 1433647)) (lf 123709085556937) (lf 16443547829) (lf 126458199326806)))) (node (node (node (node (lf 1597579) (lf 8264952087519248678956) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 84671925010446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12544308438262711205908) (lf 13872496543863466033208)) (node (node (lf 14026940557) (lf 136353133035596) (lf 14026940557) (lf 14026940557)) (node (lf 103916399648923) (lf 6936669408524805292054) (lf 103916399648923) (lf 103916399648923)) (lf 8523604055) (lf 3178789)) (node (node (lf 4228128783) (lf 1022413881966198798) (lf 4228128783) (lf 4228128783)) (node (lf 112163609419970) (lf 91270202834976) (lf 112163609419970) (lf 112163609419970)) (lf 8121032777) (lf 3506533)) (node (node (lf 11879653543) (lf 1022438076188426328) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 118759604551736) (lf 121509793849485) (lf 121509793849485)) (lf 17114718383) (lf 112162266251316))) (node (node (node (lf 109962438312080) (lf 98967723868206) (lf 109962438312080) (lf 109962438312080)) (node (lf 797232803100295312) (lf 828740403070435342) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108003719927611542) (lf 1007675)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 87970996813846) (lf 16980091067) (lf 16980091067)) (lf 12986944728738332016672) (lf 3309873)) (node (node (lf 1297089471455625232) (lf 1022438071759241238) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 7674737335355692335136) (lf 127008023109831) (lf 127008023109831)) (lf 892971) (lf 3482023)) (node (node (lf 11745452195) (lf 5903633720499123699724) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 118760007204926) (lf 44535523106831) (lf 44535523106831)) (lf 111830139851395718072385586) (lf 2031736))) (node (node (node (lf 1207006484530069517) (lf 8486430111093989425198) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 93091568025196665124454420) (lf 127552879132686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136904298930329) (lf 14093884496544902529086)) (node (node (lf 14362534034) (lf 9298122885732774887482) (lf 14362534034) (lf 14362534034)) (node (lf 12819341497) (lf 104463671476246) (lf 12819341497) (lf 12819341497)) (lf 1859779) (lf 3547567)) (node (node (lf 125905692565667) (lf 1022435873675477028) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 855774095462613028) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 3441021)) (node (node (lf 97318390243469) (lf 855760901323079692) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 127556637229126) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131061) (lf 126457528238156))) (node (node (node (lf 1140973581) (lf 8412724202890844700724) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262794264) (lf 90169885884436) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 8389402717) (lf 3260681)) (node (node (lf 12416393365) (lf 9298122896727891165262) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 91269800181786) (lf 1597507) (lf 1597507)) (lf 131407277777095) (lf 3342673)) (node (node (lf 1035923583082487970) (lf 15235252284) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13893198019) (lf 118758396592166) (lf 13893198019) (lf 13893198019)) (lf 15906480301) (lf 117659287601196)) (node (node (lf 34637770711055) (lf 666610816484802574) (lf 34637770711055) (lf 34637770711055)) (lf 941365585509941392) (lf 8121147495) (lf 125359358771296)))) (node (node (node (node (lf 106663500726410) (lf 112161729380396) (lf 106663500726410) (lf 106663500726410)) (node (lf 1450033) (lf 7010483402019495477262) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 136905775325369)) (node (node (lf 7674638256168252850316) (lf 123159127523406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855787295844221082) (lf 8117261029244364079126) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332690051153) (lf 3162407)) (node (node (lf 4228079639) (lf 15234875406) (lf 4228079639) (lf 4228079639)) (node (lf 125358017413317) (lf 7231952427191074488352) (lf 125358017413317) (lf 125358017413317)) (lf 136904835915977) (lf 3424615)) (node (node (lf 12416524453) (lf 14764761180) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 104466221613116) (lf 121510062301325) (lf 121510062301325)) (lf 1657385143260479568) (lf 125356405981236))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 103363622961166) (lf 12550840499) (lf 12550840499)) (lf 66526963769431) (lf 14020088513050675216444)) (node (node (lf 98966248267922) (lf 136354877866086) (lf 98966248267922) (lf 98966248267922)) (node (lf 16980091053) (lf 6789149499130388987926) (lf 16980091053) (lf 16980091053)) (lf 123709890896033) (lf 3211577)) (node (node (lf 1335331) (lf 1022407286104293408) (lf 1335331) (lf 1335331)) (node (lf 1035945575865450695) (lf 114359947362336) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 109412288176133264657432618) (lf 3424627)) (node (node (lf 1417261) (lf 82472767504396) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 127556100358206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007219) (lf 113262180548666))) (node (node (node (lf 112161729937549) (lf 9371981913024715604014) (lf 112161729937549) (lf 112161729937549)) (node (lf 103916265447573) (lf 7674521155976508391444) (lf 103916265447573) (lf 103916265447573)) (lf 1117012018962432152) (lf 17114775790)) (node (node (lf 3825410071) (lf 8412643151291691417676) (lf 3825410071) (lf 3825410071)) (node (lf 12819308705) (lf 120956346138646) (lf 12819308705) (lf 12819308705)) (lf 107598678076773038304280644) (lf 3227975)) (node (node (lf 1026915284316102818) (lf 1022431475763118118) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012103) (lf 114360215797796) (lf 15638012103) (lf 15638012103)) (lf 892973) (lf 3359103)) (node (node (lf 103915460010125) (lf 114358605185036) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 127557308317776) (lf 6510223439) (lf 6510223439)) (lf 958565) (lf 117661569302606))) (node (node (node (lf 2214731789) (lf 112162668904506) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 7010609506107596963860) (lf 16711622825) (lf 16711622825)) (lf 16980386013) (lf 3244301)) (node (node (lf 14564139161) (lf 9298276023513268551766) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 855768597904474138) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 3277145)) (node (node (lf 1384489) (lf 15235317828) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 103365904662576) (lf 1663115) (lf 1663115)) (lf 1040495) (lf 136350985551916)) (node (node (lf 97318524510375) (lf 6936651389728249266190) (lf 97318524510375) (lf 97318524510375)) (lf 712787) (lf 7986798679) (lf 126459138850916)))) (node (node (node (node (lf 598057) (lf 139649520484396) (lf 598057) (lf 598057)) (node (lf 3288702993) (lf 720654012013346830) (lf 3288702993) (lf 3288702993)) (lf 119311441748119) (lf 1121531563521933528)) (node (node (lf 10134659219) (lf 139651802185806) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 6789122477532624715798) (lf 1548349) (lf 1548349)) (lf 53332689952801) (lf 3457325)) (node (node (lf 6375858203) (lf 1022425976996937748) (lf 6375858203) (lf 6375858203)) (node (lf 12027736546106405347394) (lf 103364830920736) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1117020816129425608) (lf 3441003)) (node (node (lf 15637881001) (lf 5682236762817187397644) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 118759872987196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657384043480219696) (lf 139650057355316))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 104463134605326) (lf 12550824083) (lf 12550824083)) (lf 8120901657) (lf 139104127525053)) (node (node (lf 12080840853) (lf 139654889193596) (lf 12080840853) (lf 12080840853)) (node (lf 69823216705583) (lf 6936804516513626652694) (lf 69823216705583) (lf 69823216705583)) (lf 123709823844512) (lf 3359035)) (node (node (lf 11476983971) (lf 1022425977802244128) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1044923081460269088) (lf 5436416071) (lf 5436416071)) (lf 1941675) (lf 3424633)) (node (node (lf 26941055082509) (lf 7674566187574735667212) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 972885277960503364) (lf 131405666967695) (lf 131405666967695)) (lf 1859795) (lf 126456320278586))) (node (node (node (lf 113811198713999) (lf 139650057355316) (lf 113811198713999) (lf 113811198713999)) (node (lf 6936804533563976614036) (lf 84672327663636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832722075) (lf 140204243271870)) (node (node (lf 3825475609) (lf 8486466156383682871372) (lf 3825475609) (lf 3825475609)) (node (lf 12685025441) (lf 7010483408616565243930) (lf 12685025441) (lf 12685025441)) (lf 128108474179749) (lf 3457357)) (node (node (lf 1368103) (lf 1022424879364341808) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 792724800190939174) (lf 14564335817) (lf 14564335817)) (lf 8389501005) (lf 3473791)) (node (node (lf 8707655931444491223180) (lf 9396011020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 14764720220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712114405) (lf 136353267253326))) (node (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399019) (lf 882786897133862932) (lf 34638710399019) (lf 34638710399019)) (lf 53332690001999) (lf 3195157)) (node (node (lf 102264984453258) (lf 9298276032309361573990) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 114359544709146) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3408225)) (node (node (lf 7046766631) (lf 1044959921408114758) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 114361021104176) (lf 51132727140421) (lf 51132727140421)) (lf 7449927759) (lf 1425454)) (node (node (lf 97318524477583) (lf 675618015739559950) (lf 97318524477583) (lf 97318524477583)) (lf 1728707) (lf 17114783975) (lf 136354877866086))))) (node (node (node (node (node (lf 548899) (lf 139654889193596) (lf 548899) (lf 548899)) (node (lf 105015105904783) (lf 7674539167076483022862) (lf 105015105904783) (lf 105015105904783)) (lf 5973254165) (lf 66527500640313)) (node (node (lf 14026940559) (lf 123158993305676) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124557991190806554) (lf 9932881940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523620447) (lf 3211553)) (node (node (lf 2214780943) (lf 124803965763596) (lf 2214780943) (lf 2214780943)) (node (lf 125907571876035) (lf 6789149504627947126816) (lf 125907571876035) (lf 125907571876035)) (lf 8121032805) (lf 3391845)) (node (node (lf 7046832169) (lf 1044959922079203408) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 7010609525898806263864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040911055) (lf 126455514972206))) (node (node (node (lf 1384601) (lf 9150620983040286703660) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 7010555459613533536270) (lf 11879702673) (lf 11879702673)) (lf 972895731106496662) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (node (lf 1423171021246464044) (lf 8117288050842128351254) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 12986944728738600517712) (lf 3522863)) (node (node (lf 1318945) (lf 1022425977131155478) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 882793494203629600) (lf 118211393151171) (lf 118211393151171)) (lf 1117020815994978472) (lf 3408241)) (node (node (lf 11611234467) (lf 8117206980551277395980) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 108864402407486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974899) (lf 1835104))) (node (node (node (lf 7453250302387237781643) (lf 8412634127599762243630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 118756785979406) (lf 31339638464533) (lf 31339638464533)) (lf 136903762043081) (lf 1139544861982818492)) (node (node (lf 117657945956498) (lf 8265069188806141919290) (lf 117657945956498) (lf 117657945956498)) (node (lf 17114325167) (lf 7674701301061115166742) (lf 17114325167) (lf 17114325167)) (lf 843875) (lf 3244349)) (node (node (lf 10773132750418941878306) (lf 15235022880) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7047028805) (lf 7010591500505180471332) (lf 7047028805) (lf 7047028805)) (lf 1859755) (lf 3375485)) (node (node (lf 97318390292645) (lf 7674638245168773726220) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781587041621250719886) (lf 127556503011396) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389599349) (lf 117661435084876))) (node (node (node (lf 113261375783055) (lf 8412634130898297126964) (lf 113261375783055) (lf 113261375783055)) (node (lf 9002857885867424645268) (lf 87970862596116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14094516378) (lf 3178761)) (node (node (lf 12416393367) (lf 9150621000632472748108) (lf 12416393367) (lf 12416393367)) (node (lf 104466222547104) (lf 8560009910810986151962) (lf 104466222547104) (lf 104466222547104)) (lf 57731273252903) (lf 3457359)) (node (node (lf 127005338443943) (lf 15235153968) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 855775194974240806) (lf 13758980291) (lf 13758980291)) (lf 15906676909) (lf 102266124582956)) (node (node (lf 34637904994343) (lf 6124985643284297842702) (lf 34637904994343) (lf 34637904994343)) (lf 123709085556881) (lf 1135043461982748852) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 8486313016404165951532) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 6493974567954688507918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1761367) (lf 13872496542763149099064)) (node (node (lf 11879587985) (lf 138552156323916) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 7010456384819777716246) (lf 103916399583387) (lf 103916399583387)) (lf 8523604047) (lf 3227941)) (node (node (lf 6375612431) (lf 1022431474152505358) (lf 6375612431) (lf 6375612431)) (node (lf 1026932878649893058) (lf 7674638256163890004000) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8121032745) (lf 3539301)) (node (node (lf 12416524455) (lf 124809066037336) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 120958627840056) (lf 121510062301381) (lf 121510062301381)) (lf 16040714415) (lf 113261777895476))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 101164599672846) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399665325) (lf 6789140491931134230550) (lf 103916399665325) (lf 103916399665325)) (lf 12986944727638820388896) (lf 3375413)) (node (node (lf 15100813465) (lf 124804636852246) (lf 15100813465) (lf 15100813465)) (node (lf 963883583378350274) (lf 8560181050895361425440) (lf 963883583378350274) (lf 963883583378350274)) (lf 909411) (lf 3506545)) (node (node (lf 12550791339) (lf 6493929530858903093260) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784527) (lf 120959030493246) (lf 52232238784527) (lf 52232238784527)) (lf 2023669) (lf 2064508))) (node (node (node (lf 112711552835723) (lf 9371873826633658515502) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 5682272796012252938260) (lf 101716973740197) (lf 101716973740197)) (lf 1117015867454570696) (lf 14093884496544902398014)) (node (node (lf 1253401) (lf 9298167921729048674362) (lf 1253401) (lf 1253401)) (node (lf 12819341489) (lf 107762206408726) (lf 12819341489) (lf 12819341489)) (lf 1859747) (lf 3195205)) (node (node (lf 99517413531813) (lf 1044959919126413348) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 104464611000356) (lf 13490512069) (lf 13490512069)) (lf 893029) (lf 3473789)) (node (node (lf 130304007577765) (lf 104463000387596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 118761215164496) (lf 1712209) (lf 1712209)) (lf 8389566565) (lf 136353133035596))) (node (node (node (lf 2214731791) (lf 9298167918430513791028) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 96766955749396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 68725987057741) (lf 3293449)) (node (node (lf 14563877013) (lf 9371909873022863589454) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 96767358402586) (lf 4765294659) (lf 4765294659)) (lf 131407277777063) (lf 3424597)) (node (node (lf 126455112851618) (lf 1022431477373730878) (lf 126455112851618) (lf 126455112851618)) (node (lf 1695947) (lf 11140841510) (lf 1695947) (lf 1695947)) (lf 1135037413527748780) (lf 123156845821996)) (node (node (lf 91277957943850287122169894) (lf 81373390077966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1008921229322190992) (lf 8121147479) (lf 126458870415456)))) (node (node (node (node (lf 335889) (lf 117659287601196) (lf 335889) (lf 335889)) (node (lf 3288719405) (lf 7231844330904412749838) (lf 3288719405) (lf 3288719405)) (lf 52232641372183) (lf 136905641238745)) (node (node (lf 1204243) (lf 125358150811726) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 8559982887014198624278) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332690051105) (lf 3309863)) (node (node (lf 6375563287) (lf 1022399588717477908) (lf 6375563287) (lf 6375563287)) (node (lf 1630279) (lf 828750298675085344) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3457383)) (node (node (lf 15637749925) (lf 15235514460) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 107764756545596) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260479536) (lf 126455917625396))) (node (node (node (lf 10403029131) (lf 123156980039726) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 7674701296663068655630) (lf 12148170915) (lf 12148170915)) (lf 6510288969) (lf 14020088513050138345532)) (node (node (lf 10201768082) (lf 138553901154406) (lf 10201768082) (lf 10201768082)) (node (lf 1135011022429913260) (lf 91269531746326) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 123709622460577) (lf 3227961)) (node (node (lf 2617548835) (lf 1022408385615937568) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442498) (lf 118757993938976) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1958125) (lf 3252619)) (node (node (lf 26941055131661) (lf 693631314737446924) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 108864805060676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023651) (lf 117660227125306))) (node (node (node (lf 1171471) (lf 102266661453876) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 675621314274443284) (lf 101716973625493) (lf 101716973625493)) (lf 9150593986187843141784) (lf 140204243271870)) (node (node (lf 2214797333) (lf 8486430127586663841868) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 1044917583902130198) (lf 12819243169) (lf 12819243169)) (lf 107598678076773038304280612) (lf 3342663)) (node (node (lf 1026919682362613922) (lf 1022435873809694758) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027399365) (lf 118758262374436) (lf 14027399365) (lf 14027399365)) (lf 8389501029) (lf 3383707)) (node (node (lf 130303739076749) (lf 118756651761676) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 120960775323736) (lf 6510223437) (lf 6510223437)) (lf 7852564533) (lf 123159127523406))) (node (node (node (lf 3288473613) (lf 113262180548666) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 103364025614356) (lf 16711622809) (lf 16711622809)) (lf 16980353229) (lf 3260685)) (node (node (lf 1269787) (lf 8486529217773582450784) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 104463939911706) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 3342681)) (node (node (lf 2751782949) (lf 1022431477910601798) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 855780692532379696) (lf 1679437) (lf 1679437)) (lf 909391) (lf 138550008840236)) (node (node (lf 105015240155307) (lf 7231799294908138962958) (lf 105015240155307) (lf 105015240155307)) (lf 1761491) (lf 17114800375) (lf 136354743648356)))) (node (node (node (node (lf 1188989886728962064) (lf 8264979109117012951084) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11215841098488869093392) (lf 87970459942926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804250415303) (lf 1121531563521933496)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504365) (lf 6936696430122569564182) (lf 33539064504365) (lf 33539064504365)) (lf 53332555800657) (lf 3359023)) (node (node (lf 4228046863) (lf 1022431474555158548) (lf 4228046863) (lf 4228046863)) (node (lf 12027736550504451858498) (lf 855771896439357472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1117020816129425576) (lf 3457387)) (node (node (lf 3154485291) (lf 5903597691702104670220) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 120958896275516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974965) (lf 1523770))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (node (lf 837768498751226002) (lf 107761669537806) (lf 837768498751226002) (lf 837768498751226002)) (lf 103972048137830297584074776) (lf 139104597410012)) (node (node (lf 1237015) (lf 7600977394952135344186) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 828744801116946454) (lf 8523341883) (lf 8523341883)) (lf 123709823778976) (lf 3391803)) (node (node (lf 12013854883) (lf 1022435873407041568) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 10738188320) (lf 5973286983) (lf 5973286983)) (lf 1958115) (lf 3449251)) (node (node (lf 33538393350157) (lf 720652912501719052) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 118760409858116) (lf 113813078204559) (lf 113813078204559)) (lf 1859763) (lf 136351925076026))) (node (node (node (lf 113811198697611) (lf 8264979113515059462196) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 6789122476433113088020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14765670602) (lf 3416479)) (node (node (lf 5972959257) (lf 8412724216084984234060) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 7231844337501482516506) (lf 12416589985) (lf 12416589985)) (lf 9003074085041039229124) (lf 3490125)) (node (node (lf 56628003282983) (lf 1022431476434206768) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638077641) (lf 96768163708966) (lf 15638077641) (lf 15638077641)) (lf 8389500973) (lf 3539327)) (node (node (lf 8707709976289488486540) (lf 127552744914956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 127558113624156) (lf 123709085573325) (lf 123709085573325)) (lf 16712114357) (lf 138552290541646))) (node (node (node (lf 5436219409) (lf 138550948364346) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 107762072190996) (lf 34638710399003) (lf 34638710399003)) (lf 69825498701911) (lf 3277077)) (node (node (lf 2214813719) (lf 1022395190134030348) (lf 2214813719) (lf 2214813719)) (node (lf 5167980613) (lf 1044919782925385754) (lf 5167980613) (lf 5167980613)) (lf 7047274597) (lf 3473761)) (node (node (lf 3288670245) (lf 15235334214) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 118759067680816) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119) (lf 112161863598126)) (node (node (lf 131403519221927) (lf 82472901722126) (lf 131403519221927) (lf 131403519221927)) (lf 1728659) (lf 17114783959) (lf 138553901154406))))))
set_option maxRecDepth 524288 in
private def p21701 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5e37c86968d271be434946cf8e8a1b3a34ac7430d2916b639985ac8a6b1c8429a46718e3a14d200fc671003d19be337801e8cd319a400f46678cce007a645c573098e322a380c62b0e010a063168280850f18b414342838c5a0a0a142c62d050918c631486308c7318a431c46378c5218da329c62b0ca5135e26284d689b3131426c4ce7899a339a658c58d196107fe0c681fe98c3062c6304c5d8116317264ac4c9192932162bf8c84964b062c5924b2d83222cb2621c03718850506267814085f7133417d44fb899613ea270c4c909c1138e26484e289f3132c27c44f7899613da27ac4cb09e930063148c0089cb13242724cfd890210d45ec471b8e3614d267dc1bf0376270a020c061007e01042a54cf996e2164c5b54b85970a2dfc3038b7285f30ccc26682f90b8533de2a381b30362170c67ac3f907f60052679cb1d173612945ce4cf1810e0ee46764cef8b6216dc30e4ced8082018a476c48f091a23b2675c55b028a070a674c36307a20ed2668ca3d03d22da226fc5dd1812137a313c00d06e23342312c6250b5e189a673c35306b20bea665c44b19952b7e50b8aa302262b7a571cae3154e044c50d474997d61c12257c4af0dfb1bf43a446bd8c521af2632c5b3083a1882357c4c50e0a1abc26b824b09fa09a430f46338c5218ca34ec72d0d3918d6314863497f7068c5fd46bd8c66319435e46e78e5a1b9a20dc41b0b851c2e11f85c28d631c2c39686b08d371c2439f869a99cb1a8c361469f8eae1a7a671c4d3133533860bb895899ab335400f47158bf6110c30e46e58e2a1cfc3724cdf8e5a1c2a66ec57b09d119ae39b866b003d336e384873f0e993366073802c99af3334410862099971134016482181e2332a33ec7450cf9207e150881e90232044150882099ab19cc3344cd38d1204b2668c3330799333e2eb87358e7e1cd42d646738e8a19ca666c0f31997023c016468f8e6e1a3a664c0870059331e07a802c8cbb162c1b7865d198b16e422f4cc38bfa161432b4caf995e195a379c73f0de533062698b548dd31c0c3744cbf812600b2362c6cd0d891c5e39687168eab11a422f4389898a1c1436c84d903820e2235ec7550d7a1936315864d0b4e0a0265ecc230e8d1bf63a586fc8dc31d5c3704cbb8be215ec3254cb9810a018a65bc5450b7a119265ac31909d1324e1b2839c97d30d6c0164be797ce0a645f4823b192513be277801e97cf15240d881b317cd32ce34486b78e6e1ada38dc71b0e961b8a35dc6f90d7532c6164865a995f16ec1494cad8aea192a38fc71f0a6932ae23a8cab0a761912655c4750c8632a62d9845e994f17fc32a4c8d8b8208ec11e8c8d08cd329623085c10535197e32f874899470f4c2cd4ca1835e0b0c14b4c1d81f60dd460e8ca08ca318ac3284ca1836603ec14c4c9f804a00a409947018afe1942330c6610e0119b600f866d04dd114e05280cc889f113c0148452993b17fc162865888570b1432e4427885616e42134c9b86e20db400a4c998c5618c43538c978c5617c42bd864c992b06440c584e08e33132c267816c8ccb199438c8534992708f4648c3751919323e02280f9191b0dcc00a436786d60d9c00a4c8b89fe13aa644cc6d0eb5321e26684cf002932162f984890c95320e3a786dd8e5a1b72640c4790ad2191263fc59718fb1d243a5872698f72fac3924c798d3e1d5c3924c778aea31d6315864c98e713242f0856309c131c609f817298ab13242b38c5498df085c2cd46a798ca1d52331c6630d4d31b639f871498d7067c10b81ee97df2fbc29a4c6981d20312633c3f708bd192e315864a98cb1d5c3a346a38e5a1a8a063c06900ce002401080c698c705ac2c4816e98c305ac2c48c3e84db09b400f866d8d7213be391866c83ff13bc0ff816c84cf062c09c815684bb09742da826698bf06340fd816a98bb07440284c5b87ee118262cc0a30142170a62bc235052531262ef80bc965f16ec2e08424965b13cc1aa8c48964b04e40aa42f785ee0d941974b2396460cf419d8b2496472cb41a18b229653315c597833b1651315e1a08347164531560d4854a98a7161c1b2854a98a3063c01640b5813e02d2627c18504d5313604f8c4b81da02d2624c16f00260cca623c355005931165a085931669310e0ea805098830144029856d03b530fe0c5813902dd30f60fd8c3b831a05c2002c005003e0c6c33386d38e861b4a61cc5f7186930de1f2802c986b163416386569867158c2f08640986309d413b802c985f0d7c0164c2d813a02ea615c02108a130a636f85350cc21c82613c58f079930961fb8bf308ce0dcc1984c238eae1af21f7c6fb094d0fa61f4802507dd30862b58c14983f0a5c14a853d0b6a190260ec5c108cd306e2a481b103662f965f2846698330f442554c1783520aac14b4bf9898a175c2ad8bf8982b0ad43204c13846a0992608c431094d303e26484de981b0da42324c0b84e60982604c3590c391bee5f586fa980f0fdc602c36f08bd300e1b784669803174c2af82a50c652ffe315864f0ca2167c294863297fb1d6435fc74b0d7d2fee118828097f3051426c4bf787a2129a5fac35b0a492fce1b78bf187ee119a5f7c74b0e352fb6178834f0bba0c425f5c7570ea92fa623285c105312f9e2328be587fa2f8e1ff80148a3f11f41b183190765147628e802b0a3d) (ReplayFast.packedGroup 6 0x1c0c39d4de399be378a731c7090b2d39862a88e569cbf174c15086329cbb31ec3254e5b87ee170a6dbc5671b6d396663d85949caf11b42e886309ca7394c6344e5587d20fcc04383cc9ca7029c0548cf58c2e18442e140c3801e00240618cf49ca331647204e4f86660cbc17b8dee9c9b0324725c0a9014e170a6e9c035010201440298e1500c20d942c78dd29c9306b40b485890419391e29b8541074137162908dc50a4d0e9e1d3853b073d39161cd838d0a95390e11d81b105311a06059826b0d761a02720c0eb016d38fe2b384e08d2b1a540b081e500c10f2e078808317d10f161e283ca9c7b12945ec4e3b81260fca71cc02108ad38de1ca83f29c6b02341f84e3386aa0cd2718c5370a820e8a6e9c56d1ba538be2c98be0860b13fc1824e2d8c361492715c0a518d138a6053829898ff154463f4e27868219aa712c19d06c2186c2934e2381b6026420a80c09c430c5422884550a36332a70fc4dd0621387605585c28d2704ec0ab401d831605aa00dc4dd0a4d006600d8019003a051c34986810cf2000605980010091386e20784509c33027c05b4e17806e014a02dc03100b5385601a808100c5193631685a90e3a1b0c3ae864c8b53168c2d48e1398ea2ff65fe82809c23064c0ab4c7f98fe18c2707cc9b1bdd383626e83149c170fdc2144e098df2182a703c5a70501255e4bc895709ce2642702c55f0ba218ca67accf50851380e2f88c9719121c7a700c5bb0b8210a26ffc1a303e11cde1a787369bfb04dc0a34dfb839a05526fcc0ef017937de0798451004a04ca6fac08900a937ce07280ca9be3020c0334def8b0e152a6f6c08100a937ae2a186569b37156426c42c98592366a6f4c0a50191379e0cf8dae9bcb150c14d4de38286135a6f0c5870c020cb427a4ddf828a175c26b4ddd85823772390c2a10e4137762c086509bb70aac6c346358ba218d2657c2c5055a367c65786409bb3023c0994dd7834a077a6eac1a5041d374e0d2854a8497051412544d98606136267bc23519ee315a6e8c28d0b851aa635486b704dd34be2f28d2e9b9f18c4353864e9b83110c6e04d9d8cb2196c2dd8d9c9b9b0f7c1b28d798b0e35e26e5c5e5181d32562ee8c948c73174c2af86389b9317dc32c4dc7806a00526e2c5f909f5370e2fc8dba9b630b0c6d84dc18bf636ea6dfc5f71b7536f6219840a9b77177c13986209b73150c6bb4db782a2138231cc2a50c7136d611a8294836706cc14b4db389fa13da6d8c1af1aed36be02c858303e136b60668453014e0a526d5c0590b0633a2605c5df181536a62a481de9b4f03a40654da581120e826d1c18f02e136860118027026532be29b853d195d367e2d785b50cae36762a182929b3716340d78cae9b3300841f94d97846a09826cac0e5018912ae243857f0e020f442558ce89b2719f43344d9182a2363e2b384e49b1b15941884d8b8b1e152a6c4c3f50815361e0d48292895704342554d85846a170a6c1c5570b9e18c26c0c1a91aed35fe01c80509afb109425883c29af703c40164d0386d2340a64ac5f9192935e619683c29aef0aa462b4d7585ea0c326b9c5fd0b0a195269dc2c31a75359627e831709e9325628884f989ea13e429b8589192a35940b54d7189fa35be21786089adb1a9c3194d6b8b1213d26b4c13b02a5359e37887509acb04e42704d27889e2f3a682c2f1065d11be2378d1707a234143a842838c6632f4141447988f2349a6b1c44b0a2a18726b0c0ff1599357e0c8816a9abb00a45f9832308822fec2134d5b880e2a1a6acc5630bc218fa6abc35306aa18726aac72b1aa718246a8c6d50e71353e139862489bf146426f4d4d8aca0c2c6074d2d8ac634b26a5c03d00c135262ed8cdd06c218826a3c65f0e7535160528d4381ce03126a0c131186134fe0ce85209a7b1724280860a8d5b1ab43374d3b835e0a4a69cc23f001603f269bc1450d5d34d601e80689a6714dc6074d318a021d2e2ac874a9a5f054412f473d8e7a2f82696c5e1181d1d5e2fd8027089218943ab86209a5717842b18d2988ea18fa693c5690c7d32e601e8cb89a4b00f40314d2387be0d941e14d218bee195268fc227044a00b268ec2c71a37163432d4d1988161bc43864d1788de34562ae86309a2715a423b863e9a2317fc61a451f87a2147a687c36f08ea117a686c08700cd342e2b486409a13162c6534d07812204ca682c661094d30462368c109a0711cc22f4d018a82195267fca1f021227fa66ec5db0c3d32d60cd852098d708ac114802c98cb00440624bfb814a0312410c5cb087218221fdc427084a0fec06247578bba14823a5c30309a91d160cd85248e8717dc399473f810a019a1e2c54107891cf65c8860717b11cde17883328e67162c32a472d88661822357c5d70d5d0e262ad838889bf132426f472b8bea32d228fc57d0a3d1c8e2dc8c648e4318b45fd471f898e3372388c19910411c1e2bc8c6a89ab131426a44e9898e13a2327c62b0c9d13ae26384ea8d331d2c34c46db8e961b6a381c74b0e0d16b63ab85ac8dab1d5c38846918e461a4233bc7230ced1aae39186aa8da31cdc36846858e6e1a12366c7370da91ace36686b28de31c0c37846df8e061b7a38ec72d0e3d1c26396872a8df31cfc39e46ef8e7e1bba37bc73f0e111b2e36586f68ddb1b2c37646d78d961b5a356c6f90d59)) (q (ReplayFast.packedGroup 6 0x3c561a38f149e370d3c78d4f4d86e63d32780c1771e010f2e0ce83ca9c5b06747164d638bf2358a69ec5ed1a7936ae2428daa9e4b03cc792401b832e006a79fc1911e7d0fae25b83ea9bfb05dc6fe4e678a9e399a4b9c53912e51cae2be872a80b701b402d4dfb832637ea38fc5f10e3d3e0e0408f829e2300d47884f9181d63862764c34f1d91019604080649dcf0d647734d918bca3642682c34f1a09318609c8c609f1f041c0858a2c9ee308e47b84f8d98460a02709c5290a5a384a7c5c36108b1331e0cc8cc69f13064c0a9425b8336149a076c0ed04b53e1e04680549f0b0d7422a425b84b609627c1c0351c2a163c0304f818b1e352a6e5c1531b9605527bfc1cf04593df629d83c8878f163c1e34e0d86b638327bdc08b1e913de60428d4a9eef150c2a483cc9eeb02341ca8e168d5714dc2a181da8d171aac3454c2f833630ba022c0450086152a7b9c093033608b27b8c2370029007609c801c9edf2f947b6c0f900293dae0fc8085008136262388d889ed30d8c1c24f6798fa166a7b2c5b30b721882391c4270bf61c8c2124f6386a20cc271cc58d0caa16dc2a54211804a38e2105c2110a86082a0f8c57903e13d862c5858d0b0a21327afc4c70ae61992323c5630c8d3d7611a82a918153d6e1cb8037196e00e27acc3ff08bd3d3e7a787a69eaf36341d1439f873e0e8c2b28ec89eab0da46334f5381ca2fea7a8c0831a493d3e23687ae814703ac05b8e19014611927a6c00d00220ff407e84649e9702247a4c03700a135562fa84331aa91cde2e38ea68deb13bc37a843e85ef0f1439b8f3305ee161c1e44f47865e3c641994e1d815a3872018c03100da012a796c3ab1e593d161a184ee9e870d4c0164949811a2522797c03300f233547974f4189663c3e079845883c70d8478741d983b214f40f14f0f81e63c3a79fc4f302dd3cf61ad83109e770d541994f3982a63b340ab4f378112014a79ac08900a13cce178834f06193cc61ac84509e5f01e41bf804a9e5b0cf418d4f2b806a02040294f29832e311a793c58b0cb53c961ae84b708ad3c8e01b8c4098b3027c7824c49989202da12ccc59016d093e12c824f0b85000633980009e430084012845887d70d7404883ea9e3f02e4624cc4918b13c761f18cca9e370bc439b832f1e33161c27b4039807200ec2a54e1f86b6387a75ec18b1d793c5e3dd879505421fe278ac2ef09ce0c72789c0e91bd13c4604080509e1f022401643b987720ef42a54f0d8b8e18ca189c2f506250f061df83c10a9507e60fc82050a953c2e04d824701653c26013802909e6149200dc35b00353c1e33786bb04d53c1607780b6985700946154c2f812630ba781c357071e0c3212dc25b1dc130562f185e102ad1c4e2b585b118291c0e381871299c300f464349738a8e25ca4c3c06f121d25ce0f08e1103bd259612280d90165239e27f88e6929f25944b98343130d05f60be8ce1129d3c061248dfc9dff020401a80609dfb13bc30386b904dd3bee01980489c2313242678e109df303bc22c4ef780fe01c4487497181c6027405b4949872a014a0bec18302fa25224b2c34b068e25c24acc66b0cd219d4000c67d0001095e12b8ef080cb00d4032495392a625940bc895892a7061c0be8952923b247420a89169dcb3b944cd4e758a9e39d2772c4c909963b9277ac0eb017902ee04f80ba9dcb3b94779c5030a0e1fd2778c4c9099e25ea777c5b70b7a10a24c9c99b1326181c4b44eed8996133c0b74eeb832e0772774c975080e264a773c4c9099a0c42772c4c909963b8e3fb84ff0ff93b8607680bc9dbf13fc3dd47ef89fe1fba71bc08d1c6d3b76356821e84cf099c1064d578b6e16c46ab498f86a618724bdc19502ad24be4bd898f082a24ba76dc09f1db300dc6434ed78992132c01480270a413b561af8ed381260fc2323c5e10c8d3b462ba85eb18e936de2f28db6989f19bc35d8c4e9d9f14dc29e820e9d9b159c6074ecb86a61152764c2f106213b1e72580c49d8b0dbc1e44ec39c960332760c18f02dd3afe04e80e301913af609c81529d77022c0284eb9847606c41494d5f89f6357c27a4eb789ca065c6074eb58ada0782759c0fb0365399e2e48e66885717dc2154eb18122024c1734eaf8116024c1d04da581223692756c0831a95212e247848710953aae1b4847308c532362e08c8c9cfb0c0c73e4ea9891e192a67bc60119ed3a9e6b6864a8e57131c3954ea58c62351c3044ea38bfe1962750c4e90c120c5c21784249d3f003c0b54e9d8bb6344a74dce830b293a6618b83cf078535562bb84c70a063552073c0e701953a5e3a787090b293a561628dc8991b119c1ba8c8c9d270fdc2124e91865a18042124cd38cd6334a747c56703bd3a3627e85949d17141c3044e8986d2117a629c4cb18a5356e5e28d5b17b13a1e3ad86f90c11399673284d69d0b39943044d518c1235442744e838df21ca2740c60109e939fe303840a9cfb13541c286df0e19302618a835b181139ee0cb815a89130c6464284890eba1b9c1d94e798aea154c1eb85949cef0684140476183421d8273ac5750bd6141c72c8c749ce7076c0f0822b00a5324e1ef8c929ce30dcc1874e6f8b76097a731ce630eb9304e11a8c129cdb03e4609cc1304be03b405b4e6b82a2159c0ed4e698e061c9a704ce090eb5399e28384d49ccb) (q (ReplayFast.packedGroup 6 0x29fa6a3c5011a8d35e61fb836f180e3a442588d78a0fb0c5417d4c2986c630a21e8c3d11ed13a261fb84771d1111be242846e9d07153c2838e8b1d061c6a7fec02107d9328e2b9850319451c6e2bb83d50b290ede1b1871a83e7161427b8ffd02ba0c5c0f983b71d371ba43524d479a8e2082696c2fd09fa34b2651ce9b10410cb62a98ca2861f180419642f185e20c3a83dc3d70aa6166a83cc5750b29208e2a988228ac315fc2b04c198906306283bc54107493a2e2e48e8a91ab0f541eb88d490c70f5c4315075834a076a5fbc48317ed0cb6196842ca0e7120c1ea84a6a0e341ac07a84bca0df18042c484f6a0db008c0108278a0d712f47c284be838f071c0e7854aa0d30bac62f82e49bcf085c6f350618aca0d9c83080149d1f06a47475067842e1db2832c6010851418e02c848f14714186184839ca03f407c6534d6d9c2635b282fc4ed08594176058825c9d0316247404ca9995218fa82dc2c30ef914ce2e585329f9b0dbc7e68732a0b3029c0664e678b960c0c73350578ad6191258dc5cb1635415629b8e31074a0d5c1f85053804208b2736c2351cd9414607881329cd7088c73544f9981e3ccc27c504f857e3b42826c36908ee32a4685504b801e03f2824c0e91f1535961b185951aca0eca820c3f720822fca823c3f708ce316c1b4847a9d0b0a946b6466583461992735c1a51cd5399e2838e851ccd411631681a10ac30d8c2b05043898a3f1c3a54d318b9634c2820c601065a3a44715842ca07f06440b8503d8a0613a281dc5eb195933ae265851d13351a6e34d8cea9e6f00dc79b503986a20fca81bc1451bbe0936358824ca06b0b0463a4735857e39da200c507098a17ac31585cb0eba1d6c66f86f908021cd2819cc230e0940c635f8e768ccb160c1b18664a05f150c0ef43759f3e0dd422f4ea98afe3aa26b8cde11ae23a42816c1890d0140ae15e901291ef141c47b4c4f830a313a379c5510c6110662f7843307ea1bcc37c84191aca1cb2702c2a31c0940a62a7871ca04f0aec7c950258106018a434c86910c9408e2388d14a043319c2a08ca6a03f15045f8486987a621a280ec5ff0b85406e219848d17b1094612885c2a03311ec60347499da21d247ed44d98ab23f1c26c501788662f5a80aca8517ae101c5e150138b0231d2808cbeb1da1403e2ba85511ad914ce2838e6708061822297c5330a5d403651a810f1639402e5ce8b972013101c53b500786b211621fcc429084e0fe4198500581f603e46434fdf808a3f7a801cba1146a0484562500187fe03f27ffc35706293f5e7c583611fad3ff62c284f49ff70d6418a4c2998523da268cc46b0872172c7ed85071a32337c2d287410c1134662e583031a323f6a58dc3f516353fe61b483a29fef11c43e94ff58c12100c26a4e7f8e960c0c73f4a65874629941d24ff3869a1bd2648c23719212ec62c98bb09c17110c2fd8e0a9fe300a41f646bb8b1e0f2233cc6bb0cf13fbe2fc84f49fdb03642064feb8b6a16ec31144018c1210047334fe98a9207727e9c5731fa513ae2b985030bda13aa7f3c4710f413f9623887b29fc7140c2f6860a8dab1b542cb4ce5898e3392385c01100261c2a7f0c3d31ed13f7e70e80fc9fbb17b4274472d8b961cb27dcc5cb1f7136f61fa8dbc9fa315dc7e84fdb8606399a7ecc58f07851cb62f7872c9faf009c2934fd187a616527c7c5770a0e153c18183d31cce39a6734859499cb17d439a41ef8d461c240f7859702ba36ca338c6f70ce12ce62c285fd09ed2c6e219840c962f33946d74ac386b20c3255fc7250d3e37fa553c3651fa128ce17a8a3286f30de42cd4a9f801a004407e4a6587ca0c42519cd911b6e0d6c18648e58aa6153c47245618ac21c7250bca1702422a8a509ca13153e048458d4a1b9aaa1ffa508ca1b154e048459c49f593e62b0c08789f493e7042c0838a3293cb279458b8a9d024228424f2cf8f157e043c4f949bf94a2299409089e4935b26fc4cf812113593f560d48235055e0a62651c57719453f4e28185969fa30f7c1e44fcf835e0a5a60dcc1b191a0a6247ec50711f93f362dc84669f9700e40294e739ce600dc0f04fc98a9e141c7338e690b2d3f1e2d687049f8b022c02a4fc38a6e15041ce4fc186b20c427dfc5790b2d3ef62888fa98bf213da7d3cfa71f520c32179c2f306191bb600f86ed07b93eee2ee8511192a1384271834f05e215941864fb98bde10cc3064fb7865600520b6c18f02d93ed62a084668dab1b543924fb3841a082c2c78d249f6303a40644faf9abe150417d4fad9e66303c1aa8eb6994b32942a484629f572cbc634842c9d6f3adc2928c0e9f533e9c015835b02a613826aac5cb1aa90a6e60d8c8d05353e9e2728eb702a534ce69984f49bc7141c2e4854f1cc63b4410a875d1bc6076a7d2cb4f0382273a737c5af1cdd3e8e0d78c5681c7039c06580e304c13e862ab85cf09ad32462e082391922119a1bac37500293e7e1fe837308bd30de1f38c369f3b141c7cdce091da1398e2ba854f1da2141c7314f998bee195a7c6c7470a623e327cbc3f71a053e5600581a71ce535b66b68c749f27397c65e87209cef08c414f8e769c430d647104e0f8996383a340c0d90d0136260108e188e6f17446c445a98bd61cda244c57f091114be29785a88eaf00a43ab4f0b81b23c2a7adc3951eb5) (ReplayFast.packedGroup 6 0x10640bb872d104301142bb889d114e373445c481b8ae617142548c110e9a1be43a4874f19be155c2f68ff509aa182421e83010e12165460887490e9e1d3437c85c50952337c69e864f04823c1c03f8c7e82ef12a42ab87490b8a1d3c66f84d506023e843a686f90e121c5c3a58045182209042f288eb0bda15cc6458d3d0c12165c2ca8177087a01fc78347838bda11b46a347818bda3a82206c4190f4e155c72b846d0e9e1d3466f86ef0df23e84410860f02861694134905d08191d561b490ca8e97214c3a547499822141c254470386d21cec32f87551b051796022889108031614843414f8a0e15e410b8c7e808b16cc20084870f4e340c0a785e5008a0afc6d88874861f11a460287c4808b179402284a90aae10042d984870f4e340c2e2830f0e0630142348c990f991c0e18785e5080216cc24387a71a06123c24688d31036235a187c5e5080216cc24387a71a06123c3e285e5080216cc24387a71a0612342ef830f0f8d17966088045118a12a2280cdb110ee1ef20a7cc11008a12a4462814f06de10042d984870f4e340c24787c4829f304402284a9080216cc24387a71a0617ac22f84691b061d1c5f5902d106230442f58045095210042d9845f08d2360c3a38beb205a1d3c66f848f091a177c69887810f060c3c3c340458802123c60884a90bc621e46a8814f06de01143a4822185820afc421414f91920afc3a44045880216cc22f8d67090e1e9c2d7858f1afa163c2d985df1ace0c3c6a88879182212a418b80451d8a0f3c0a787bd057e39d20a7cd310e061402022c5e3080216cc24387a71a061794022856f1ace35746a884670b6216bc6e9803d00ba03f40528429088a00b4110814f217501162ef85b31ace0c3c2c78c111aa2119c25485e30b8a16c42d7804501fa0294214842d085e0c5c42488b69acf10042468d538bc622926a8c4a910f230443a485e3058236c441f4879880216cc24387a71a06178c447487790f20c3c43b45018a021c7a187cde11d2235e4824830e9037304425485010bd617142d985af10351cde18190231ace1cda424c5eb1091314e2808d50919b193c13548c59fb6214e66d9022909314046a9871e9037380c64b83170eb6109437c8d6e8c9f142c0c08fa08b572f4c25b8b3e8a6711ac3e8441988721e9a200c5330832193c6088c530f4e12a42f185c5080216ac6d8881a8b5740ec6084401a076141c86884011c121d743ad84330b56337c37788cd1cfe3e5c462481b8832304462987a70952178c42482a90eba106460884a90bc617142c0870919be153c2838e090b2e085c26b8269042a206c0a1825d03b23f540d48d8890931d6c37c875d19be141c7ed872d10923e5c429453389523044299903a8833304425485c50832155c2f5850119761d743ad875919be1be432f8ff51b05106660885eb0c9e12a42d984190e9a1d6c6c1864b08d215fc2c08c0521a9106660884a908321d6432f85331b0520ee7cb87a088331be460885eb0c9e16bc32585710afe160441d841921aa35c443c8db11069435643b8db1106520ee3de8db110750c9e19383c2a1a716cc2d784248c9f178c3d782bf182217142f584a90aae373c299864e9b13362479150cf85821df2629cc53182217ac25485c521a6433c2ab8dcf058236c43be50d18bd6434481d50d388da433a868c75b0df23a2a629cc530eb2197c25490cd219f178c3d74c53982217ac65d864b0c9e3aa42948571057e30442d790cf18a61d3472b50cf8bc621fa629c7bd0df2106441084fd18a537762438ddca19b155c72b50cb88e60e72864c08b1c2d381e328864f0a62381a205c46b07ea102a863c75d1bb9102e218840aa18b11ec5e850c38a3a2f82641c54f08e20c0c6419022a18315d43284c118bbe1eb237ec3d51cae1bf460850bf8b5e1cca85ec09307d9320e6418fe0a1770ac40ec50b988e21f3a81ac4ff0e95357e1948d5ea05b160481a4d718b8a16cc6b84deb86d2119a119c4390e9a1d1c37786f918460a1c2d585a704661034410902d0c1912a62f287a8894f12a425380dd00fa3c1a6bbc2c51bd635da85bc2a90529195e16282a91b3d16362c68656a16b17b42a885031d4914ce3ae875b19be1be42994e098bd6382481d484f8aee15e442750b39a061e8247dc50309fe23ea299c5eb0a6542c681d83d707dd42be2c583c2a15b15d424685f30c9542ae1e190a986a60cca853c03d01f939662ba8e5919591c062478700a14b292c0838ad8a14711fc2f98caca14317ac325509f8d4e408a84ec32307892fc61b48bf098a7427443b41f598a6063409e81f502d542766f08878a1370fdc68741d183a23dea84cc45b0b85425e06580c50bf6392a84ac5db0c7d424e5bf8a6f080e2dea848cb2b166e101c533508f81d602d26c5c1af1b1531ce6398ebd09ed33ae2648cea9cd70ac47354d9b8baa366a811c5d120451d2e2ea874a91cb15444724ddf8ab6377a716c3611c59422e138908aa0eb088c83a4d0187a630a21e8c55907a132a623a908f0c7e32a42d78d00a11f14dc29d8cc5998a195258bc54108bd1c860d18b170e411d860d18760a11b0da42b484771951422e0cb825ca11316cc681482b853e20aa7fec0291ff9421e2d78654a10b064c1755083856632aa6a3cd471b054206283871a87a30c0c1e8507f8e9e1b741e84a7f8806)))) (q (q (ReplayFast.packedGroup 6 0x3c040da8f7a802f01f44a484cf193213246fd894b12ea1c644aa8137006a005c03586950d1925260378949122934f61dd8d3c929325247ba8c8a929300d42a285bd1292119269ec4cb099a3d8a698c20100c134061af8d0099df0bbc18d4c9980f6259a50bc07b025924ae2db85b11255229e0428a1689ab229c26a49878bae40da345c12d0d16087a4bac07d130d23d626484cf1b42055a43bc8771335232e4ba8ee712ea3264677485191e6214447a886b1196153c8134d158cee0122677ccef1dc9340626484cb196925e64cd8877131524be07980c29257188446d4927925e24ac2088413124d24ae4bc8417125533de0728de899d3029476c4ce1812233260798132996702240994c998992133479e4c8b8a8a16f422f4c5d805202da44ec3531139314e1ca847a982714e42d8863e9823132c266853097fb020c0994bf19b423bb238cc18d03fa1c62593c03300ee012250bc2011a95257601a8eba92b700d462e49378b2e31f421e48538b6e132426585b110a6187a475c4cb099e06340b748d1899e133401e809f002920ae475880690232044468882b10e5139e49e893709ce251248dc91b1335253626584cf1d811bd620a86f49233253420389189237256c273897e91df095477048bd933625d42698950911f223c4b0485d917a2174475c2a1110123a626484cb1a7d236e26584c90a39234e3bc88cd8f860a8c40348619bbe40cc73b481190220a94151886091933ba449148b98da60c6a453c5b70b62188244ec4cb099a10841994891832e3ca41b08dc4911f246c203895c910b25444b381bd121121fe4a88969048e248a43cc4c909960094011852090ef164c4b3485583260552429c62106c232d2424c0a519c121161b0852090873c84410c35d07e1206e40085031009205e53d8a6f03d627ba3c1c35d19911d2e58289c1037a2c4a3a4cb3b17a212745ee44a596762f5c2528bd08e6f14dc7be46e5894612845e7451f8a3e1b9439547038aba171c2818e971a291af652283b1179119962e390b48caf2f4c5e583ad1495155e1b7855689130d8c24446558afe4282329c35306ba0f0a327c08701062b82319c2ad1955183e2b3814d1f2917962dd8faa8bc715b464945df8822105456c42e1a0da0b822d3c235216d0f4623583d08b4b160424045a1833208b22afc55f1d0906ce0308d4b0365167e0808a388aaf162c1e6453186a20cca291c5f3091a194a285c5b90ca91406262902889ab132c2648522895332cc09644a7a046336c6cd44818d7a12042d08bfc890331d42cf86bc887b15443194433898a15641b18534881b15447c94401808a00740b5818f04bd0c660cb8154861f01146094301806e0052119c2b520ad053e7098d6d1f1a18ca094c04519ed03b6022825f01da0992022c233025201142d983011a0630443d384a90bc617142d78241029e1ccc3ef414f8902053a180c30f0a620c02187c40100890c066088129086617bc2548e67182204a421985e30b8a16cc46b88db061e42d2119c4a9182204a421982330482171418087a70e6e0c6402285b31a0610043e6430188fa053a119c5c5095230440948433063216cc18087a71f1e340c11943018952304409484330bde3a0a119c5e30bca23a20a7c4330aae4334236874f0e9a1d4466f86f90cc20c043968fb90a16129a094c4a9182210343d38129219a1d3c38487830aae177c2d9814f087a1ef48408876829f135415d84a9182210343d381290f0643340a784d50482171411980f717e223142804129982210343d384a90bc609042e285a50252226a2d2c14f1a120112206c14f09aa011425485e30b6616bc6bb85a5182212a446285b32165053e6a984d5182212a42e285070b4e1e9c206846d0562053c40b45a7982212a46a988c5211222122d2c5790a9e3424262887f113618b40d18d032042223c23483031a0114062f2888a89ab135402285e30b5e30d441f44d58952304446285070a9e13542d287a70a0243322d2c0450b6616bc61a8d03106113562548c11118a01142d285b30b5e1ccc61a84d48b4b304425480450b5e1e9c3c18f610e66329c44944d59a062112119c1a308da08ca180c3010a121352094c4850872141c094457d942e2c9a298d0bf0089140663e871a895b35cc86143b7898a15641db8ce8863317bc18c857d18a510f632b804482ef18b433240458bc601140bb88068253153c38d83d50e521cbc37b86f90cc2135426b860f095a0c040c0812902563c1a0bbc749008a304425485b30aae05dc72b8d830f4e3fdc7cb87eb0e061cb20bbcc110c9e169c40d817709521d242e2874d0df21cb43a38c23087a14c42bb8579104210343a5829d0b4a177c02285b317e6410407b8855050a14023a5c577008a22722d2c045114d10f6608874f0e121d242548557087a1c6c3d381770e9a1be439680451f2e229a21ecc110c9e16940bb87490e9a1be439686ef0e9e1c2466f84a904821714424843d0aae165c2ca807f1f4205fc26a83010e9619ac37583dd0872210c307443d887a3fb43074849808a16cc234846d0f4e3e5c60288ee9087155c2cb859500fe3e840bf884909a9193e25485570e9217143a78cdf09aa30443a686f90e1209047fa86090c1610f44218c7f0b2a01fc2ab85950c9e21267a286b91199210e3a485c5103630443a686f90c12) (q (ReplayFast.packedGroup 6 0xbc41898ffb0849333e764892c998f03847834cbf816209a41304ca386be0fca64cc2171f7d10ae1628db9085532262fb8620990f02341f64c53806e03f260fc72b1912321260ac08b0459304622185fb1d252fde30d82ea97e3122c5254b2780ee05e466a8b268d233c0412486910cfe02ca5b0c179048a1a025a2c179030a2d8218dc33b063519e6025867904dd28764e581bd169527ee2de85b90b663b0a4f8cc150c81264e1ae8cbe932333fc08f810d1559250604f8940924b03cc49245e58b8217924c3c55b130d242e1e9890a882b068420a498d81ca04ca4c2c5cb1b7914ce2368532929717244a540b381a202ca4c0c09b12c9247e043891e92eb0cec6774903846a240a4b7c0851a61213e2ba884e92d701146cb4963808a361212fc04504bd0996022826484c3011413045e7808a179a0f9c5fd03e525862f68ca292bf150482a495d80263eba071c04501c51586315856092b7011473649578582418a4aac5eb1f35252e2f58f9c9293154c7f0494386c2066c66640b3813202ca4a0c0eb016a36c407e493f839a3dea0ddc1bb18661eec3c58145169e056c0ca893d83260b8a0ddcb9518663ae40ac8b4f1f4a06ec5bc8f7b183d24e649c8b21167e049450f493992722ecc0868a4a927304440878a3c92670a943ce492f8cbe1afc1188e5f0a5a0a02356c10113f50be60bc86ad05f124b61ef8d23078a3e0c718492b9cc21a9c8514263808a098a494c6e90e5d249664f845692430d0c03e80dd0cd1247e1dd806283a73e1c02981d30071247631e8cf2923300940118524922716e430e8f65033a35ea12bc0ef04ad24468028e5a921f17bc21a8e8a921b15dc38486e707a63592485c3630aee0eca483c2231baa082c63086aa838715540cf82170385240e02282af04bd24062b681ab009e0772463c3d707a6231a47fcb811f8a276a47ac1af041923ce0168cc70336187a478c093185e331c30f48eb8b123ef475e8fba91bb37d47e282e691a314dc2a181e0916335cc29048a3949a2ed40f68b7090a3154481346af9cee051461186ae8e232dd44e481c11689092e2eb824a8dfb0c0c5df46fb8bb630822d2c2a1057a068c2d2469b995a1a9c3794639860611c431c46958aea165a31cc63919b62fe22e7c5cf1a2d1a362838dde8cab277c5e3837f17a9188e5fb86fb0ca91566241865489cf131466744d58236044c554447d943a045c4f844178aa211f437e4331866210b220acddf053e1a6a18dc2ef003e1b5c70d831a88070aac07e42f1869e0bc217cc1e9043d095e6fc804504b107566f087bc826f156473e40c39bd611ea057c5450b7a100c05780c3096a117a061c137015e030c7c3806b00a214fc7ad40c3880601ac66482570e26030c0578403026e16dc2df84c9099e16c47778c1103aa3d3c4c682f91bf6340412f86231dea22c217cc40303aa030c03585390a8e076c2df85b1006a098447a41d5815e095c0618403026e07547778c110a8a028c5f88c9f1b42135434a42578e2602bc6298136818702bc201813701861c4c64584b518a5030e05781371f0e0e546098137015e3e1c1ca8f110806030c16f8f4f12c601c448940c3826e02bc7c38f1108060f94388891500e2259a057c403026e01ac05784e711960bf429c8f2b0eaa4142057c13700d615142de80af1c2e119a057c8cb05fa14e43aa840300d604cc06188eb026e095c201806b0a7e151c01380af12ba0b5c109822c815f03cc01485bf0b62133c2648dfb04c616dc2de84cb0e26013c64380af01f224bc17c8223124e214c495899310a1030e201813700d616dc29f85450b7e132c2d88417082a38543468133193e03cc06182f907851a3646582fd0a721d5212bc1370806095c346809f111f15142de84668d1b03ac2df84c9099e16c420a80b9082e37ec16e825e84af100c09b8257082a139e16f84179dee2434039895e84af095c201813700d6151c00482db05be310220ac4cf099a371a09bc909026e105c20a8077002e24e4035803500ee232c17e888e882b1a3420b8eef1822005c2658d01114623ac16f8925127e139c49e84150fc9228e34684170b6e34042d886231dde30444c98927114522c646584c91232101c20c8921123a134c4794695919616c42db86230992132c48c88b112ae1a544c848b19196101c20c891d11451a3634689088d2b134c4584417826e01ac6648403802e251a09bc90900ee01b403c801711960bf42a28539099604dc201868d096e30442588925121624e449e89411286340438c84170706139c1d288dc8d1b01e44c54403931616dc2de84b7121634f421641378b6e16f4214890900ee01b400b88cb026e1a3446888f10d2a249425a8403125923c646584cb127e24444b084b51a021c64493898d12ae0e0c46e48d191960bf42a28539074a12d44a3469580ee01b400b88cb0992132c34a890b127224f46808719082a139c46e830311e11a5646584b50806265a346c137121201b403c853f0a8a24a44878985078601ac08b8d25126504de484806d00f2232c6088929121e26044c2811712662344203891e806b03ac099401780ea005c01a89010216241a01ac075002e01bc47f884900ea005c4818105120d005e64c807d00d625244ba895b006a1c644b58955002e04dc4998d31020625ba09bc4cf099237ec4a58edb123e) (ReplayFast.packedGroup 6 0x9dc11f805b030602d40e084ff04fe36cc13e8227198109fe14f878884fb176c68586fb186636cc1138bbb1ff618742fc877283831bec5ad8bd513be07046d9822787ae206205ac7070df6176c320853705723e6411f827700b6211c113822504fa18b410a887b1a1623742a68c33079e354471d835d06ae13a42fc80b516b6277c5e3859d03821c946d9877306f63d7a05ac18304fe13fc05a89d116a607043b940b589a602d20c1c771053e1e5205acb5715d602d42038a6c81bf0704269877080b708fc383887b0572176c68586fb11ba2d2c4e58ba3030615ec71d83e911020d741a8835706720ea40f28625173a2e645cb82df163a01d406f8e27003e19ec36b805b1e2a28d40fe8b648af708fc5d182b90bb6342c37d88dd139621ec5a5870718662e6c3098b971ff618742bd85f9115613fc454461386fe134c444457b8bb61904321862505be247211fc27704f61c1c2ed86410a6e0ae47cc8c331a161bec0cd823f1c7614842fc8cdb19ae3354712884719e620c211fc2b9047e184c64f82e4847f0ae4383835b06be0d8427e82770bb6190429c864319aa0b7c404823f0b82426413f887b0572176c68586fb11ba15ec4dc8af915fa07041bf8db2847f1c1c15c85db0c8214e40148f1f0df6066c13b887b1a1623742e1823f0016003c348480984ee09ec38382150572176c68586fb11ba33cc5cd89cb172e0dfc40446918bb6190413b827b0a7603f4233423f8a2a09ec11f816f014e02ac2bd885704fe1a444dc485786b60d8480546d5a0122e72348c27f03822bb452e8691153115ee5a5827f15d509de38382b90bb6190429e853b10ae09dc75c82930b76170411e8cdb0daa0d541ad82fb0af51b5675c861d19ce15ee759801489d3328c4c9861c84ef1c1c15c8857044e08942ed887b1a161bec46e8c3310ca09dc61884e91946264c1ab861d0bf21ef42bd8edf16b515ee61986d513a215ec4ef46d598661d9c0e08b97174615ee26987ba89d321ec15c85db1a161bec46e84e913aa2d545cd81c10ecd13a63838857044e176c32088651862342c29b853b115e194c2ed86410a6e0ae47cc8707042a219442b82271862221c2a68c330c3a1f0c2f485f90f7a15ec3dd88c1062e13fc36a84e89183176c32085370a760f0a443c5db0c8214ec29b83550785219638382b910ae089461982e519aa17e44328625193e32d2432cc9f1999215e37d85db1a160ae4383888110f6190429b8f990a7a30cc42b82930b76219413a8d8290cb1bec2ed8d0b1866190429b82b91f3221ec383888110ae21f443287a890fb1bec3b248658df61c1c11682b91d7205ac0428d6510f621940a28a21168607b43be48579062215c409887d028a2d541eb87b29097009442548819d6238ec425c02b04591c1e2ed82b90c860b8c17382770e0e3ac425a81328e0f176c32184750bb6190415c86fb1a1614dc7cc887b05ce0b8c13b88870e0e359429c90970a7604cc0418ecf110222fc160884a917f292c08f8ad88e0f0ae429b8c33195604cc0418ecf1d8a1c1c5aa88af918e23041ea88be910f176c3218475110d222e5778afd0b262c0a443c2b905c60b9c2ed8641110e3b3c0419050910f0ae42ed86fb0c8214dc7cc884716ea0ae42ed8d0b0df6237443d86410a6e3e6440e8847143922061e483cd1d6240e2423c8470f1121ee15c8c330df621ec0ad8275127921ee61986fb057209cc17182e503260554007813b1c82098243ac49d09362f3a432c2c11059211e14f881d970e2072418c8af10f60af441b48099866176c6858db310ca230420a88de8e0f1c1c3bfc2bb05822202383c82d1012051441c44f982e231442fc8515131e13d20aec77f0eb2057437d86bf1cee1da20aec77f0eba05741178db310ea337c2ed82ad1a76190461988310a6e22246b38d771115057637d881502ba1ecc3bf875d19be0ab4619888b1aee22220aec15d0bf2176c2b1851109f105762aa85f90efe1d7412086fb0bb605744618d65055a15d432081bb0a6e0b0c4238217033e07ba0aec5f90efe1d743518cdf17d6090437d85db028a156c6ef829d09fa190466e853704ea13dc0ad815d0e0e21d441882c3169d1dfe443877f0e861f4a6dcc4ff10c131ce09d84e48ab7156c69b4c6f8bf231ca443cb490f911dfe44388831b6636e46de87d307aa15dc61c8c6f0efd31ce2888c7298df155473b86c30e1231ba6dccdb91b7a359443a4dbd890643026dcc8bf169235926d9c6fb0ed136661bf878c9b2f0044009823e9b1300ac01384509b0b081c678854a970f0af44044b49890e430253acb49170e091c53a4d83855a33526bec23702a935e61fb901c84b3061466940ed81da0114013819504b209826bbc4ff1bbd35c60aa8271210926be4d78107134135be2e486f70df2135c305814304d2097a6b6cd6d02d5335666a82e29acf17e466f86a31bbe36cc6b38d6d831e064430f4d6782ba05ac38382b91d71359665787b09abb15a42b589cb1f0e2e6a6a9c46b216135460148d98833b065c0ce82629a8f0bd41884d3f833206540ec4d3d84be08dc0b54d31813225921bcc5530e120de438e46238906188a497c2a1125d348e26485dd0b85345e171819304bd34060d782c3041d33fe2fc851119df177430f4cdb844e30c466ac5db19ba18844a182e4862727340e08b4c85e3))) (q (ReplayFast.packedGroup 6 0x22c40138ca908a10fd66e4831287132954530810713d50c4e0ae87a5062613a426f86fb00b60ab423c879f046218b42ec83f5082a0e242fc84d8882b17cc3b787712146139c3ad4389862617cc1fa84e900b60ab426f879f0bb20a742ed855507121ea2189c4e90df6016c156815d0306137c23c879f0bb2176c3bc87eb0ff615541fa8535100217e43108cdd1a920c4c22884fd057203cc20a821505d114d626282310c5a17d47e38d7689d31ec40ae87a5030633fc26f805b055a11e43cf82310bb20fd426cc62d09b233943d544d98eb6428c3d3447980b60ab43cf85db08f2137c2ec818302ba1bec316823109b21de43b6876907ea17cc27487730bf233fc66e877109fa410a274c5f307ea131c2d6870508ea356481a877089b311d43d88d5909be176c23c815d09b21f8c3e381451b361c146118734871308c4316838889b317cc1fa8d5909be08c431685db08f217643d487a1098a051426c44df80b60acc3c444d38862428c23f83ee83071bec3b2840b0aaa016c0c1863d02ba0acc14e86fb09be18b42ed87b10f4a1e241fa85f30bb208c427485f909a61ea41c4c4c5071113a63c482310bb21ec43d283f5034218b43d58ce50d820afc14044df80b60b346e444d38bb614446378c95181e161c682440b80b60ab43cf418380b609a415982ad053a1bec2ed863f1ab215a43d0879f0eca1ea43c483030462060a1c4c5ad1a6d0dee40e8812850b04fc0b740bf817e2b8c07f81071411093606c80dd14a1092e2f885f3114107c602d82b306f507163ce878f12ae1dea0ddc085005905de041808505d1057602d82b30f1206ec2488e9d10fa17ec02d829d0bb605740bb8c09038a09341eb828507d207c40a2830316a107c60dd84911d3a176c02d829d10fa05740bb85fb049a0a141f483d708d6092c2aa8c09034218b43ec836307121fec0f88ea30dc60ae481843898aee26245dd8535080e198483942858bf608c40d08bf301ee0a14611855b0f5109362fd8177038a0574118887d034206ec74e805b053a176c3e581450ab6308c14280f717e612441f487c507aa2d52125c17702ba08c40dd8e9d10fa016c14e824b07ae0f543e587c5130e13f427f8de10f99092e2fd8177038a057411881bb09223a7443e805b053a092c3e58145130e13f427f8cdd0f9a23bc6f083e914d5092e0ae82310bb221f402d829d049605141268d9a849705dc3d441f1987234243c28dab0fb1071602d82b30df6056c73d827519b905760dd8e9d10fa17ec02d82b3055a0a7437d85db0f6607140ae87ba838b17ec2ed81450606366c465870d0e1e1bdc72d86df0d661ca411783d104961ed41348d0919ba1f0c27e8e788377016c15681bb0f7217ec02d85db038906ee2fd805b0bb606ec0e2c4430c420b6c23a84bc8377016c159879310fa3a742fd805b05660ab414e86fb0bb60fdc0e28563037507163e48231034217ec2ed87ed181205142ad83031846060c142826901ee33745f98e7b07d208fc5a841bb89be0554691415d8992158c26f815c8323064401641778bf6016c15982ad0df6176c264856309be344c0aece5b02ab365c7d3830d18e5016e37d87650bb6190c23a805b0c8215340f881bb02aa05743dc8861062617e43f7415d83e205540a2805b0bb6190c23a8d0b02ba05dc73b86c319be366a0bbc05b03e206ec0aa85db0c8611d4685815d02ee05142eb86410a6e0c0c6cd87c30e1a329c378840b0f6d05de0a285db0c8215340bb8d9b0e0a1c345f586df2146325c1e887b70f7a41043da41779cee0c4c36285e90ebe31da0aac5db02aa342c3c681bb03e213142ed864308ea055402d86410a9a11a46198d0b0f161e4c2ea83030c5a06841eb81c507122fac269879d187217dc3bd873302ee1e3a269c3d70aea428c6148c970f221e3c8208796838b2e5c7ff8b9a8377071410b827b02aa016c37d905b037507162ed864308ea055402d8d0b038a0dee0ae878c838b176c37d864102aa07c42a6805b1aca134c3c481450c5609ec262857507ae06ec2cd82c30e521c9c3be86f70d32067c5fc8bef06f60712269c5db0c8611d43d341f18bb6190c23a8c330fda07c46b285db0c8630cc02d81550c82342c2a6847509a6216c2ba815d07ae166c3928beb1691134e2ed86410c8611d40f8821509d2134c1618ca105ce3b3c7a8805d193e30c2274c21503e20b8c16184d3842e1df20f8c5db0c8611d40aa805b1866342c32081f10aea134c3ca815d18661eec2a68c33053e06843268b9b1aba0dec7ff8b9689a7176c321847502aa30cc68584d310ce0f5c43644d38bb6190c23a805b1866342c0ae83d70fd907c60aa8c330f2a30cc0f8878518721fea0f8cc330f76085c0cf805b186639dc36187fb0d4617dc39981f100b21f62254c15b1cf609d4312431384620a7c357427f8af215dc2b9884c84fb0f8c1f0802c816b29e45c98b4d062602d213bce3d17a508fe3e483d30fad089e254826e82ab09cc2ed86410a7230cc32186fb0382089c13081551b86189418c81970a42003c62e42278b7608dc18c8cdc82ab0704782825701de003c2fd81551ae200ac2598450838309cc737825d04ae36ea02dc5db0c8214e443d805b04e639bc12e82570c41060e12586b117f1016e2ed864308ea016a05ac2490ec5016e43d82b90bb6342c37d88dd1866) (q (ReplayFast.packedGroup 6 0xffc6ba80c9058a0b3c16682b703ba1c440da8c610a6a1ab403383830d9a193c59189bd164e2c2a1c1c7110b5a0e0c5788af9030a209a50cc989105334842a08462901f3bac016480b8f7a203c4058f93105120561be84e91029283e4fa8b1c941315947fc49b386b20e9a4d2c9b3020e2692503c6991681281649e86991032164c4f54a019a463f024bbc8cb19a6209c19d8976918701bc03a89a88acf159c46149fd947e041c56749f995861f224f4c2ab056234e23e4c9e906fa14cc3e449f7847600524f9c037051a03f211fc23f13d71d7c59a49e9847e2f424f1c89500b220da4efc5931775276e2c98a4c93ab034406c8ac087fb30341d38ff907fa0d646c645ad965627045898ae910ae16b2357c07b0d5d271e2b681de93772b6c55d859315a126e62c98bb4901314dc83b46b3901226e408086b29373281c07f89f8936f0b1c11649b585d6186c6d386d0935f1f444d5c3d30fbd2686100873e8da324f444580ff0da21ab42c98ada933f06546b4499393262ba455681151641264e4c9899d95ee042454c4993820635824c8c99114dd115e6a8845693232a242c98a8084ab011412a861e931f2f445c0859317bd219656f8865020203fc4fb48f3970229bc2048b7a8a6b11f429a88f2870703fc1c189b50b5a2b3a4c4c05b08f523ce5068107153114d6080853491bf02144794809954a28640898ae08d5b202457740bf91be02fc3568ae2930f145c016493d988a2c4a05cc0b91e3e002402883a4926f02645b048c78b160db402080610a76003432990a9118d247602080610a760034855436b874e00341b58f56850b30fc142826291fb14e42a2839c91f7060c4f98a8c874b14e42a283a491f309846be825c8eab0d643aa48679ee2098242dcaab167a045c573469190b6334c348886685e70d6417948e18056238247bc02500421152477c3610a4a2386013845491bf02fc54a483190420e82386c0f504f112be418870d0aa212bc31b41bb833606ea46ec8030f7e0a843cc48c78b163954857466d81ba19b2461c00b02ad078629c854703c1230655f859a916314ec6d448af8a6e40ba3cbc5070a062382388c7110f2d22ae0748e4c847f08fc1eb83d50f8922a67798ee291430d4c19a45c98a9e17247328e8a910f22b41ea889a90fb14ec7f448718a06141c43848698cea00c2411c5510aaa208a418c8fb11fa23e2349cf390d2620c23c2c78510f91e5e3cb8a5101aa297a431c86907aa218a440c333215d1e1603d878490fb1e1403f8077137921ee27f8507116921d643a80ff020a2b5a43aca9702162bfa436cb33022e2a921b6c3c506a60db2433c33d14811dee3bd8a1890af06140bc8b068e17133438546cd8d9a215a432ca05020e2a42430c13f00290db62c583c9078a0db4199485b80fa0d2c669485795f6042c549482780fa209a426c0ff0212042c57a468b80f61a2a388c0d70e21211e79c801302723d1a418c4cf0b85209e1a18cd2903b207455782491579207612282471561206658988139456041c55d4809962603fc55d47ef932228f45908107159909de43a82768faf14f40d681a51b951f2e06c80db17190d360c4834c8e1b1c343f847b993d2043c53e47b595462c54584809902f61a02387c07d0e1d1e5e06c80d701a22a723cac9af13751e4e3c98bd506822f223c9c34b067a2f323c3c193033209723c2c78500ea01f44e34785937601e458747058e0a283c03689ba8f031e043c2807900e6267a3c2c9bd00da28623c0c07500fa01bc4d246a983061aa23bdcaa502422cca3afca45020e2b42388c0dd01a6294a387c06f14891c3628188f68e0f283c54d812116211c1603a806f13411bee2a885c7126d1bde08b8b82849b035452c421f830a087c06a824c8da32bf459a86cd81fe2b42354c9e314b6041c527421f8d52087a360c34f00591ace0838a928d63141c27f88268d5f01c403b899e8d3b0264060469995b6041c5264691821e041c56b467b821e041c52b464d84120072321c3391e0d0d361a68efc8c7f02341f946138ace17d62ee8c0e8bb70d4c21080e908ad17660798f308baf09c468b45ad86863cba2d0c5390a8a0e822cecb6302f22dca2c6c13918bd15ee1228249168d15c60748f428ac706340b5455b847a17920c1c47d030614d607f810513f9147e4d5899d024226da23ec51f030611f228fca0115160484572438382f2061455a437d8706147c4ed837d13a1147e1bf838117850e0e5dd89d507062f421d7c657075e0eac52144e98e2233ec50e44e780b61eb226fc27305c913662f987a489ab105426a82bf0f61135620a8479057216ec2c6447985761df220ac2350f3d102e04585a087eb140c3c043858aa61c2436e83851a5a16521b3c1a5063b13242b3854a84a3011412843138a92150c662428185de1b3436883050639010e01e8043041d07fe1cc8e1683e3024c1af83ec838f04e40ff835b09ba2c940e383671ce1070e07984508307040426a415d804e414a0aac7730f0e379c3ed405b8bb61bec02d829d055a0acc0ae8183062630e42fb8cdd1a9213f420583f505721054264856319fe344c654873302aa170c6ba8d2109ca15c40a1876103e21e8c23c823105021b0c34e84d90ee6070c3c344d9898e41143b244798f2e1e4428f8792882b176c0ae83130bee060c3108cdd1a92) (ReplayFast.packedGroup 6 0x23bc7928925096634740dd80f30a0903261088d210a82150c29b80470e860fac6e482d1011203cc09984b308960e7406481e3188200b4006851b1f81078e0cb81e2819308440798047011204cc3a183eb1b920b546b983771142347477f80c88423011c6908541011203cc70b81330966118a064c49113221e4c4ea80c9042205d466543af875e1af432b4505808e38544c8898f0192102422a8359178e164c5bd44ef875e1bb403e8073143d0fae1ae84b71c6908461d786ed00e601fc51540678422023425f40479b4e0fac033804709c311cc2274457858a0aac6ce442b8b5e19621f5c0671a3a011c2278457085635cc83580cf20e212444778a0713ca0f9c1f581891186334a22bc0f31e4a26cc22a442b897e0f7c68640679b4e019a1f5c50d0a0a1ff2033c04700ce1ccc2dc83eb02aa30121f5cd73008e347403387330b6e162c1b688f712390dc610888c68377162c792836d0106018400683712155019e02380670376113c248838306fa35cc45088ef0f0203243f78a0707ce0b4c40a89e503121a4211fc4bf047d06ee03380f3011e06ec25981328377019c16b838880cf35cc68e8047089e23dc477806703760fac0aa8a0487d741ac7f884be8377347402388f700ce113c6b988ef11c222840798f25096600b41ac81ba87cf2ab459f8121143d0f6e5158b83024a2de21c4c6590cb616e458b438386ba42f21bec9a11a361cfa17ac6b10ee108de6c2804083e321d442d41c386ba115a0ddc98f132203241be83af0812236446b8503178d060e03b807916f905561ae84b108ad04b604383ec80d7196c2dd8de4808f01ac139804681932b445e981211489011e690853700d6011406486410bee37242a085430e8635cc61c88a10572098412e861f0b8204ec11c819709fa0d84290815109ba07c417d8823025a0bac10a815d0376005402380f7045e09fc20a8761050e1b0c35187170e1205543d185990e560f4c3e3412d9a4217dc03580450c3e03241b082610b82150428f81c2819317dc690853f00d61d0c06481f104e60bd413185c11a0617dc690853f00d61d0c6e48045115603240f88c391ae609cc17a8263046e05cc11c85c103061c44167842b00b60ddc12088a10c0a30ac410895f00ce1e1406180fd005e04b440c89e50ef626945a28678825b1e1438889e5025a0ebc13786b909de0f6c44a42f584a20bd41f540c99b920b3c064426d8aa2154c3e8412d830205ec5a140c980d601141208d730e8622846e48c390bee181402d827308560b4430f8da706c21c440648d35153e0e2456183830922113409685f5012a00b40ba89e5044e09b2096c49107121c44120881913ca061413786b70d1204b42be8a10870711ec47d40c98bee01ac02282730c3e0d846908dc91b4e0b4402d85410e8630e4064849108c6119c2fa85c11aea098c63085350d5a019c1c186cd10da193a064c47b105101ae3a180c91b920b4c1678d2100d607c41ac85410a8614dc61c85f707ce3b4c1c78f9f14ca0fac2ee8eb51ee613821f3c7430192372416982cf058a348403581f10a82150c61c85f71c6211cc6c48c2b045a3ad41f5800d00262a7c5f240c98e86348403581f106b2060c06482eb01ea11442ec83e708e638c22ecc35901ea1a62064c7431a4201ac0f880c90306372416682c500b634842a1853718721d0c2fb82b703ba0fac0068a9f00d214d21f5cfc11c3e33ba0f8c5410a6e20241d084b103e10e26357870483e330ac41040c98bee03a406480110152029c50041838a8214dc0c18c2b0bb220c20c1c4b3096e38c2035cd730e8637242fb81831e2601ac45381f10bea0b5c02d82c5059e0b4c61e83eb13ca1c4423d84910ce627d433d868b071119ee345867b0f72279c0bd88268d1709143c4467393ca284c4d689bf0ef609143c6837f0f690fae1ac8d751ff62b0c2ee870a83e337240358d210a8214dc3a185f7212a0b5c1698f9f1586117c2d9861f03e212fc3e4406b9b92060c7898d730e8622846908c3907d60b1469a806b0bea19cc248844b089a02543c28a9f158609b4345869984ea00b2345c813012a1e1402d85430a6e1c4417589e5056e06140da81dd18c21a1c67c86910d1607a45224687832e00b2136c605127a1c1c591861b0322215c4f2871104d919ce4c4806a8beb12c41f4406b9b92060c7898d730e86228461c82c507d634842a085430a6e17dc7cf8ac31a6a016c22f83ff0b6603f4005802f0bea186c38882eb056e06d40ee819711f61244665806b13ca1a64508812d0d0e19cc02489d9021e269a34cc57d025a1a1c33980490f2a061466989fd0676274a2bec9bf081215f22fac05b057217d430f88e504ea0b3479c81df09d21acc405877109fe1a6247dc3e90f91205606b80d314b11ace5958b3b0812299a2d6c34706822eda1f5cdc90306348429f85430a6e1d0c2fb80f307d616b41b086170386387425982c505a204c47cf80fd03be38840058fa7063220522d6cd210a8237242fb82d50c3e16cc6fb851f8966117a23ec0d701ba29ca0c1cd210a82372450c844b089a20a425984b10b5a119c1ff8d75019226d416987431b922684354847d03061acc43289e511f6147c1228d988b5b016c2d649bd9532042c58045ad943220a425884b31ae6113422584911a4215042a185370e8622846e48c3908ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c70b81ff18863d2401380e90aca13940e585250b5e16cc82f8e44851b018c140804d06c23e2c7eb802701d2149430082f308f60e6c14642f3859a01341408f8b01ea0ba41458361004e149430080e91fae15941fb8369208210b442184ed0742136c7ef42cd809a0a047c580e902a90a361fb863b0c7a0ad412884e4827f04fc6b64281809a185c22a82070bf6013430b8155007a08da128ce5b04a235a212ac05b208d08de70e80fd051a396a026c06304aa0d740268f2108b203a407a88431e82081c1ae83f307260ef411b82e884ab018c12a828101d2108c23d863b1d8d095614082f30cf60134790825505990bce1408423009a176c07490071c8e13d4653837d1e42332449e87a7090e127440d8bd4850301341be89bb1e423324085893c84ab02947a4803708050136224804d1a0e0a04026818706fa112412a82d107b5095612a811b17f6222a177c2db0c3d0a064dd804d030e0df41408289824228aa140c12104ab276c522418788922ff2026c4490bf6111c03182550842061c4c4823f127a38dc1bb838f009a2ca44e08b41167e2cc45958a1f07620a04434404d927a1e0c0ba839707522ca44e08a6716822c4c5988b2b00ee0a0418d867501b22c6402681950e95061e03182550bf6061c2708cdd08f5061e2238063051238dc12a84210bf608fc207837707260e3c182818705de00145c1810f022228ac1798b7885df2f840878111149a0bcc5da40058b5a00120c3c4e108f900160c3807b1c4e199c33486890cea1b4c36782ef13a22f1450b804b090a0012182cbcb021e04445218ba705e70e5c04383bd046d0bbe1778305063d0a2612a844917f60b3212ac0630bf60554144825512790a260aa85fb00c60dac12ac989040e0e4c1cb83bd007a0ee448f828f085a16cc7ef423f84aa37e2031c06307d625e443c88cb05fa23f46098cb7180e385c3e440638512018c11f83611e1d081e10383e6847f018c14482f31e423e2c0748c071eaa316c692823e8cf7022466444579676115c52446798242048c51e4207840e4292232cb59048e2a1a031c2f3131e0a2403180e906fa11642328c9f1279119624b87a686d70df408589ba80c70bcc1448f211992263c49e87a709462b4407f875f111600f4603806285e70a24603884285130a24179861708a90a2614482f30c360ba402d84491e9e04cc0418baf15aa047c52442f387d6263c02d8f4e859b24f4445810506f90a26168805b07d617ec22383f7180e095c16686171ca633d41448f4d05e611941b589f885e7303429a8dd305e50b36166805b07d617ec223898f0c3e26442ee904705163d34188867388120e3232bc5c718fd194e2aa8c988c9f154438d462781a21a722f1c5b904ad07be2bc81ee83e7160c0f944d786ba23c21fec5730e050dae1fe836b09ad17665bc8aef023a2e0a2bec9dd037a2d6228fc28b05d1141616082bf105d13be4dc8baa89c3186422a44658b8638744f942f388ca0bcc3e444d79c3a374407e4457821e2f7222ac449212d0fae6038f5507d1058e0b1820c873735d4799842c81230d7404883f087072a1c1c18b90872f021c41043918a8a14fc1e4438d978e277c5bd4383848e2d621becbd31c5e2e0a1b8ce6909ad04b63cb812c86db31dc63d86948653133426585450a7e42aa108cba917622dda0fbcf2b0bc63c4204ac5370a7a0832028c095101d00e61cb803900a1078e78c832910c1074e72e859a827b23e40ad40ef801604f46204097982e35fc14b4047808e03bc04b87430b1611541b7865282ab05545748aad022e2cfa0ddc0871a9505564de80ff020a2b62096c8e711c5025e0238ebf012e04b462c81d2825b06ec04bc097008e03bc7c28d7311de04b462c8ebf0da104b604b804701de35cc4778f8512f2113c2598f9104ae16e423040c986c23adc28e40bf86ba04b204bcd210a7e17dc12b804680cf09cc17540479b4e02fc0aa84e11ae6011c05f8155072a019c1cd838d03ee3bfc1b688a107320ddc0648dc9059e0b4c162871113ca084429a8c53012e281c0c489eb07ce283c4fe81e31242127433e8965150d084604583610c2e066c65a89b7039a13920f1c9eb0f2613ba0aac0bf008e35cc0f1874302aa0db468e8efe83c7011c033808b1c2e03240e9c37d0a69070e1b08744817f032410881c30bb2070c023806701920df40e98391071602fc04581e2817f02fc354840910c9074e06482110a3d070e108804700ce022c06483830e66162c0e185b703a612fa0e1c7330b6e35cc0e18d1d06e107de68d81f71c710e0e1c1851e840f043c08589fe80cf032402383eb00ce115c6b985051c2a3e0c0408eff0e663c9c10385b71c8a385c47786d08a0b35cc4778a0480cf0fac313864f0afa193c39985b70b16189c1ae804707d603240338d731ba61412327c62706ba011c1f580c900ce35cc4508e1507da208440c88ef0722124450385ad030e0f9c03d881519a5189e1f580c90a3d176628f857d87be113a28fc4bf089d115e1ca815483c7078c22b8f488a0b189c02943eb8e86011c2fb8e151a4214fc6e480c9042214141f58a050c2e3874629829108b633d2282c3950be90fae3a180471c2a032429a42119a4215040238dc9058a118c0f1c0371eb203f2064c0c903770b5c6e4892505ae19642dc865b0a82147a064c0c91ae6) (ReplayFast.packedGroup 6 0x12c42db85b10c3e168400284c909963624422405182da16dc2d8861f02da214c2d084c90996211402880051b1101462d088791dae223c1b08443065211cc23a90051c2e01420eec8df128e2664087891482db1684447816d05b23dd430d825303a3151c29c81dd11960bf4264859e82db223c2d0861b04a6232c17e8545099214e426584cf099a179c00285c92152188c3fa891b12f205b438c81d1078e0e8446a898a8c47232c67189508bcf168430d825301ea232c17e85b70992132c26685b10886112c854832912f2237c1d788bd0fb1172630d825311960bf426488bd0fd916f60f088cb09921722129c8cb05fa16dc2de84c90b62065412986928bb7232c17e8539099e06546e545a18b6216dc31085a111960bf446445d584e637e22e4c9351276241406f89448b4309cc77045218b6216dc310861d0b7a16842124051896212cc2a385bf099214e426588790a4234940ce8051056d16b607d8f6e8b43355c474459f917a22143b8459d89e214720dec9cf169e06f45bc43f19be60a0208cc3f10b39040e08c810d0206283202acdf500aa3f1483682e88afb023c116457b915e07644588c5502ad15ae41e8835086a20da2b3c2d70501152e265836f1bdd145e0449050808325cc0ec826700c2159c02040ef81de05aa126cf43085107b60f68bce817727541264029985a02ec6fc80bd0052145a1f5c8c307d627020f6c59317b5061e0c38b7916be07b4515451787ee109c214860118490e4e2a2839283ef0e9c7e181f7154d107e2d785b30851106e20f841a89e7181c7f943e787ce13cc48c444981b2037453144478892111c01645158a2a261a09cc57b14d2090c53840ef827203ba277c71309dd10fe1a4843e868b0d1417cc07105f113be0d4856b115e22c42a5445181ea1142276c5eb0b8e1a6a272c5dd0a3235321b8c54f06e1083e2c4820e85c308ac17044e180f21bb226dc5070b91134e79d83c4864b161c19285151fdd05962fc851702ca3c62257c1670a2e3ea2252c5c70c11128e1588c6b00cd10ce18184330de22612250d09f1909127e2dd8620893b2e7456284131741125e2ea8136892b17e42c4843d8aa62432208c5510b8e15d421e8ea70e9e1d3438b86f90a061c7c208860888fb41143b8423b8c2a0ba20d8c1b1047605020f5c1eb03da2d7222ac04504c216ec30f40c381861182216c5b30b72187a201c4ef16f10e4e29d854106d23f2a08ac11507262c7a1f9c39715ba048c54543f182f606145af43eb918601b450f43e786aa3c240c8439b91960bf42d04153832a054a010c02900420fc21b3c439086221aa13bc27707cd099e1b381a504cd09de13b839a87cf09dc59b4115872604521edc3c31f020f121dec20105950ec61d881030b3d0ec657a810d14150e4e1c9899c87372cfc24c8b34872f045c08e8aa082332ba450f811916410e4e08180ff15910dee5d9810915b10dae51c8ac9020e2c7a1b2cc9104c10a7e1b2829f054a207a1b2c86f10be0a8c406429f904a0a7c467434d88122a0a01cc08d00723e1a1a3c4d504c10456572811515510c7e3e0879b053e1dda18dc2bf0f3d0b063be82c10f610bd62a885550eed0bce40389330ef108863c4882b04420a843bf882e85df03841a642cd8496373a146cdbb0b76302a12ac2a30ec9094615182a50f1508fe1eb846b09a508de23584390c45087e10f84a4840b081411b41a7834e005211bcb3b17ae126c5ee421f8dca2cdc24f8b34840b081459f84a117b108162498497166d072e04383f082b327fc0f48ab68193232c1a3833b12f902be3bc879d0fa618e43fd40638016412a002c00500c6132426582d910a60322031c159015e018c00282b500b6087c603863d0b1e0dbc0fc8ec482b3018c00282dd039605643d341cb815e016c7908005056a087c31e81cb19da07e20bbc2050e7d02be0579019000a02bc03181cb05b20b3c0bb836517e63de401e82250b1e07e41e18565083e3d0c11b84490bcd087e425815d08b1072e00282cf05ba24e2057c005015e32e482341598e92056459a849717a5056624a84a3167d02be00282cf05ba1fbc0748bfb208d02462a88f670c69018e031800506ba3b4c16e8c071c763b4c1b28393040e0ef47b540639c5600141ae8bf31da5013608d8a14800b01340028713015e25e41ae80631c6e132426584cf00b60acc0ac899b110a0bd2002c063009a16dc057897906ba072c43b84c9099616c4234829d085e411c002899b012212bc1778946812324c40858998800b25e41ae8e371dce14fc2a2840f113a212472a83cd06ee02444b3899b128e248c4bf80d70009072e11f8ef8819322a467540af809a3b9c2d88539099603243028ed706c221e40c884c90a7e22440168e2d0b6e151c2df805b039631640ce8ca712220adc66481b503ba0ba467480af059607944b3896910fe087a0e5c04d1dce16c429c84cb04aa03220c3ccd103ce07ac512404d80c6072c02680f31f160a342fd861700b60b4423d8659030e0fdc1b48e5b1c3a37446648da1196608dc54f800b059a094484b85e51e7e082c1ed82f306f615f4182c123024a27fa179cacd0cf22eca166c56d1202387c6d2428d809a072c07982551f150a060898281022a04644ff4281941a047c54c4113947a2b340898af68397018c0268281059a0a341b08f211f16)) (q (ReplayFast.packedGroup 6 0x1134069844301be039e02387b081bf1744221804708d215d4379874717d61e942f982c118e9034e1618d1f05360b9c11d82e90c32084a033cbb31642042c566405d815e037c6b985f9089a112c221846901ce0ae41608d1f01a6162403382e91996375430d805d09ea003419740e78c5e039c08a885d119a128c3bc411589b2045463b41d18a0a1dfc42040df815e110c02380af089a112c06f8d1f088611a416582c101ce074414e84de81bf11cc06f41d18c5e039c42e857503a2045635381f680cf18bc03384670572039e08a87b081bf02bc221800d2152077422184b1008e369c25082cd06de0f141d283c3093e0b2c29b854303be08ec174861901ce037a250c2b905d2186c49e811106f90b3623485d10aa21ec41fc82cc81cf039c26741dd815e110c023862f015e119c221800d215212c416583a503b9119e17382e904e60ada033c29d00ce09420eec0af088612c40ee83f906f9077615c80af088618bc27e83f903ba1ec21fcc24b0f610c9e64d8327002907561fd83511ec631941fc40cb89fa140c0ea40af88ea119c05784c102aa3f34239901f1ffa032a233c4c108ce11cc2df4467898202bc1f083e308373f347938d091ae634741628d4b001a0ccc2ab439ba0221c92057c0af0f5d094e6a58206801b2a7c00641c58fce1f3c25087dc815f11cc2d084c108d202bc0fb874717d607147fe87b10aea0dcc63a82b9063616c414d41c58aa20fdc1e78e9108360fdc6018e9103ee1d1c5f5874f0e120f3c2ba82530b3616f418d82151a8a147a057c5a1098211a46e08c1106a2382c1fb85c31ffa0fb464390bd0046021c2a884d317f603142e285dd08ce003c31881570e8e071443e8beb015e1c041cd87c48b87382c1fb8e910b6e300a2dfcffd0b6116f621383bb040d16de0528bfb1a861d5a2d8c54717f6081a2d0c4690f6207dc2cfc74717d6152e85687a48a8f021c692451f8a3e0baa20dc7d3100a0ff44004017802e106a01cc0170071151600b8e4c8a7f005c6bc41c7802e071a076c01701d9070600b81c08a73005c6c54521802e407227cc0170bc5095e00b825689af005c72d44d3802e425a267c0172131133600b89628773005c1dc41f9802e07e2265c0171c390f0600b83c0849f005c12744c9802e3122257c0171c95127e00b8dd288a3005c7284449802e393a205c01719e90fce00b85c2878f154483c43b186c625241e986d90dc20ed21b9c5eb0f590036006801306e62f921d2c36f1fb10e86154896a87371f643c786390ed50946128876705421d8a1cbd09f1d510e5622987ee872317b4194435d89fe22ca194c57320790b665f590ac84cb0dbc35d41158c6a1d1c5f584d918ed037e08a80df07e6213454742539da2325c45a410398fa3f42026c10304a609940268adc84cb04140878a0284a70ec458f41db8e6e076a125c48f091a1f52109c01708b637420fbc5d10de5078e15f87c083bb15d40ee865083c316d424f41dd83ba1f143e38c1f0f9907762a9875d0eb21c2432f8595204626aa0edc54b09a507461258c74838b0ae4081419987be07da0bec4391aa5039e05589e881c7416407140bb84d202ea06fc105072d035e070844881a7162425740c9831e13e205cc5b3122502362dd81e280a31ef43b982a30ffd005e00b8ee511b6005e02880170b42022e25b8ce080a3322c02880170966022c07985b70b62187c43c81328117005c16f859e80a316c42db8621002e0b7c2a280170b6e16c430e88e91aae14fc1e18d210a4201442a385bf099214e4265827305aa25347788293041a039c0ed8df10582249c0e287e30fca1edc6dc876c802f023442985a10baa0b6404684c9099e01442df801704ca37ec29c85b10b4203d446582fd0b6e151404584d70741022e02885b10a72190423d85a1011a16c407a85b70896077200bc5390b4202340cc80f511960bf42a280c9002e3abc47e835d0059005e0468e1100a2168430d80171f8a034a00bc08d1c2201442d0819901ea0784045801706ba1e0c66c8206802f1684046819900a238440f0808b0c362534111817d128e02e400b80f51e861244225897719b2035a064c08d0b4203d42db85b10192037c26b808d0332232c17e85450a723abc29f8547073608b44a682d31e22084a06fc5a10c3614e4028808d1c2216c432088cb05fa16fc26482d31bb625b445e8f1681a7232c264896d1336242406f89508193014429c85b10b42190406484b108f50326064808d1c22014429c85b10b42190430d894d05a605f40e885bd08f6005c2d0861b11960bf44a784cb099a124422190a912ee094c0698da7122d074629f85471bda084c20540c9811a014470881e12192223a05cc0b91dfe0e4205cc98b10c625b4491824912a1023602882eb04e6168407a832911960bf40e888fd074a023402885390b6e151c77881db017216840e8832911960bf447e83a506ba03242288e348193168430d894d12a6132c2668491088642a4064894704a6248a0e8c05105d601442a3853906520f1c1ca81df0b42186c0e8459f8c3625e2228cc0708a10ca664583290b4216dc2d8861f078e0d7429c80510a8e12c431f81df03a3176c0e843c792f20ca60288bf70b41035e06b80d3122d0b6646589970812248a129c01702db035c6694051991616840288c59111d01460b685a100a2) (q (ReplayFast.packedGroup 6 0x35cc3d890230e8e2fac22187ad0bd63aa21e6c3cd07df110c3d643cd8f563e5c28185ed079a1e7c2e5842f0c121d0438483ef0826154c7e887af059a426c3f044138fa20b343e943ef8a06172c21782bf04fd0f363d5842f0cca11c441d43bf8b9a17ac2af43b79f623c4c1ff8c02876b0b0c6d88223120e127c0604199999e0662194c5730a060ca474c859482571554095439f9d2e3c321b3c2d51ec9074e2ba81d286bb2f642ef8bca869f0fbc32543318a06228a144c55d20fe395a07ec64f1252242a055c0ab13ee03f213fc5eb1d0e3b4213bca331b21099e0228f7107e5096e27f849684b30ac46db8d911a5e09c45fa421f88c611842a0850a840b123c2bf8059094101a61d4806912ad07d61b38bd683e71b0c3ae8e0683e30dfc27041ef81ba01ec12c419f96322bc40828b90824f06140c48596812302442118da6814b039404cc971018a08e4130405f869203843374033814a2c4c0198abb033e0294589803315762e0c0908a2b00be29bc04c812316f20b545b98ead0412046416881270d01070e2fd862117da1c8a093c24516e900ce0728f5315de00cc5c1811b17fa28aa060c1d9115e22c4133404b813a3902019c1f1024e2dfc0608abb006638ac5774033809600cc0c1c0f718b5049e0608abb038600cc2028b80806700cc5bf84b303e100ce21780af0066103c025c0c11be62aea019c0c1157610bc05780e517f610bc05784b503e607bc57789c90066060c5be842f092229bc06d85d905a20b545ba8b73130219fc34186770d963bec025843f09d2049c5c241f395de2e0c24f811b145507be0f780c183e203040cfc6f715dd03060cf81f31d5a3d441d2849f1ea20efc0fa8b7b069e07cc060839f1e6503060fa8b7b03e612442598b8316fe0a245c18f9114de2df424f8ead1ea227241d4818301820ddc79983a481830d24209809901a20f743758685018107d617e8f91212612cc47941f3896e12d45c18b7f17021014537805f8242045c5158aef1d5a3d4402f894083e3029458941ef92e22aea052c0a51576042c5c1412786ee0dfc7068b7a814b2e0c087810514562bbc0528d43007a049c28f80fc83ab10e433641c392e229ba0cfca2b02422e0a0bbc473026504ae0cf821703dd024e098812f005902462578c68804304ac26b82d3059e0b1c16b82b91ae600842fb8d210e8605dc26781c3008e407c2db8206804335cc16982cf058e0b1416b80210122024c2ff901f0f4e0fdc16b84bb088238ac00683308127134c39f889f112a278c5f8402185a60b3c16b80210123162c7e6836f01ce0f241e6809306a2106a010c4911ae60b1c16b873f012207c413b81f30bfe00840ea41f385ae0b3c071820683e3124422782c70e7e0b5c0f94091858e1cfc09584d705ae02440f881f3a03e38ac10341f18922113a048cd73042a081413b83cf08d209fc04882a10f11070e10a8dbf0c4218942e284fd1daa070c41b88950e4221620e1c21f19e611a41508c7f0af220b2095c4d705a60b1c16b8215057204ac02d883f034615e42fb8733113601646d786a50cc61ba439884cf115a221c24283b50a56166427e861f03e617741ae88b682570b4c16782d7025632a445d8d73097622dc02381c30a06111480f8bfb03e104ae3d384d705a60b3c16382d7042a0ae4095852d0a9a14a429585530a9e096c68481f5107e226c443848500b236bc74d83b483eb30cc3228477111104ae10a812b03ea342412dc047059a22ec67e88a483eb07d461988971072160c02c83d5118107d641f889b110e068c2bc8daf18f2166a095c215025620fc45d81a30af2141c2cb87290e4a1be434f890f1b5e2294684889a825718b4095883d034615e40fa8d091132121402c83b7209a22320fac12b107a15e410a825b0b2e166c83d84fd10f60f544468b39113215a40fa425b907a068c10a87250d3e37fc6d7805709822262095c4d10a0e136425688350ad6011c2f78b9d17b62cdc5c684db04b6037409582430302190a256c50709a2342441984850959136628382150af2165c39487250df21a7c10a85791bfe015c48781a31b5e136444984c18b1613040498ec489b334248268d191105135e162879e89a7011c25d44cf8976131e221804689833f3422980d2897702bc25e44a3961a2dbc082810f15da039c5124253831a094a0f8c1f101ce281a127cd230bba138c7668feb049e267a250c3b50dce431a233c0471b7d10ce022853e882317ec26b43c38b8e17ac807432f815e12ea18fc6330f3e0b343d885750f4a0b343d88475210608cc3b282bf0a461d6435f8e770f110b366b987ab063e0b340d084c70c5a15cc2aa832f1a1234443be87a308f2379c3508e8917de0d8c3d0432f89ce011c3d28cfd19521e9a166c05b0f5a0c7c316805b0ae6140c3b282b5184208cc61985af08d2147461a877d03460cbc02382cd0f4e320439987a90f461e9421987a0865f0ad461987a919523a243d38d190f410c7e657879e85d334743be42cd88722f6a129c01d1a79094616f87ee84770b1479341ab8bda10420d3c1ab034d084e128831e83bb171c75241159d8a0f142c390a881eb063c7d940e785ca229c17540df815e017407384b111ee369c2348155040e034c69283a51d9603d406f829d05d6080417240df8b3e18d2069c25302a90176057805d0896) (ReplayFast.packedGroup 6 0xeec5cc401f803e072425a81831be5007e0728d068023369c02180e51a0e2e846d3842117322e6c1d5833d1ea61074211840f01ca31a44b88011014e29dc0c482d7006601fc0f98b9712ea1b5c16a8b89013a036400f41f386b23f04691845883132e84579811d172902765c4817b030a06240c081c716ca2dd45d18b4b013a2e5a0e4cf5315e501f603e8b9e838f2e240c081c7169501f605787a680f7045c5d0406580fa01ec0378b9b16ea28d47958f110ada0e2c0e483b903f201920e3cb8902f606140c48b6516ea2e8c0e380111c3d071653b8b890302364c78541b787520eb47a88a34813f08e412f409d836e064c04e809f1d3e07f40fd8280836f250c36a416d83362fa20a2c4b3199104de513812116ed040e068833f0de903f66a182ea805302cc3d787a301fa00a42f58396805303f405980290f460d8c2bb82d90aa60ddc85c81c52046320c08181370e9e1d1c3fb84fd0dba1b9c3848beb1ed20e1c2cd82fd008605143ba81b70ac2168c75441458aee3b348698317091e0eca09bc3e9218903f608687b0805300a40b687a301fa123c059836305b20ddc09b81450ff21e9c3ff853304b5051623885d119061fd42f8869a826f0ddc059847b07d203f431586050f460d8c2bb82d90aa6134409b84712046040c4c1874f0e8e1d4427e86dd0dce1c2438e8beb0cc23da41c3859b036e12ac17e8144826f0ddc059816d0f4603f424781370bf615dc16c85530f4e1ffc29982190be232ec27e834f0eba10bc36e83f71ed20bf41274029826e17ec22180290bba087a0b6c0fd026e17ec05987a305b2123c1b182050efa162421e874f20461eba014c7a301fa123c09b85fb01660b641bb84431b8205b43fc830300520bc45de8bb914fa0ca42028bc082db0ddc23881f3046d03f609b85fb021a02cc3d182d9100e0ab440080fd19061fea07ec80708e20ddc2ee816d0a221fcc144848501fa0bf418b8d32855b02cc08688070ba211c416c87a3026e17ec1b1825b0ff60ab43f9848501fa11bc18b842f1d250ab62ee85fb0886087e38a86210a32350425d4137821a04dc3d8416d99fe1444139816c826f1e8c086821f01660b6409b909f0a9504de09b87e8843f123c24587ea83e70ca45e9413786c6321424482050eba1ffc24a877c81fb0d8c2bb8553076603f437186e109fa1b6c32f872512920e1c2e786370b360bf43fd81bf0c261de2086c10d1ae61eaa086c1370f4602cc08688030a06172c2bb85531fa2355439487e918da1be42ff83f707e9043616c810d08d204dc1fe87ac8207154c0819022826f0b643d180b3021a11a41bb847b06c60bfc2638c391b9212d43be8df11d2a36fc16a82d11912189402c85c50bba13f451881371e2d043605982d906ee04341f487a70a662f42086c10d0166087c0f98802846f15dc2a9837717a23ff4264901505fa3ffc7b485dd0dbe18743978e8c843f1e8c16c837708e2408c3a786dd12920bf45e8821f20423ff40238e19202907ce2638d211b92150425e836708bd05163f887ed0c261dba086c7a30166043416c814507fa40846b98047202e1f920a2d0210fd2011c80b410d88e240846b98a1b0fd102ce1668005800a016c3d1857705b205144028cab0f4e02cc23581f30fee0f4418186d90dba0ec45f586ff0ca2043460c41f38f4e11ac1b18577070a1d741b98cac828b001465581448343319c18f4145800a1e8c1b1857705b21e9c0a2864708d20e143ae85590f6105163d387a31a3208dc3fd400589ce016c16c8377028a0fa40d0800508322f3a0a2c475028906863d384391a4d051614e805b0f460d8c2bb82d9059a0ab415a82b31ab20cac0d087670f1605143dd41a186c615dc2a981a10aee123c15f8e750a5e11f40f941a18c5a1de43ce87fb03421314338868c86571efc3ba8799100a1fdc31681a10a021b0c39a432987d217d412b42ff898e02ba16cc3d30f45091e16c874681671fc424187dc803312345d940038302091c4ac80b3003219fc0018d14828b1734283814506e109fe2a8854b0eb2197c72b4257896a02ba0f8c34303e108661ea85f1090639620d3c219034e383a10cc5871abd07be438879883a70afc5a4416d8bba17e46b18cff0e2a3eec64a82751e66211a0afc5f1057a404c3ae87090e2e15442d285c70a060e442758fd304fe25540af8219017f0cfc6634043879a32747cb80430826110c2178805100e1f4c2a88ff7204619943a788010dba1c24300904104ae1f841e989491fa20cb41b1838705fe13f4287821500ee05b425884b7017e115a0b6c491131e2a04259816d1669010e1f785eb08263e5c021826d03a61d0439c87170e122fac754902d0fbe1df4820836f0b1e0ca43ff41d384da17ac2e5842f0922183430485030a1a1ffc82087df135e123c0e981ef0b55010e1e68f9707de17ac2e58445088210bc2a88043180e2fcc23484b30c621d343a386f917d6183481682690efa347c28f40438bd6010c39d87390cbe2fac8118ea90f89010e2f585cb0c12140c02187db072e1f32021c5cb0bd6182427e8601087e1df468f82c31ad61624724829b0656010c7b6443f8bd640b43ac865f20461e8220dc6650f55104e1e682ad08ea191429d8c66879b0f346b984430f620dcc209842f08ea35643d687a91cce20ea209c83b079a41043d787a3079a)))) (q (q (ReplayFast.packedGroup 6 0xb7c16b8f8913e2073403b85af0cb201b203bc0650326055c6f9809301a212d409782dd011e3ce46a686c1078a000c05b80530966039a029c0d1096612d4032801905ba023c16b8eb90366158c06c80770216044c2da823d1b2a10a478d80530e6e303c04381930d25021e16e82d7096a3ae425980d101b201dc0858113047a014c64d808f003206cc1e48543052e1cdc097807b02ee39ca03dc2dd0c66019404340538c66042c16b82dd01b212cc25a80d100ee044c11e8d950852006475c8d9d011e04bc03280bd1d6611cc029807b021a000a03dc2dd18360b5c75c8c8f1d663dbc31980770216034400c856301b212cc25a8113047a36542148f1b0b6a367404781b308d204bc03280bd05be085463582291d9a0c8479c807b109e045c3cc81ef0cae23b44394117813a048c092881d13c1044e00c82dd05ae3ae42b1808f03660fcc6ed829505263d4c2a18549083e13dc1e4884b066901de03b810b8b76042a03bc10b191a0b5c16e8eb901b2000c7598c8f1ede0bec17e8473011e0b5c16e8eb300a618cc25980d9084a006475c81b3096a0f146ce812f00ca02f410a810d18d60c1c03b410d9f120b04179824b0169042e16b82dd00ca376c3198087810e000a06cc5c10215034616e82d701a2170406c810b88b60a52068c19b0126023c0978c4702da019400c82dd05ae0344289822d01b23ae460b8ddb02d6055c2dd823d09f623444ae830081b3006404780d105ae330c097816d0966019405e810a81a3023c0cd812f188e05b42598065017a006416e82d701a203646f98f53165e0a54085c1d1020729ec5d684071749036616e800301a212cc047819b025e311c00c84b505ba0b5c116851d18660364073c42700ca21743d2848d06b903660d98c1703520f142c8845d0639034600c808f033604bc0b684b505ae3c9c32c865b045a14742d78d8f039a391c05bc10d0f41029e5c58bad0c0e2ed2052c01100f23c5c46e8e6310b9025e7a58096813b04e453a409b8426000a036c77d0efe00445c589cf14f628f446e885d048a03640368ed10af21e6c783875d0aa21c24093401f8efa1dfc0088b8b16d22bdc53d817b048a007a032c019025e0b7404782df05ae029404d8f791c320194130825d0b8208e409d893f1a060dd425a896b04c216ec32c81d10f0e097410a822d02a2027403b87a106fe2eaa04ec9cd134604844d8409b81360b5c2d382df05ba029400c812f011e027403280b7001201840e88112813b023c05281d1022637c4030800b001202dc130825d0f0e16ec11680a7039e069c04e40a78b8216ec12685e4813b180c022845106c9026e16b86590cb616e47da407988f21e7a03bc77d0f5215e47e487ac807709543d7401985ba000c111812f1a3e01e411282df05ba01dc00c803b01360b5c7d1808f042a027405387d1005209f41d28f430971029e31482a31fca1ecc68e88d30aea408c47f89950e9e06e41bc409d8ece1ddc3b484711a3a234c15f8bae80770f942b2830b073a0e9c01d8f3480a31464312401985ba000c16b8d1b08d2088c03c822505be0b74097807701363e8c0228d1f042a0bd446980191a9a13f4289869500a21c9c2f8865f06da07dc0f1401984460b5c16e80791f46026c68d88d3096612d42348241025e347c16f8215013a1e7c25a82bf05461f4401483a5064600643f4409d8aea1d9c3bb8769057e17445d58b8b175a31fc1ec82ee813701e41118225025e0b7416f8c3300ed01e616e8cab044601e4043c7af00fb1d94152878880f72e4439e84650f3101e616e800280ef23e405b800f10aa027a032c28d08aa422c665403186c2064200fc09b0d01000e0018011003e2c72008c10b093e000c4e5807716ea00445628ba105ae039a001c10b006212440018b9d174212645cd806506720cfc04e81ca80cb000c5ce8031174212645cd808709262e7c24d8b1d002212742488ac5014e29dc068900b06ae0e3c781806503963ccc1768667075222e45cc406586ae05d46bd81c68063000c5ce8011158a029c53b8031173201943428e2280cb000c5ce80311732029c53b8405173e004456286eb00ca2c7407f8af3141e04245ca88a7006601e408180af083101960018b9d014e29dc2028b9f00ca2e6c25a87a680cb01ec57983cf00062e740188b99067e06dc1ee8029078a0e94756403180062e740538a7700ca10145cf900b00222b147998377071e0e645cd89cb069201f45d0811715e6046c33a86eb00620f7451a83a91ea1046e0088ac5014e29dc342862680fb029c0018b9d14ee101403e40658006004424e40038006019203cc17902fe2d943268b4a8007012c2488011158a029c53b80d101e612dc2598b9b17422e7c80181170246020c5798b951d5a127c7a888a70412272c1d4803316ca01e41c0840902f21bb45cb833d06962e645d183cb1e522e245a584e90005042e008900280970044562804b00223324041900281cf048c5ca407b802201ec56240a780ca3e4405340db896a341a053c011158a01ec579406580222b14025cb1d02162e8200fc07500ca272a008c011163a2e84806810515e63514073401180962e847a98af30022272c24f811b146900460088df3081e2e7400f8b9b06922e8424c8a771ea62bcc80580db00f204745ca82d51712070c0e281c709e62d2c00d8ba2813b) (q (ReplayFast.packedGroup 6 0x301c1fb9065084e3d8c25c40f1808612ea077cf9707ee03ba05ecf9707ee02f4077cc030051034660d82d1053500a601487a0817b3d4c71584ba816f13f42838db70f5101ee2a8839e8033006403d40b3839a064c60a40a19b2a03f2002d08d0f4202cc2f085b309ce02843248005017a343c3d340b3816634ac05087a7090e02840be84e6816702cc05080b70f4e139c05ec3d70aa608fc68c89610fc641043fa40b79a5214ec23a81a081430b343d8400d9a12162c1b78fcd001a02dc76285310aad02260b3820a80b73e444b54055815e319a00cc1eb1446079c514401580220b6c09882d500320b04085805b05aa0b6c00880f11f9e06bc0818089002a09e200cc2db00060b54098801100323ae402d8789014229ec1248b4f02a6065402a80d080b73ae47d182350efa06cc200818680330b6c001801100660b5400c8765037e273c79a8f4b1e2200246a18280803303c400882db02620b5400c827104e609a402a81d902a21ec43d6894b0f51015624f89070efa03bc0c3401980aa006424f89070efa061c0c780ee803303040ec88af1a7e1df400e8019030d01563c4807d017a016c640819500aa06f43b240bd800601f461980bd02b6043653d8249169d042e18d87b082073f3c0d78fb281eb082c073c1870ef902b6266800d04cd00de7cb836f08e615947558d03192624b41ef83a31f3e00dc056830b0892418417b81ad1dfd0396008803281b341f402940d19d7215ea067c20b1f060832044c02301e901c67a8803d20023012013c16b18c6340200ac01105aa3ae40b5816f035e32841078f5101060c940164013816a06a40458013004e02247918f37002a3ae46c0801f12f613946184015816a06a40458013004e022479182d50c4a065c7c88f65058600747a98f37093e06d41c9810308be32cc0ff8f75019e356c019807101ce0054090834915a1009e14b829905aa0782009cc1b016a02240d48f230026009c0a58cb3016a3cdc044839301a2340a009c0f900250056019811900e200545c88b6f01760be2038ca3f148e101c4f7401580e2048452c81590f963b72009c0b5011206a479180d91e6e007c7c883a10586007424f808b036a413400a8013029a040c6598c9f0f4e3d3c06783110006039471b8f5500d207d2081c12f186e11cc25c4015816a00dc79b808903523c8c06c801f07263e441d082c3003a127c04581b502ae005406883091f3e340c7ba8cb30f4e033c072c03301ce03945e98b6f14960d2417c40e7977e2db45238bcf06860be2072c49916d62eec1a28a4481b303c416a81951b0209e2045c0b5011206a40458c1d1881022e60d80b51e6e03cc6598089028a3e7c04581d701b21d5401640d98296014a05ac1a903b23a3c27789c7016903565438ad9172224dc5b740d1983a3dbc22d8f9e816f352c69a81bb004a220205ac1430f521ebc25387a08143313462580a1052902ae4b5868a814f00444e340a5a02a101453f409d95860c341ab84b88137037c25f409799761eaa047c0430979021e01487d080fb0adc04d407b96ce2ddc0f48a3880f316d409f406585a60942029cc8f0b5901062588256803f0b8c00882e4803322c4020401185ae007c66182dd0032023c16f8c9f1b421eac0088eb90592014c3be816f03661eb43a283308023007c00c82d705be023c09980e5006a0b7400882cd00ca01b41a38086803f006416e808f003e016c619904d0f4e327c66487ad0f521e8418a84390df9007e03c807b05ba0b5c75c801f0022006416f807d0446305c2b1908f0582021e5c58097048a29ea03ec0790f5e01ec16e807d002101e600f82dd0022006416f82d7010e01e4120801104a6074404bc08f17162b345b480d502f609ac35a867d1a6200d453d408785ba01b4008407b85ba0b5c6d88d81046a175c2be4079844601de01d879e80db1e7c3c482a10f5d01a65428245171d01960c682df05ae330c1668c3b050a088c10940539b3e17dc64489430c3d007e00c808f1319006609780650032023c16f82d7003e3724029857d199607846ed81d1017a023c665862502da040a029c2d7003e372402d812f00ca02f400c82dd011e0b7c114819303361894221809b012e000c160809d016a1e4424682f2803f019416e801f045201ec034401f803e006416e82d7012615f4029844106b2011c0368eb91b0e170411e837480db04bc03280bd00320b5c0e88a7b175e10245d24053803e0b5c1c4812f003e12e461b80190afa08cc03282dd05ae08540298eb90c1e0292029c093003e12e41a88357025e00642be805300ca0b5c0368b2f07f6376c2d78f3900ed01b616b82dd003e08cc0018df31f3e039c6c38c171d6602aa029c943185e12e200fc01f00a6034425982d700da01e471f842b00ed01e600f805301a212cc0978065017a006416e82df05ae01dc6618079013a07bc5da4077825e019405e801905ba0b7c16b81d1013a029c3cc406d80a6019416e80699956026a00fc019011e064c7bf8193012612d400c808f05ae007c751806d1b2a0024030909d0efa1ec403487a280db064c049801900a603442598065025e023c213841f0d820c8c79c873f00c6159a00fc019003a014c0978065017a0b7416f82d700da3ab46f88f27003d01b6029806d00c637cc2b3406d8326024c19c801900a604bc03280bd05ba) (ReplayFast.packedGroup 6 0x5e0cb81b0800b12cc0088077006a001425b806d0742007c1618df3002e024c3c4877d000600cc0118151091a419a011c00300660e0c0c580d4802f0d841ac8789000601a43398990800b001416a806b002900166708017124a0b6c0258023000a03cc6ec8017006a01fc16a861904e609d4013802d008a06cc0968402808b061c4208837027224ac41a402d803a05ac06486ab1d720514045814b090e2eca013c0830f1203d4160801d00f5008e00b8046800b0b6c00b892504e6012c0798dd900fe0b54002820b012a020c13a802d02060d64051907502a5001630a80f31bb201fc16a8005031e3ae46508d3b047a3b046318027007a0234812401780f2008c16d80f31bb201fc16a8017014e01146618d091b4637c40c340458efe0112053c1291b6a368c0b3404581e6376420140179d46100c02281d11b6a315c11a80171d5a3ddc1d7883280f3008c0798dd905aa3324041906d0c32185407a80790821022e8678144800b145c06080048047022c16d80f31bb20b5405380230106049c10580051d72009a053c08b01e6029c015827508b1029e223870c814702543eb820d019e077c2c78dcb00164092045c0f3026609cc790407f86c203cc30d845880f7043400140778556022a036c2c500d5019e31284a900a21a1a02fc1fb18be390c165405781ca019a027c96b0f11001e3d2805f0f6204fc2f9805f0f3e001c3c4806d0462174c085814e800f001c03d805f00ae24ac02787a680af17cc02f87a10216427c63b404f88e63d3402b847306d215b413982b10446375c175804f0146219a02bc2730562046a003c05700f61e7c003877d057a17cc2c08c750eb2017c09f892f0f120ac403f82cb014d015e3cf80070efa0af42f9858118ea017c09f875d0d46068c2078215002237fc02b8551090201dc165848d06d5029e00f801505cd01fe3d3847f027e1eb423684ec800f04fc03d879f0636123407387891cd60ac40d287ad0f520f0c6f1856d000d01ee09f87650f3e01ec1238e0480f71ec402fc40f0f3e017c61c84670efa1e2415d840d027d017e3cf807b0f4e01ac06382c70efa04fc3d68851042e1e243b282b100be000a03dc13f00f60b1c3d6843500fe19746618469083501fe20b87a280f71e7c3be88510f120aec2a887ad08da171c2f784350cca077437987ab016e1d3c2c285fd02561d9203bc29d0542038c3c4405f800e0a7475580ef08e6340c1ff8c530626029a014c48709d9001e09f802900be1e2400387a51fce07dc3a686f90e5a02dc03b400780f6342482080070f6101ee0a6805f0f12011414e84150f66408c7f288c50e9e1d343dd87090dde1be403f87a5019601ec29082e904ee194c3b3407f963632fc7dc407b8f8617ac2ba86f90b8e032c0ee8c7f20f2182c070843b00fe313a02fc24100d9001e13d85510aea17ac30287ab0a06017c003836d0df60a74036807709aa09646b787a8800f171c37c8fe304d217ac28184a501c215d46368fdd067e13ac0bd855102be001c76e807f022601ec15c829d003d017e3ad904e800f086c10e80bf078e171c2f585750aaa31b437c84eb1fba12947f1833f01c2017c66386670d2e0a9436981610b5206ac0038f2c817f171c2f585750e521c9c63686f90cbe3f742528fe3180202fa073c92f0eb20a847038cbd17fd02460228090818f00cc010806b9a360e247518f2700d612cc063893880d73c9c0738cc31d460104057865902b201ac54f83370022018c1d78173030e20ca073c1251be202ba06dc2c500d501361ca804c80d701ac0848d1d1e4e17f42ff85b908a634d40b48011025e196c2a0845f01b6039c81f811906fa048c4dd40e782d20044793806b1a3a34d407341699e4e01ac68e8d350bfe0e5208fcb8b145e047c560415987e20132084c7a70bee05b40ac87ad0eca05a42fe85e902120aa409f87ab0f1230043a686f90a061292084c2c50b7634ec084415988620562084c5ff1b5a16ec14a8bad15a6042408f8b371d5a291a0b6c5bb02b505a62ff85f7089d059e1738ead030d056e1628dda82b317fc3d240eb947e04845674035806a04c46154035806a13e425980eb1c3211820abc273003d01f65f18266800b001403e403b800a00ea03bc00500ed01b6002806c810f00140434153800a084a0a8c00505e50536002826c81870014061414b800a0a7a0a2c0051021050e0029046828300143bb413f800a1eba09dc0050fbd04e6002883e826f00142b7412d800a0882093c9070102030208cd03f1876084408c8ac71596164c55c4119824204dc51d8593146d00c60798030818f031c08c41259a1a37c4261411d9bbe1ea2006c7330bfa003208dc2cb003d046669a8992811b023427a40a5814a40541a68bbe822715d41cd8594822341bc74081691f6d03f6007800909962f92078c2ab0976004e008801281df02f426940e581ca0dec59f40e58246044455640bd8086039429d8c67008211d407780bd1c163e5c1fb90650852109c70080af1e663e44078801100660e344c8840703d903c67c885370a7a14ec1aa852507ce16740ce8197063a050403e80f901f60c9c01440e581de02f47058f9707ee03c479b804320ca107c214842701fa01047c88f331f5a16740898f910caa045c2c980e4822f2a045dd8407179d044e0968bdb1512101c5e340fd9f3e))) (q (ReplayFast.packedGroup 6 0x4e05e836f006a004c1328c27040e01041f08f9f180a0ccc2e085b9002e00440448092802f0f84161809305a203b40184013817a004c16180068027002405e803500ae000401e858f000a004409780170082116c1d2802d0026180c2788038805b004447a8b2d0071005e000803d06de3e7c03884b90a723dbc016827c8013000401b800900ba04fa004c037097e002402180411e3a301413a842c8013010c225844d008a00c40048041002e3e7c029400986de00dc00480430c2e184422680450062151425f845b08160a4402b404586de010c30b861101fa316401b8009008a12fc22d84cd214e2a7c08a40458086010478e8c050b820672021c0370975005e1f1827d0322005a01bc045006e01041f083e30172301201bc043006202f40008045153e018c1b78037010600f41ed807d0bf23cec6a74037808600c405e80011f22011401b8a9f1d8a150c0ab81db05b61892021c043008b110c0024043800200743a1836f02620044097801501e218947b28c0500820f6c623851b026e14e43be8033042e1d9201bc2d10519004e05680308003000400c8012800303440004021817a0082000c0130976000429a80370025000602180010026010404740438002004c021832e8003011401880470092306c02580311326004c00082c3097e037c01786ac8093011c0098da7065d011e009804119e2118a022c045000e0aa45f3404582aa004c04880ae8027011c0aa804502860332007c0550096000405a849f002606a4007804f009214d2027c04f0026012c007906d00aa0b0c6a280d280ab004c025804f182e006c1708d4b1271004e0258012809b12ec1db804c809f06a41578c571faa36c400080f90142013c0698207010202d2027cfd501f206a41578c5705aa39044b5404d91ee034a025c2b1055600c2024ce291a8500fe3c4877d0b0201242478059007d012609d876b077e1f7201fca2d048a27b201dc35f1a060fb201cc9bb06fa048c2014037817a369a018c019027e1e243cf8031054215442e980070462050c07b810b050500c63c4879f10a21df46888006805f1df410b8140804f04743b2401f99621df40f28c9d004e08ec162815b0556330c60b8c71003e114c69a806502cd009e06d873300da32740f287a7004e00cc10b876d0282105c3b54027858a004439f804c804337241628006803b11cc01b8198801f003c175401b85560ed2007c001003d002e1d082ca8013110c02a4001807600bc01082cf05a60004453820112de1cfc0058009007e0ef44b880cd12d60a647c481cf0782156a000c011059e000c025803b001e0084169800112e20b2c0558a6680030b3c001804b001e0004058824500420b3c169804f05950006000810f00be2a1a007c02f00760b3c1698223001e03a463480990039003e01d8971000200440078a67021e2a1a007c011007625c402582cf0002088c101800f005e064c169813d0b1a006c59b810f17b1006e001824512e2035c00d802702f6128a013c245004e10ec21b8226804f0754669401b80621374848400f80de01cc1f5803916690006017803b0326012c167800300420b4c0088a1f0002003c1618971027a27bc1228027148e006c1f580490e1d009e07480990f11003e025802f007600440008193059e000c01082d3004e25c4165813d13de25ac1228f890036003c6348a46804f02cc1f5401d801e3e2200dc2ef149a13742038a3e8003012c0088a1f01ba00ec0178193059e000c0da8223045607341f589a9003a28940bd801b148615c4523897113de09144ac80010876009a00dc04b005e088c00e8a2502f607344d4801107d606d450f80dd059e000c02f89ef048a000435a895904de0d0419d8605149a006c51f405f92e200ee008803b0456088c069403b805e064c01d805f0022081a02fc085045900ee0088201040d00be01d804b002200bc58282cf00f2000a017c04b059e000c017824300761e22024c2cb040600e2017c02f040228840878b58805f00bc0ae804914420214453806115d6002407f80c5156501260838ab317f60404575402f80960b3c00182d3002206d4114807704f6240c017804900be0374037806900ea1a2c536407592e2041c55940698006090c0c082a70d8e1adc347866b04de01ec0a48dfd06721814284813509a2149c8348b7080bf000c5108243054e1b1c347807b1bfa04d48348a248093000c5828243054e1b1c347807b1bfa04d48348b0c805f01dc169890304f608ac11181b500960b3c00180210022229c030806900be00bc0248079160a01d44e1404980922c14575810516b1012612182a70d8e1b2434786771bfa01244e2407b848606040a3407984861e2201dc2cf007501de1118021059500ee01081c1007501a61008efe80970b4c0088b191722067c08788a7145d00ee09f804b002208540348003000e1ec41b9803b0aa215d4111877d20561d743ac87090cbe166c0fb8e57079e11a43d38043098501a63cf804b861e256c04f82d30b4d011e0a180d1000d011605480c2806b114c4fd8c0280632c6459b82ef168100b629e853702c5009e35a826e800b00146fb4023917e2eca002c005003302f40034005817a0014168801100da04c425984b701e632941478f9f00320fe41b783db00a60d4c7a1833302ca3b2a00cc37d00623ecc75680190ef9) (q (ReplayFast.packedGroup 4 0x2fac001879f03a61ec2001c0bd07ee030c05e87a70012002c3a7874717d611b466f80fb01f21ec40148ddd0efa36c400d878900061eb408888eb0009002e2a880bd1cae1e9a004cd11003e3a8c810901f0efa00c43cf82b908d210cc07b81a3045e0a1c362875303ed001627e80268007121c04b40018016002405e8003000200840978131000a3e440078f5d01e200543128f6500ce00ec28a8d03097238cc22e800d0126064428d81b101b10036719800119ee3d44015835b05f6014c0d8817105860032007c03100c636ec139828d0b761894131804b033a0c640288092800702f40058009000237cc7a8800d00320004145800300020a2c15c800900163d44007806d05860b54008908f007e0542008c05b001500360118305147a0484566400b817a002c00480011c2a34942a38025001a026c043400d9a0611cc5048d47074d002e103845300010026004806b04760b1c0064009802602f400e8009000201340088f910066005c15c82d1000a0b54001800b0062003c3d681511da21d6432f901b0f8e408c0174017802e02f40098009009a04c40008cf71f223ab400e8f3706de0ea41ed8f33000a00440198491002a047c05d81851ab6045c075877d03e2205c20389d6802f02f40098009009a00140008f91003a01047cf809d0149) (ReplayFast.packedGroup 1 0x13f00021e9c002800304fd00160018007003e1ec2001c13f001202f43d3800b0e8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21701 : (runProg 6 (evenMask 217) (s21701,get4 s21701 0) p21701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h56 h64 h78 h91 h96 h106 h109 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z3989 u14 14) u27 27) u78 78) u91 91)
  have u66 := (R (R (R (R Z3990 u14 14) u27 27) u78 78) u91 91)
  have u3 := (R (R (R (R Z3991 u14 14) u27 27) u78 78) u91 91)
  have u67 := (R (R (R (R Z3992 u14 14) u27 27) u78 78) u91 91)
  have u42 := (R (R (R (R (R Z4803 u14 14) u27 27) u78 78) u91 91) u106 106)
  have good : Claims4 f s21701 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4897 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,Z6917,Z1163,Z1163⟩,(R u42 Z2138 42),(R u121 Z3039 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5430 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,(R (R Z7162 u64 64) u128 128),Z1469,Z1469⟩,(R u15 Z2408 15),Z3418⟩,⟨⟨(R u15 Z707 15),Z5962,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u42 Z1726 42),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2668,Z3762⟩,⟨⟨(R u4 Z984 4),Z6654,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,(R (R Z7684 u64 64) u128 128),Z1939,Z1939⟩,(R u53 Z2821 53),(R (R Z4773 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5114,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,(R (R Z6958 u64 64) u128 128),Z1209,Z1209⟩,Z2224,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5476 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1507,Z7193,Z1507,Z1507⟩,Z2467,Z3538⟩,⟨⟨(R u15 Z723 15),Z6162,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1794,(R (R Z7460 u64 64) u128 128),Z1794,Z1794⟩,(R Z2715 u120 120),Z3808⟩,⟨⟨(R u53 Z1032 53),Z6719,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R (R (R Z7767 u64 64) u111 111) u128 128),Z1973,Z1973⟩,(R u57 Z2918 57),(R (R (R (R Z4801 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5221 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1288,Z7020,Z1288,Z1288⟩,Z2273,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z5525,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u15 Z1573 15),(R (R Z7247 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R (R Z2505 u111 111) u128 128),Z3593⟩,⟨⟨Z859,Z6334,Z859,Z859⟩,⟨(R u4 Z1828 4),(R (R Z7488 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2744 117),Z3862⟩,⟨⟨Z1093,(R (R Z6792 u64 64) u128 128),Z1093,Z1093⟩,⟨Z2022,(R Z7812 u111 111),Z2022,Z2022⟩,(R u121 Z2944 121),(R (R Z4824 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5339,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1337,Z7076,Z1337,Z1337⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3337⟩,⟨⟨(R u4 Z566 4),Z5693,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1653 96),Z7301,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2608,Z3680⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6474,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u68 Z1864 68),Z7582,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2763 53),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z1127,Z6884,Z1127,Z1127⟩,⟨Z2061,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2061,Z2061⟩,(R u121 Z2977 121),(R (R Z4858 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5058 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z6928,Z1172,Z1172⟩,(R u42 Z2154 42),(R Z3073 u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R Z5448 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1474,(R (R Z7172 u64 64) u128 128),Z1474,Z1474⟩,Z2418,Z3471⟩,⟨⟨(R u15 Z711 15),(R (R Z6026 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1744,Z7415,Z1744,Z1744⟩,Z2680,Z3778⟩,⟨⟨(R u4 Z990 4),(R (R Z6669 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1950,(R (R Z7696 u64 64) u128 128),Z1950,Z1950⟩,(R u117 Z2845 117),(R (R (R (R Z4784 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5185,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1219 96),(R Z6979 u111 111),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R Z2238 u111 111),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5488 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1527 96),(R Z7199 u111 111),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R Z2477 u64 64),Z3547⟩,⟨⟨(R u15 Z765 15),Z6210,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1803,Z7466,Z1803,Z1803⟩,(R u53 Z2721 53),Z3828⟩,⟨⟨(R u117 Z1058 117),(R (R Z6730 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,(R Z7784 u111 111),Z1977,Z1977⟩,(R u57 Z2927 57),(R (R (R (R Z4807 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5256,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1305,(R (R Z7033 u64 64) u128 128),Z1305,Z1305⟩,Z2278,Z3211⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z5540,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1594,(R Z7262 u111 111),Z1594,Z1594⟩,(R u121 (R u117 Z2538 117) 121),Z3602⟩,⟨⟨(R Z890 u2 2),Z6350,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u4 Z1836 4),Z7522,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨Z1105,(R (R Z6828 u64 64) u128 128),Z1105,Z1105⟩,⟨(R Z2027 u111 111),(R (R Z7822 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2948 57),(R (R Z4842 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z5366,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1394,Z7086,Z1394,Z1394⟩,Z2348,Z3352⟩,⟨⟨(R u68 Z581 68),Z5700,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z7306 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2634,Z3686⟩,⟨⟨Z956,(R (R Z6530 u64 64) u128 128),Z956,Z956⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z7604 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2787 117),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z1135,Z6893,Z1135,Z1135⟩,(R Z2077 u120 120),Z2999,(R (R Z4874 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5087,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z6935,Z1180,Z1180⟩,Z2194,Z3086⟩,⟨⟨(R u68 Z378 68),(R (R Z5453 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1485,Z7180,Z1485,Z1485⟩,Z2454,Z3493⟩,⟨⟨(R u15 Z715 15),Z6082,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7431 u111 111),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2694,Z3784⟩,⟨⟨(R u68 Z1006 68),Z6682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R (R (R Z7731 u64 64) u111 111) u128 128),Z1963,Z1963⟩,(R Z2857 u120 120),(R (R Z4790 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5210 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z6995,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u42 Z2243 42),(R Z3179 u64 64)⟩,⟨⟨Z440,(R (R Z5494 u27 27) u91 91),Z440,Z440⟩,⟨(R u96 Z1537 96),Z7205,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2491,Z3568⟩,⟨⟨(R u96 Z804 96),(R (R Z6230 u64 64) u128 128),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1814 u67 67),(R (R Z7473 u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2729 53),Z3832⟩,⟨⟨(R u117 Z1067 117),Z6755,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1995,(R Z7794 u111 111),Z1995,Z1995⟩,(R u121 Z2932 121),(R (R (R (R Z4812 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z5282,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1319,Z7038,Z1319,Z1319⟩,(R Z2290 u106 106),(R Z3235 u64 64)⟩,⟨⟨(R u4 Z548 4),Z5586,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1635 96),(R (R Z7282 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2560,Z3635⟩,⟨⟨Z908,(R (R Z6398 u64 64) u128 128),Z908,Z908⟩,⟨(R u68 Z1851 68),Z7540,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u56 (R u53 Z2755 53) 56),Z3878⟩,⟨⟨Z1116,(R (R Z6862 u64 64) u128 128),Z1116,Z1116⟩,⟨Z2032,(R (R Z7839 u64 64) u128 128),Z2032,Z2032⟩,(R u57 (R u42 Z2952 42) 57),(R (R Z4847 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5403,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),Z7119,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u42 Z2365 42),Z3359⟩,⟨⟨(R u68 Z589 68),Z5802,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R (R Z7352 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2647,Z3713⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6606,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z7632 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z1153,Z6902,Z1153,Z1153⟩,(R Z2081 u120 120),(R u57 Z3010 57),(R (R Z4886 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5095 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u56 Z1192 56),Z6940,(R u56 Z1192 56),(R u56 Z1192 56)⟩,Z2210,Z3094⟩,⟨⟨(R u1 Z389 1),(R (R Z5461 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),(R (R Z7187 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2459,Z3528⟩,⟨⟨(R u15 Z719 15),Z6114,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1782,(R (R Z7443 u64 64) u128 128),Z1782,Z1782⟩,Z2706,Z3801⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R (R Z7753 u64 64) u128 128),Z1968,Z1968⟩,(R u56 Z2882 56),(R (R Z4796 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5216 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z7006 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u42 Z2254 42),Z3183⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5502 u27 27) u91 91),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1553,Z7229,Z1553,Z1553⟩,(R (R Z2501 u111 111) u128 128),Z3585⟩,⟨⟨(R u65 Z840 65),Z6302,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z7483 u111 111),Z1818,Z1818⟩,(R u117 Z2738 117),Z3858⟩,⟨⟨Z1084,(R (R Z6778 u64 64) u128 128),Z1084,Z1084⟩,⟨Z2007,(R Z7805 u111 111),Z2007,Z2007⟩,(R u121 Z2937 121),(R (R Z4819 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R Z5320 u27 27) u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1329,(R (R Z7052 u64 64) u128 128),Z1329,Z1329⟩,(R Z2294 u106 106),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z560 4),Z5660,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1643 96),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2585,Z3671⟩,⟨⟨(R Z915 u66 66),Z6442,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1859 68),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),Z3882⟩,⟨⟨Z1123,(R Z6878 u111 111),Z1123,Z1123⟩,⟨(R u56 Z2046 56),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u57 (R u42 Z2956 42) 57),(R (R Z4853 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5422 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1444 u91 91),(R Z7142 u111 111),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2388,Z3378⟩,⟨⟨(R u109 Z644 109),Z5855,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),(R (R Z7376 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2663,Z3756⟩,⟨⟨(R u4 Z976 4),Z6634,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R (R Z7659 u64 64) u128 128),Z1928,Z1928⟩,(R u56 (R u53 Z2810 53) 56),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1158,Z6911,Z1158,Z1158⟩,(R u121 Z2123 121),(R u121 Z3027 121),(R (R Z4892 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4901 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1164,Z6923,Z1164,Z1164⟩,(R u42 Z2147 42),(R Z3050 u91 91)⟩,⟨⟨(R u68 Z365 68),(R (R Z5443 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,(R (R Z7166 u64 64) u128 128),Z1470,Z1470⟩,Z2409,Z3420⟩,⟨⟨(R u15 Z708 15),Z5966,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u42 Z1729 42),(R (R Z7397 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u56 Z2671 56),Z3763⟩,⟨⟨(R u4 Z986 4),Z6657,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1942,Z1942⟩,(R u53 Z2822 53),(R (R Z4775 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5136,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1210 96),(R Z6968 u111 111),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2225,Z3102⟩,⟨⟨(R u65 Z422 65),(R (R Z5478 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1509,Z7194,Z1509,Z1509⟩,Z2469,Z3540⟩,⟨⟨(R u15 Z724 15),(R (R Z6166 u64 64) u128 128),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1796,Z7461,Z1796,Z1796⟩,Z2716,Z3823⟩,⟨⟨(R u53 Z1038 53),Z6722,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R (R Z7768 u64 64) u128 128),Z1974,Z1974⟩,(R u57 Z2920 57),(R (R (R (R Z4802 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5233,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1299,(R (R Z7021 u64 64) u128 128),Z1299,Z1299⟩,Z2274,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z523,Z5526,Z523,Z523⟩,⟨(R u96 Z1581 96),(R Z7254 u111 111),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2506 u128 128),Z3594⟩,⟨⟨Z864,(R Z6338 u111 111),Z864,Z864⟩,⟨(R u4 Z1831 4),(R (R Z7500 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2745 117),Z3866⟩,⟨⟨Z1098,(R (R Z6805 u64 64) u128 128),Z1098,Z1098⟩,⟨(R Z2024 u111 111),(R (R Z7814 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R u121 Z2945 121) u125 125),(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z5352,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1338,Z7077,Z1338,Z1338⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3339⟩,⟨⟨(R u68 Z574 68),Z5695,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7303,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2610,Z3682⟩,⟨⟨Z944,Z6478,Z944,Z944⟩,⟨(R u53 Z1874 53),(R (R Z7587 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2784 117),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1128,Z6885,Z1128,Z1128⟩,Z2065,(R u121 Z2979 121),(R (R Z4870 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5068,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,(R Z6929 u111 111),Z1176,Z1176⟩,(R u42 Z2157 42),(R Z3074 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z5449 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1476,Z7173,Z1476,Z1476⟩,(R u15 Z2419 15),Z3472⟩,⟨⟨(R u15 Z712 15),Z6042,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1750,Z7417,Z1750,Z1750⟩,Z2681,Z3780⟩,⟨⟨(R u68 Z999 68),(R (R Z6670 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,(R (R Z7704 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2846 117),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5192,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1222 96),(R (R Z6981 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2240 u111 111),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5489 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1528 96),Z7200,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R Z2478 u64 64),Z3548⟩,⟨⟨(R u15 Z767 15),Z6214,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1805,(R (R Z7467 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨(R u117 Z1059 117),Z6748,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1982,(R (R Z7786 u64 64) u128 128),Z1982,Z1982⟩,(R u57 Z2928 57),(R (R (R (R Z4808 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5261,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1310,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1310,Z1310⟩,Z2285,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z5556,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7263,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3613⟩,⟨⟨Z891,Z6378,Z891,Z891⟩,⟨(R u4 Z1837 4),(R (R Z7530 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u117 Z2752 117) u125 125),Z3875⟩,⟨⟨Z1110,(R (R Z6847 u64 64) u128 128),Z1110,Z1110⟩,⟨(R Z2028 u111 111),(R (R (R Z7831 u64 64) u111 111) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 (R u42 Z2949 42) 57),(R (R Z4843 u14 14) u78 78)⟩⟩,⟨⟨⟨Z334,Z5387,Z334,Z334⟩,⟨(R (R Z1415 u27 27) u32 32),Z7089,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u42 Z2359 42),Z3353⟩,⟨⟨(R u68 Z583 68),Z5701,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7319 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2635,Z3691⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6546,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u117 Z1907 117),(R (R Z7622 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2788 117),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z1137,Z6895,Z1137,Z1137⟩,Z2078,(R u57 Z3000 57),(R (R Z4875 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5088 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z6936,Z1181,Z1181⟩,Z2196,Z3087⟩,⟨⟨(R u68 Z379 68),(R (R Z5455 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1495 u125 125),Z7182,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2455,Z3495⟩,⟨⟨(R u15 Z716 15),Z6086,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7433 u64 64) u128 128),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2695,Z3786⟩,⟨⟨(R u68 Z1008 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,(R Z7738 u111 111),Z1964,Z1964⟩,(R u56 Z2878 56),(R (R Z4792 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5211 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1254 57),(R Z6998 u111 111),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u42 Z2245 42),(R Z3180 u64 64)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5497 u27 27) u91 91),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u96 Z1539 96),(R (R Z7214 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2493,Z3570⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6270,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1815 u67 67),(R Z7476 u111 111),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u53 Z2732 53),Z3833⟩,⟨⟨(R u117 Z1069 117),Z6758,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1998,(R (R (R Z7795 u64 64) u111 111) u128 128),Z1998,Z1998⟩,(R u121 Z2933 121),(R (R Z4814 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5283,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1325,Z7042,Z1325,Z1325⟩,(R Z2291 u106 106),Z3237⟩,⟨⟨(R u4 Z551 4),Z5654,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1637 96),(R (R Z7286 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2576,Z3642⟩,⟨⟨(R Z911 u66 66),Z6402,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1853 68),(R (R Z7545 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u56 (R u53 Z2756 53) 56),Z3879⟩,⟨⟨Z1118,(R (R Z6868 u64 64) u128 128),Z1118,Z1118⟩,⟨(R u56 Z2033 56),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z2953 57),(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5417,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1433 96),(R (R Z7127 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u109 Z2376 109),Z3373⟩,⟨⟨(R u68 Z590 68),Z5804,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),(R (R Z7361 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,Z3719⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6622,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7642 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z1155,Z6906,Z1155,Z1155⟩,(R Z2082 u120 120),(R u57 Z3011 57),(R (R Z4888 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5100 u27 27) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u56 Z1195 56),Z6942,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2217,Z3098⟩,⟨⟨(R u1 Z392 1),(R (R Z5462 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),Z7190,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2461,Z3530⟩,⟨⟨(R u15 Z720 15),Z6122,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1787 u3 3),(R Z7450 u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2707,Z3803⟩,⟨⟨(R u68 Z1015 68),(R (R Z6710 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z7758 u64 64) u128 128),Z1970,Z1970⟩,(R (R u56 Z2883 56) u64 64),(R (R Z4797 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5217 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z7007,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u42 Z2256 42),Z3203⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5506 u27 27) u91 91),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u15 Z1567 15),(R (R Z7237 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R Z2502 u111 111),Z3586⟩,⟨⟨(R u65 Z845 65),Z6310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R (R Z7485 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2740 117),Z3859⟩,⟨⟨Z1087,Z6781,Z1087,Z1087⟩,⟨Z2010,(R (R Z7807 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2938 121),(R (R Z4820 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5321 u27 27) u91 91),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1330,Z7053,Z1330,Z1330⟩,(R u109 Z2328 109),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z561 4),Z5661,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1644 96),(R (R Z7292 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2600,Z3672⟩,⟨⟨(R Z916 u66 66),(R (R Z6446 u64 64) u128 128),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1860 68),(R (R Z7566 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),Z3883⟩,⟨⟨Z1124,(R (R Z6880 u64 64) u128 128),Z1124,Z1124⟩,⟨(R u56 Z2047 56),(R (R Z7848 u64 64) u128 128),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 Z2973 121),(R (R Z4854 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5424 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,(R (R Z7144 u64 64) u128 128),Z1447,Z1447⟩,(R (R Z2400 u78 78) u106 106),Z3385⟩,⟨⟨(R u109 Z645 109),Z5860,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1706,(R Z7385 u111 111),Z1706,Z1706⟩,Z2665,Z3758⟩,⟨⟨(R u4 Z978 4),(R Z6642 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R (R Z7666 u64 64) u128 128),Z1931,Z1931⟩,(R u53 Z2817 53),(R (R Z4768 u14 14) u78 78)⟩,⟨⟨Z1160,Z6913,Z1160,Z1160⟩,(R u121 Z2125 121),(R u121 Z3028 121),(R (R Z4893 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4902 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,Z6924,Z1165,Z1165⟩,(R u42 Z2149 42),Z3052⟩,⟨⟨(R u68 Z366 68),(R (R Z5445 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1472,(R (R Z7169 u64 64) u128 128),Z1472,Z1472⟩,(R u15 Z2410 15),Z3425⟩,⟨⟨(R u15 Z709 15),Z5970,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1735 u2 2),(R (R Z7410 u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u56 Z2672 56),Z3775⟩,⟨⟨(R u4 Z987 4),(R Z6662 u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1945,(R (R Z7687 u64 64) u128 128),Z1945,Z1945⟩,(R u117 Z2843 117),(R (R Z4778 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5176,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R Z2236 u111 111),(R Z3103 u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5479 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1518,Z7196,Z1518,Z1518⟩,Z2472,Z3542⟩,⟨⟨(R u15 Z725 15),Z6174,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1797,Z7462,Z1797,Z1797⟩,(R Z2717 u120 120),Z3826⟩,⟨⟨(R u117 Z1053 117),Z6725,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R (R Z7775 u64 64) u128 128),Z1975,Z1975⟩,(R u57 Z2921 57),(R (R (R (R Z4804 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5247,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1300,(R (R Z7026 u64 64) u128 128),Z1300,Z1300⟩,Z2275,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z5530,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u96 Z1583 96),(R (R Z7256 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3596⟩,⟨⟨Z882,Z6342,Z882,Z882⟩,⟨(R u4 Z1833 4),(R (R Z7511 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2747 117),Z3868⟩,⟨⟨Z1099,(R (R Z6817 u64 64) u128 128),Z1099,Z1099⟩,⟨(R Z2025 u111 111),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2946,(R (R Z4838 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5356,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1339,(R Z7079 u111 111),Z1339,Z1339⟩,(R (R u109 Z2346 109) u125 125),Z3341⟩,⟨⟨(R u68 Z577 68),Z5696,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z7304 u111 111),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2611,Z3683⟩,⟨⟨Z947,Z6486,Z947,Z947⟩,⟨(R u117 Z1900 117),(R (R Z7596 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117),(R (R (R (R Z4753 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z1129,Z6886,Z1129,Z1129⟩,Z2067,(R u121 Z2981 121),(R (R Z4871 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5081,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R (R Z6931 u64 64) u128 128),Z1177,Z1177⟩,(R u42 Z2159 42),(R Z3075 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z5451 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1479,Z7178,Z1479,Z1479⟩,(R u15 Z2420 15),Z3488⟩,⟨⟨(R u15 Z713 15),Z6054,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7422 u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u56 Z2683 56),Z3782⟩,⟨⟨(R u68 Z1002 68),Z6674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R (R Z7726 u64 64) u128 128),Z1959,Z1959⟩,(R u117 Z2847 117),(R (R Z4787 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5193 u27 27) u91 91),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1231 u120 120),(R Z6989 u111 111),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R Z2241 u111 111),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5492 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1530 96),(R (R Z7201 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R Z2479 u64 64),Z3550⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6218,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1808,Z7468,Z1808,Z1808⟩,(R u53 Z2725 53),Z3830⟩,⟨⟨(R u117 Z1062 117),Z6749,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,(R (R Z7790 u64 64) u128 128),Z1984,Z1984⟩,(R u57 Z2929 57),(R (R (R (R Z4810 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z5263,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1313,(R (R Z7036 u64 64) u128 128),Z1313,Z1313⟩,Z2287,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z5557,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R u96 Z1633 96),(R (R Z7264 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3620⟩,⟨⟨Z897,Z6382,Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z7536 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,Z3876⟩,⟨⟨Z1114,(R Z6853 u111 111),Z1114,Z1114⟩,⟨(R Z2029 u111 111),(R (R Z7832 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2950 57),(R (R Z4844 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5397,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z7094 u64 64) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u42 Z2360 42),Z3355⟩,⟨⟨(R u68 Z586 68),Z5723,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,(R (R Z7331 u64 64) u128 128),Z1659,Z1659⟩,Z2645,Z3696⟩,⟨⟨(R Z966 u67 67),(R (R Z6566 u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u117 Z1909 117),(R (R Z7626 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2789 117),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1146,(R Z6898 u111 111),Z1146,Z1146⟩,(R Z2079 u120 120),(R u57 Z3001 57),(R (R Z4883 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5090 u27 27) u91 91),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1182,Z6937,Z1182,Z1182⟩,Z2198,Z3088⟩,⟨⟨Z384,(R (R Z5457 u27 27) u91 91),Z384,Z384⟩,⟨(R Z1496 u125 125),Z7184,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2456,Z3498⟩,⟨⟨(R u15 Z717 15),(R (R Z6098 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7436,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2700,Z3787⟩,⟨⟨(R u68 Z1010 68),(R (R Z6697 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R (R Z7740 u64 64) u128 128),Z1965,Z1965⟩,(R (R u56 Z2880 56) u64 64),(R (R Z4793 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5213 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R (R Z7000 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2248,(R Z3181 u64 64)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z5500 u27 27) u91 91),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u96 Z1541 96),Z7216,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2495,Z3582⟩,⟨⟨Z811,Z6294,Z811,Z811⟩,⟨(R Z1816 u67 67),(R (R Z7478 u64 64) u128 128),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u53 Z2736 53),Z3837⟩,⟨⟨Z1076,(R (R Z6763 u64 64) u128 128),Z1076,Z1076⟩,⟨Z2001,(R (R Z7796 u64 64) u128 128),Z2001,Z2001⟩,(R u121 Z2934 121),(R (R Z4815 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5306,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1326,Z7047,Z1326,Z1326⟩,(R Z2292 u106 106),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z554 4),Z5657,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),(R (R Z7289 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2581,Z3645⟩,⟨⟨(R Z913 u66 66),Z6426,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1854 68),(R (R Z7556 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u56 (R u53 Z2757 53) 56),Z3880⟩,⟨⟨Z1119,(R (R Z6873 u64 64) u128 128),Z1119,Z1119⟩,⟨(R u56 Z2038 56),(R (R Z7842 u64 64) u128 128),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u57 (R u42 Z2954 42) 57),(R (R Z4850 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5419 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),Z7128,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u109 Z2377 109),Z3375⟩,⟨⟨(R u68 Z592 68),Z5814,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1694 65),(R Z7367 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,Z3729⟩,⟨⟨Z970,(R (R Z6626 u64 64) u128 128),Z970,Z970⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z7651 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z1156,Z6907,Z1156,Z1156⟩,(R u57 (R u42 Z2086 42) 57),(R u57 Z3013 57),(R (R Z4889 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z5101 u27 27) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u56 Z1198 56),(R Z6943 u111 111),(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2219,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5463 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,Z7191,Z1500,Z1500⟩,Z2463,Z3531⟩,⟨⟨(R u15 Z721 15),Z6142,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1788 u3 3),(R (R Z7452 u64 64) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2713 u120 120),Z3805⟩,⟨⟨(R u68 Z1016 68),Z6715,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R (R Z7762 u64 64) u128 128),Z1971,Z1971⟩,(R (R u56 Z2885 56) u64 64),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5219 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R (R Z7008 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u42 Z2258 42),Z3204⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5508 u27 27) u91 91),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1568,Z7238,Z1568,Z1568⟩,(R (R Z2503 u111 111) u128 128),Z3589⟩,⟨⟨(R u65 Z849 65),Z6322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z7486 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2741 117),Z3860⟩,⟨⟨Z1088,Z6787,Z1088,Z1088⟩,⟨Z2013,(R Z7809 u111 111),Z2013,Z2013⟩,(R u121 Z2942 121),(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨Z317,(R (R Z5326 u27 27) u91 91),Z317,Z317⟩,⟨Z1335,(R (R Z7067 u64 64) u128 128),Z1335,Z1335⟩,(R u109 Z2330 109),(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u4 Z563 4),Z5675,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1646 96),Z7298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2602,Z3675⟩,⟨⟨Z917,Z6462,Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z7575 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨Z1125,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1125,Z1125⟩,⟨Z2052,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2052,Z2052⟩,(R u121 Z2974 121),(R (R Z4856 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5425 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1449,(R Z7149 u111 111),Z1449,Z1449⟩,Z2406,Z3413⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5866,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1712,(R (R Z7387 u64 64) u128 128),Z1712,Z1712⟩,Z2666,Z3759⟩,⟨⟨(R u4 Z980 4),Z6646,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,(R (R Z7677 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2818 53),(R (R (R (R Z4769 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z1161,(R Z6914 u111 111),Z1161,Z1161⟩,(R u121 (R u109 Z2126 109) 121),(R u121 Z3036 121),(R (R Z4895 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4903 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1169,Z6926,Z1169,Z1169⟩,(R u42 Z2151 42),Z3072⟩,⟨⟨(R u68 Z367 68),(R (R Z5447 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1473,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1473,Z1473⟩,(R u15 Z2411 15),Z3470⟩,⟨⟨(R u15 Z710 15),(R Z6018 u111 111),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1741,Z7412,Z1741,Z1741⟩,(R u56 Z2677 56),Z3776⟩,⟨⟨(R u4 Z989 4),Z6666,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z7688,Z1948,Z1948⟩,(R u117 Z2844 117),(R (R Z4779 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5184,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),Z6973,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2237 u111 111),(R Z3104 u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5480 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7198,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R Z2475 u64 64),Z3543⟩,⟨⟨Z758,Z6206,Z758,Z758⟩,⟨Z1802,(R Z7465 u111 111),Z1802,Z1802⟩,(R Z2718 u120 120),Z3827⟩,⟨⟨(R u117 Z1056 117),Z6727,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,(R (R Z7781 u64 64) u128 128),Z1976,Z1976⟩,(R u57 Z2922 57),(R (R (R (R Z4806 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z225,Z5252,Z225,Z225⟩,⟨Z1302,(R (R Z7030 u64 64) u128 128),Z1302,Z1302⟩,Z2276,(R Z3209 u125 125)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5535,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u96 Z1588 96),Z7259,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3601⟩,⟨⟨(R Z885 u2 2),(R (R Z6346 u64 64) u128 128),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1834 4),Z7513,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨Z1103,Z6823,Z1103,Z1103⟩,⟨Z2026,(R (R Z7817 u64 64) u128 128),Z2026,Z2026⟩,(R u57 Z2947 57),(R (R Z4840 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z5357,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1340,(R (R Z7081 u64 64) u128 128),Z1340,Z1340⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3351⟩,⟨⟨(R u68 Z580 68),Z5699,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7305,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2623,Z3684⟩,⟨⟨Z950,(R (R Z6490 u64 64) u128 128),Z950,Z950⟩,⟨(R u117 Z1903 117),(R Z7602 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2786 117),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z1134,Z6888,Z1134,Z1134⟩,Z2071,(R Z2998 u106 106),(R (R Z4873 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,Z6934,Z1179,Z1179⟩,Z2189,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z5452 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1481,Z7179,Z1481,Z1481⟩,(R u15 Z2421 15),Z3491⟩,⟨⟨(R u15 Z714 15),Z6078,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1761 u66 66),Z7428,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u56 Z2684 56),Z3783⟩,⟨⟨(R u68 Z1004 68),(R Z6678 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R (R Z7729 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2848 117),(R (R Z4788 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5208 u27 27) u91 91),Z175,Z175⟩,⟨Z1235,(R (R Z6991 u64 64) u128 128),Z1235,Z1235⟩,Z2242,Z3158⟩,⟨⟨Z436,(R (R Z5493 u27 27) u91 91),Z436,Z436⟩,⟨Z1531,Z7204,Z1531,Z1531⟩,(R Z2480 u64 64),Z3563⟩,⟨⟨(R u96 Z803 96),(R Z6222 u111 111),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1813 u67 67),Z7472,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u53 Z2726 53),Z3831⟩,⟨⟨(R u117 Z1064 117),Z6752,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1986,(R (R Z7793 u64 64) u128 128),Z1986,Z1986⟩,(R u121 Z2930 121),(R (R (R (R Z4811 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z264,Z5267,Z264,Z264⟩,⟨Z1316,Z7037,Z1316,Z1316⟩,(R Z2289 u106 106),(R Z3234 u64 64)⟩,⟨⟨Z546,Z5570,Z546,Z546⟩,⟨(R u96 Z1634 96),(R (R Z7271 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3633⟩,⟨⟨Z901,Z6394,Z901,Z901⟩,⟨(R u68 Z1848 68),(R (R Z7538 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u56 (R u53 Z2754 53) 56),Z3877⟩,⟨⟨Z1115,(R (R Z6855 u64 64) u128 128),Z1115,Z1115⟩,⟨Z2030,(R (R Z7836 u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z2951 57),(R (R Z4846 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5401,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),(R (R Z7117 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2362,Z3357⟩,⟨⟨(R u68 Z587 68),Z5724,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R (R Z7342 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2646,Z3710⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6578,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R Z2805 u120 120),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1151,(R (R Z6900 u64 64) u128 128),Z1151,Z1151⟩,(R Z2080 u120 120),(R u57 Z3002 57),(R (R Z4884 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5093 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u56 Z1186 56),Z6938,(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2207,Z3092⟩,⟨⟨Z387,(R (R Z5458 u27 27) u91 91),Z387,Z387⟩,⟨(R Z1497 u125 125),Z7186,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2458,Z3505⟩,⟨⟨(R u15 Z718 15),Z6102,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1765,(R Z7441 u111 111),Z1765,Z1765⟩,Z2701,Z3789⟩,⟨⟨(R u68 Z1012 68),(R (R Z6698 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R (R Z7747 u64 64) u128 128),Z1966,Z1966⟩,(R (R u56 Z2881 56) u64 64),(R (R Z4794 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5215 u27 27) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),Z7003,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u42 Z2253 42),(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5501 u27 27) u91 91),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R Z1551 u78 78),(R (R Z7226 u64 64) u128 128),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2498,Z3583⟩,⟨⟨(R u1 Z814 1),Z6298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u67 67),(R (R Z7482 u64 64) u128 128),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2737 117),Z3854⟩,⟨⟨Z1079,(R Z6776 u111 111),Z1079,Z1079⟩,⟨Z2002,(R (R Z7802 u64 64) u128 128),Z2002,Z2002⟩,(R u121 Z2936 121),(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,(R (R Z5313 u27 27) u91 91),Z281,Z281⟩,⟨Z1328,(R Z7050 u111 111),Z1328,Z1328⟩,Z2293,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u4 Z557 4),Z5658,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1640 96),(R Z7290 u111 111),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2582,Z3651⟩,⟨⟨(R Z914 u66 66),Z6430,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1857 68),(R (R Z7560 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨Z1121,(R (R Z6877 u64 64) u128 128),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R (R Z7845 u64 64) u128 128),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z2955 57),(R (R Z4852 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5420 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),(R (R Z7136 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u109 Z2382 109),Z3376⟩,⟨⟨Z599,Z5838,Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z7369 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,Z3732⟩,⟨⟨(R u4 Z973 4),Z6630,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z7657 u111 111),Z1924,Z1924⟩,(R u56 (R u53 Z2809 53) 56),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1157,Z6909,Z1157,Z1157⟩,(R u121 (R u109 Z2121 109) 121),(R u121 Z3026 121),(R (R Z4891 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5108,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R Z1203 u32 32),(R (R Z6945 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2223,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5474 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1505,Z7192,Z1505,Z1505⟩,Z2465,Z3536⟩,⟨⟨(R u15 Z722 15),Z6146,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1789 u3 3),(R Z7458 u111 111),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2714 u120 120),Z3806⟩,⟨⟨(R u53 Z1027 53),Z6716,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,(R (R Z7765 u64 64) u128 128),Z1972,Z1972⟩,(R u57 Z2914 57),(R (R (R (R Z4799 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5220 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1282 u91 91),(R (R Z7015 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2267,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z493,Z5521,Z493,Z493⟩,⟨(R u15 Z1569 15),(R Z7245 u111 111),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R (R Z2504 u111 111) u128 128),Z3591⟩,⟨⟨(R u65 Z851 65),Z6330,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2742 117),Z3861⟩,⟨⟨Z1090,(R Z6790 u111 111),Z1090,Z1090⟩,⟨Z2016,(R (R Z7811 u64 64) u128 128),Z2016,Z2016⟩,(R u121 Z2943 121),(R (R Z4823 u14 14) u78 78)⟩⟩,⟨⟨⟨Z323,Z5333,Z323,Z323⟩,⟨Z1336,Z7071,Z1336,Z1336⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3331⟩,⟨⟨(R u4 Z564 4),Z5687,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),Z7299,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2607,Z3677⟩,⟨⟨Z924,Z6470,Z924,Z924⟩,⟨(R u68 Z1863 68),(R (R Z7577 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2762 53),Z3886⟩,⟨⟨Z1126,(R (R Z6883 u64 64) u128 128),Z1126,Z1126⟩,⟨Z2058,(R (R Z7851 u64 64) u128 128),Z2058,Z2058⟩,(R u121 Z2976 121),(R (R Z4857 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z5429 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1450,(R (R Z7151 u64 64) u128 128),Z1450,Z1450⟩,Z2407,Z3417⟩,⟨⟨(R u15 Z706 15),Z5954,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u42 Z1723 42),(R Z7395 u111 111),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u56 Z2667 56),Z3761⟩,⟨⟨(R u4 Z982 4),(R (R Z6650 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,(R (R Z7681 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2820 53),(R (R Z4772 u14 14) u78 78)⟩,⟨⟨Z1162,(R (R Z6916 u64 64) u128 128),Z1162,Z1162⟩,(R u121 (R u109 Z2128 109) 121),(R u121 Z3037 121),(R (R Z4896 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21701 ok21701)
