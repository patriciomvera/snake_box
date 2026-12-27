import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1153022670817132582) (lf 90117)) (node (lf 1351717) (lf 1135032459483644004) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 9298122895628379537484) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 1153009474932572172) (lf 893027) (lf 893027))) (node (node (lf 1646745) (lf 3285391) (lf 1044956072580546622) (lf 1646745)) (node (lf 26941189316623) (lf 117653516173356) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022401787203895308) (lf 14698569923) (lf 14698569923)) (node (lf 1153052362329948336) (lf 990906276760911886) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10134659219) (lf 9060384814) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1135024762163740718) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1022407285701640218) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985305) (lf 8191093041535610290198) (lf 17248985305) (lf 17248985305))) (node (node (lf 14698111115) (lf 112155823800325) (lf 14698111115) (lf 14698111115)) (node (lf 4228259873) (lf 1026920777310175286) (lf 4228259873) (lf 4228259873)) (node (lf 141302345474209) (lf 1022421581366280248) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211529) (lf 7969741125347505913888) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3490127) (lf 8560118009296671146032) (lf 1204359)) (node (lf 30239724199971) (lf 112155286683692) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928820162573) (lf 1144031961552699470) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958059) (lf 1153035863212032012) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 3506557) (lf 140752253911108) (lf 11476885643)) (node (lf 3557187603) (lf 1144031961552699436) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 140754333827084) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056439) (lf 8559964871516177481748) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 98961684070407) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 8412553066105004310580) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 1130507970812559392) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 8191246163922941165590) (lf 1024123) (lf 1024123))) (node (node (lf 120957017735308) (lf 123154362794062) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926681079912863791333380) (lf 9298185933928534933558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1022431477776384068) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 1153022670414479392) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3227993) (lf 8191291214212866113584) (lf 1351813)) (node (lf 3825541159) (lf 1144013269854748716) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1144037459110920276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 8559964868217642598414) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448974183116652550) (lf 102258474057733) (lf 990910679236673616) (lf 9961448974183116652550)) (node (lf 3825639461) (lf 837768490630152238) (lf 3825639461) (lf 3825639461)) (node (lf 9076798002144061571270) (lf 140754333843470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 8265105214304626065460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 1022431475628900388) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544902529118) (lf 7305631313796454940698) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819062927) (lf 138546787287045) (lf 12819062927) (lf 12819062927)) (node (lf 98531217821732469624815622) (lf 1135009369000886330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 1022439175163199568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 8560262115688654241824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3424613) (lf 8191246182614638837816) (lf 598041)) (node (lf 15637815465) (lf 981886979388424236) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632368042000) (lf 9371954915616207143002) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248936145) (lf 8191102044336818536462) (lf 17248936145) (lf 17248936145))) (node (node (lf 5436088337) (lf 125351036813319) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 1026922976333217838) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384969) (lf 1022405086409916438) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655))) (node (node (lf 1270046982567772170) (lf 918836587625283642) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523341879) (lf 8264979114614571089974) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457250336) (lf 1022439172344627238) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249067233) (lf 8560172040397571784730) (lf 17249067233) (lf 17249067233))) (node (node (lf 1319065) (lf 1035947770123173978) (lf 1319065) (lf 1319065)) (node (lf 7047028805) (lf 8412724206189379584058) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 140753059471464) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522863) (lf 990896382632509476) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1153029267886997542) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1135033558256893957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521035) (lf 9298185946023162839116) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 1153011673955860492) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3424627) (lf 7674737355146901635140) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 138546787237932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623812) (lf 1022413881831981068) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 8560262105793049591822) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 126452897726510) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 1144037459110920238) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 1022425977399590938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443449529) (lf 1153012774138593302) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805797005) (lf 1026932871938015237) (lf 10805797005) (lf 10805797005)) (node (lf 3825606689) (lf 8043744286519220420662) (lf 3825606689) (lf 3825606689)) (node (lf 141302345375905) (lf 1022439173552586808) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 7231916398394055458848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3260753) (lf 990896383437815856) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 138546786975788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 1135030259721961550) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 5534689832924518449166) (lf 1663147) (lf 1663147))) (node (node (lf 42334217674763) (lf 3441023) (lf 8191291226307494019142) (lf 42334217674763)) (node (lf 12282405043) (lf 1135026961187029036) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1022407284896333838) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 6493947549655459119124) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 1026919680013271092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 8265060178308352278580) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 1022435873407041568) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 10805797007) (lf 138546787237893) (lf 10805797007) (lf 10805797007)) (node (lf 125907840311491) (lf 918836583800078394) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678058756990325784612) (lf 1044959921273897028) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293461) (lf 7969849211738563002400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3391835) (lf 8191327243009885143088) (lf 188423)) (node (lf 7046766629) (lf 100061195714604) (lf 7046766629) (lf 7046766629)) (node (lf 61029271347279) (lf 1144052852273938516) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735143) (lf 1153006176531857422) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863866925062) (lf 112159112134700) (lf 999920077514719312) (lf 9961593105863866925062)) (node (lf 93091568007182266614972436) (lf 100060793061422) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 1022413882368851988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 1153018271562596372) (lf 2007221) (lf 2007221))) (node (node (lf 5973155865) (lf 963870384875814966) (lf 5973155865) (lf 5973155865)) (node (lf 3959857197) (lf 9298140896832749518900) (lf 3959857197) (lf 3959857197)) (node (lf 140202699612375) (lf 1044959919126413348) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 6493992588950267789338) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966513807) (lf 139647037456468) (lf 14966513807) (lf 14966513807)) (node (lf 963880284776317062) (lf 1135009369000935482) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 140754334384208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 140752253616160) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3408231) (lf 140752253812792) (lf 1187975)) (node (lf 3959791659) (lf 1135009369000722476) (lf 3959791659) (lf 3959791659)) (node (lf 123709085556881) (lf 9298185957018279116896) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906709713) (lf 990888684574605326) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879456911) (lf 138546786959365) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 112155421147182) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 1022413882503069718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 6493974572352735019030) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404369013426299748362) (lf 963872583899070522) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823216705583) (lf 9371783759039157452854) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490653) (lf 1022418282294476848) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050849) (lf 1153035864151556122) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 8486529196882861523002) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 7674485122781442850828) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 999920074561929252) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 8191291208715307974694) (lf 548883)) (node (lf 810740302977712260) (lf 1144040758250029158) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504387) (lf 123151745450062) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 7674638245168773726220) (lf 1958125) (lf 1958125))) (node (node (lf 2885804043) (lf 3449251) (lf 7969930296323065118788) (lf 2885804043)) (node (lf 3288719401) (lf 123151745450028) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 1130511268005314572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 8560289127390813863950) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 139646903238702) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1135033558256893998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977997) (lf 1022439171539320858) (lf 123709890977997) (lf 123709890977997)) (node (lf 15638143161) (lf 7969822184643240591382) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832328845) (lf 1035940073541779532) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 9371909859828724056118) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397715736690848) (lf 1022424880303865918) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260685) (lf 8191147090228696973344) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3473749) (lf 1153029268558086192) (lf 1597603)) (node (lf 819747502366670982) (lf 918833285130780716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 1135033558256894030) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 5903633721598635327502) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 9060057093) (lf 8191327255104513048646) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1144037459110920236) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 1022424877082640398) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1035926879402246196) (lf 14429642899) (lf 14429642899)) (node (lf 4228341787) (lf 1135006070466002996) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701911) (lf 140752723378208) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 1044956069896192022) (lf 2072701) (lf 2072701))) (node (node (lf 12819112087) (lf 117653516222469) (lf 12819112087) (lf 12819112087)) (node (lf 1026930679425286276) (lf 9298077849736501100602) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022435875957178438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 1153025968949411872) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1044956071641022512) (lf 1237127)) (node (lf 11342766245) (lf 1026920777309929516) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 9298167937122211463254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 9060335660) (lf 999920078051590232) (lf 1140973581)) (node (lf 101716973625493) (lf 1135007169977434158) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1130511268542185492) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 8191246162823429537812) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 1135007169977434117) (lf 14563877015) (lf 14563877015)) (node (lf 1024053) (lf 9371954894725486215220) (lf 1024053) (lf 1024053)) (node (lf 1144037465621479638) (lf 1022418281623388198) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106302) (lf 8191102050933888303130) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999887088542466190) (lf 1035945571099918422) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575395639430) (lf 8412679170193105797178) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 140752723837016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3178857) (lf 1153029269497610302) (lf 1187973)) (node (lf 102266058326154) (lf 963882476215304236) (lf 102266058326154) (lf 102266058326154)) (node (lf 1008921229187940496) (lf 9372081019704308629600) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906513073) (lf 1153025967741452302) (lf 15906513073) (lf 15906513073))) (node (node (lf 14026940557) (lf 139646903238700) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 119852807864366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844702937114) (lf 1022431474689376278) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577650871) (lf 7969714098252183502870) (lf 16577650871) (lf 16577650871))) (node (node (lf 1794203) (lf 1035930177802911802) (lf 1794203) (lf 1794203)) (node (lf 17114325179) (lf 8486421108292781178934) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 1022435874480783408) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260675) (lf 140752253567002) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 1135030260326170720) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 9371981919621785370682) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 8191029985643268849676) (lf 15638257833) (lf 15638257833)) (node (lf 3473719) (lf 6789194543922755797030) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 140752253665318) (lf 1204357)) (node (lf 1026919682362613892) (lf 1144052852877934716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921925) (lf 981902372551442510) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 990893082486964236) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3391869) (lf 990910678431367236) (lf 13624254603)) (node (lf 1466419) (lf 981902372551442476) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 124809334849548) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 5903633724897170210836) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 837768495663366196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 7527109350565335220276) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022413883174158368) (lf 14832853197) (lf 14832853197)) (node (lf 1108019664322756792) (lf 1153025968278323222) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832279693) (lf 1144026464598868044) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1044959920871243838) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 7305739403486046912544) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3473751) (lf 8560181059691454447664) (lf 303109)) (node (lf 1035927981061849222) (lf 981883680853491756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 1008926169741606996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 7674521152677973508110) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 117656804573189) (lf 1044956073117417542) (lf 13758472331)) (node (lf 12550824083) (lf 1135033558256893996) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 124809334865934) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 1144013269854748677) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 1026919677798547508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451407) (lf 1022418281489170468) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606975708) (lf 6051252716781923729434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14966841505) (lf 125351037140997) (lf 14966841505) (lf 14966841505)) (node (lf 47834058006599) (lf 981886979388588090) (lf 47834058006599) (lf 47834058006599)) (node (lf 8707908163813707907236) (lf 140752723689542) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 990906277968871456) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598023) (lf 3490145) (lf 1153049059767681072) (lf 598023)) (node (lf 11879653541) (lf 918836583665713196) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 9298194958719975735382) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1153009475066789902) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 117656804573228) (lf 1044957174105440350) (lf 2214731789)) (node (lf 828761849185206420) (lf 102260219002926) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691792317210438467608) (lf 1022439171136667668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 140752253517844) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1144014369970962486) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1022425978204897318) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067261) (lf 8560081968405024210970) (lf 17249067261) (lf 17249067261))) (node (node (lf 1318945) (lf 1144031962157006934) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 8412697184591615311930) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 17181728988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 990888686051000356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3359083) (lf 1153035866567475262) (lf 1253521)) (node (lf 26941055082509) (lf 1035940071326973996) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 9372081023002843512934) (lf 6107619411) (lf 6107619411)) (node (lf 17248690353) (lf 1153029266276384782) (lf 17248690353) (lf 17248690353))) (node (node (lf 1204243) (lf 100064618266670) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 123151745450030) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 1130525562327777302) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577798361) (lf 1153009475603660822) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698373275) (lf 1135009369739460666) (lf 14698373275) (lf 14698373275)) (node (lf 516145) (lf 1026920777310126134) (lf 516145) (lf 516145)) (node (lf 141302345474265) (lf 140749300326448) (lf 141302345474265) (lf 141302345474265)) (node (lf 3514795) (lf 990882088712699936) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 1035953267547095140) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1008918473160163404) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 6789122472035066576908) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 8191147093527231856678) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 990896382766727206) (lf 155653)) (node (lf 55528894341157) (lf 1144039658134208517) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107537483) (lf 9298140910026889052236) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 7010501415318493364236) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3482023) (lf 140752253861950) (lf 1646761)) (node (lf 34637904994319) (lf 119852807864364) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022405085738827788) (lf 14698569875) (lf 14698569875)) (node (lf 1153052362061512880) (lf 8560226076996030562318) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10403094675) (lf 117656804573230) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1144031961552699438) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1022413882771505178) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985273) (lf 6494001593950499291158) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698373275) (lf 112159246417996) (lf 14698373275) (lf 14698373275)) (node (lf 466993) (lf 1035927976699134006) (lf 466993) (lf 466993)) (node (lf 141302345441489) (lf 1022424879901212728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227913) (lf 8560036935707285307424) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1153022671488221232) (lf 1335431)) (node (lf 56628540203047) (lf 5637521452) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386436) (lf 1008926169741606990) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 1153040261258608652) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 3359103) (lf 1153043563551637572) (lf 13624369291)) (node (lf 3959873587) (lf 1008926169741606956) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1022398488803180558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1153003977911222292) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 963869285364187188) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8486340042399976734772) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1022424878290599968) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 7969930271034297679894) (lf 1040507) (lf 1040507))) (node (node (lf 120956615032972) (lf 125351037091845) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681115941660810297348) (lf 9371972910223507357750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 1022435875822960708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 7231979448788838760480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3277145) (lf 8560226095687728234544) (lf 1613957)) (node (lf 7046766631) (lf 837769590141796396) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 1135032458745249876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593089371192508422) (lf 102263507337260) (lf 8191327260602071187536) (lf 9961593089371192508422)) (node (lf 3825639445) (lf 1135006070465789998) (lf 3825639445) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 1022405086275698708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 8191102047635353419796) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893717) (lf 837769595309211702) (lf 5972893717) (lf 5972893717)) (node (lf 483381) (lf 9298122882434240004148) (lf 483381) (lf 483381)) (node (lf 140202833862871) (lf 1022435873675477028) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529086) (lf 7969714100451206758426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966546575) (lf 138547391594580) (lf 14966546575) (lf 14966546575)) (node (lf 98531217821735768226848774) (lf 981886979388637242) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 1044959922079203408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211553) (lf 1153040262600785952) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3457381) (lf 990906279579484216) (lf 598057)) (node (lf 15637881001) (lf 1008908577555300396) (lf 15637881001) (lf 15637881001)) (node (lf 123709085556937) (lf 9298185953719744233562) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936113) (lf 1153012773601722382) (lf 17248936113) (lf 17248936113))) (node (node (lf 5436219409) (lf 125353386082348) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296204436) (lf 1035930175722176558) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384921) (lf 1022407285433204758) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 7231817313704694988822) (lf 2023639) (lf 2023639))) (node (node (lf 1270064574753816586) (lf 102263641718842) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341871) (lf 8412553067204515938358) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738332016672) (lf 1044959919260631078) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249067233) (lf 990900780007997466) (lf 17249067233) (lf 17249067233))) (node (node (lf 1319057) (lf 1135026961187028997) (lf 1319057) (lf 1319057)) (node (lf 5973352521) (lf 8486511182484352008250) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 140754334580840) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244337) (lf 1153025969217847332) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 990900780813303846) (lf 286731)) (node (lf 99517145063587) (lf 1135033558861054054) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980291) (lf 9298194953222417596492) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 8191102043237306908684) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3473779) (lf 990900782826569796) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 139646433083436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544182333624451366932) (lf 1022418279878557708) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 1153040261392826382) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 138546786975749) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1035953265466703918) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1022431474957811738) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248887001) (lf 990888685111476246) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832378011) (lf 1026932871938015239) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 8412679167994082541622) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1044959920468590648) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178765) (lf 7674638256163890004000) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1153025970023153712) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 139646432821292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 1144037459110920270) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 8191020979543525720078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217707533) (lf 3473791) (lf 8560226107782356140102) (lf 42334217707533)) (node (lf 12550840499) (lf 1144034160575987756) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022408384407977998) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 8559982885914686996500) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238889312262) (lf 1026919677798285319) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 9298077846437966217268) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 124809335013408) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089211) (lf 8560262110191096102934) (lf 2089211) (lf 2089211))) (node (node (lf 12819112091) (lf 138547391594574) (lf 12819112091) (lf 12819112091)) (node (lf 125907840344261) (lf 918836584202731578) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 140752723673156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 990896382364074016) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3440987) (lf 8560262124484747264048) (lf 319495)) (node (lf 3825606697) (lf 963870381587218476) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784527) (lf 8265123247394833252438) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 6125039686479826386958) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956875) (lf 112155286667271) (lf 140752254009424) (lf 9731956875)) (node (lf 101716973740197) (lf 100061195714606) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1022418280415428628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 990896381558767636) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 981884783385329718) (lf 10268893333) (lf 10268893333)) (node (lf 8389091381) (lf 9371927873127721943092) (lf 8389091381) (lf 8389091381)) (node (lf 14967070935) (lf 140752723410980) (lf 14967070935) (lf 14967070935)) (node (lf 141304358756543) (lf 7969732114849716273178) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966841495) (lf 981902375571374166) (lf 14966841495) (lf 14966841495)) (node (lf 1035937878814244998) (lf 1144016568389894202) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563297027211302) (lf 124809335472216) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1153043561135718432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3424615) (lf 1153043562746331192) (lf 1253511)) (node (lf 3959808043) (lf 1144016568389681196) (lf 3959808043) (lf 3959808043)) (node (lf 14027432081) (lf 9371972933313251541088) (lf 14027432081) (lf 14027432081)) (node (lf 15906709681) (lf 1153018271159943182) (lf 15906709681) (lf 15906709681))) (node (node (lf 14026940559) (lf 138547391594540) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1135019264605519918) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1022418280549646358) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 6789122477532624715798) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269907) (lf 981886982408585274) (lf 1269907) (lf 1269907)) (node (lf 69823216672815) (lf 7896125297933001785398) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212065) (lf 1022424879364341808) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105569) (lf 8560262112390119358490) (lf 2105569) (lf 2105569))) (node (node (lf 15100813465) (lf 1026943867054456839) (lf 15100813465) (lf 15100813465)) (node (lf 14027399367) (lf 9298185936127558189114) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 1152999579327774732) (lf 15638257893) (lf 15638257893)) (node (lf 3473717) (lf 140752253648932) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3440973) (lf 1153035864956862502) (lf 548899)) (node (lf 1026913085091496068) (lf 1144052852273938437) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 125351037141070) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 990888684440387596) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3187075) (lf 8191291225207982391364) (lf 9597722763)) (node (lf 3288719377) (lf 125351037141036) (lf 3288719377) (lf 3288719377)) (node (lf 12544308436063486509076) (lf 1022425976460066828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811091) (lf 1153043559927758862) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 139647037456430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1144052852273938478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139103322218715) (lf 140752723329050) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153056760913527000) (lf 8191183113528157863958) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805747853) (lf 1135019264605519877) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 9445746396616225063072) (lf 1022431477373730878) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293453) (lf 8560081971703559094304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7969885249331675054128) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 98961281417260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1144052852273938510) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 6051207674188580175886) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270128132100) (lf 98965106622469) (lf 8560262136579375169606) (lf 9887797121270128132100)) (node (lf 12282388643) (lf 1035953265466703916) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 1135006070465789957) (lf 14429905047) (lf 14429905047)) (node (lf 3959840795) (lf 1144013269854961716) (lf 3959840795) (lf 3959840795)) (node (lf 69825498701903) (lf 140754333990944) (lf 69825498701903) (lf 69825498701903)) (node (lf 1711436586065756268) (lf 140752253534230) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595735) (lf 117656804573268) (lf 14966595735) (lf 14966595735)) (node (lf 1026932878448541828) (lf 9371864826031473524794) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705543946405) (lf 124809335324742) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 990899680899006496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3375457) (lf 140752253747248) (lf 1368199)) (node (lf 11879653543) (lf 1035927976698888236) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465358) (lf 9371954913417183887446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7969714093854136991758) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 5637505029) (lf 140752254074968) (lf 2214731791)) (node (lf 134702591025317) (lf 1144014369366392878) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 1022431474555158548) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 8191291198819703324692) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1135007170581987382) (lf 10805780629) (lf 10805780629)) (node (lf 1024045) (lf 9298185932829023305780) (lf 1024045) (lf 1024045)) (node (lf 1843297) (lf 1022421580158320678) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 8560036932408750424090) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619568790) (lf 1135024762163740677) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1646665) (lf 8486466146488078221370) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 140754334449752) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 7010555471708161441828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3228009) (lf 990900782423916606) (lf 1253509)) (node (lf 26941055131685) (lf 981896874993221676) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 9298194966416557129828) (lf 1728595) (lf 1728595)) (node (lf 17248886993) (lf 7305793436785970806798) (lf 17248886993) (lf 17248886993))) (node (node (lf 11879587985) (lf 139647037456428) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 126450682937390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388194831515674) (lf 1022435872735952918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249001705) (lf 990879889018322966) (lf 17249001705) (lf 17249001705))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 17114325175) (lf 9298077847537477845046) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 124809335144496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 1153043560733065242) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 1135030260460388448) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 1153003977374351372) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 7305703377987562766374) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1153043561538371622) (lf 1335429)) (node (lf 1368103) (lf 98959536537644) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1008923970718318670) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 990896381021896716) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3416479) (lf 8560262135479863541828) (lf 10403045515)) (node (lf 3691421747) (lf 1008923970718318636) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1022439170599796748) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 6051207677487115059220) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 837768495797583924) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 837768491972378676) (lf 3825655861) (lf 3825655861)) (node (lf 16980353243) (lf 1130500274231050272) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760108089528) (lf 8191237156723686408214) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 87971266199692) (lf 9060384846) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 9298167919530025418806) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 140752723623998) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 7969822190140798730272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3490135) (lf 1153030368069730352) (lf 565253)) (node (lf 1384489) (lf 1008905279020367916) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 1135026961187029076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941733) (lf 7969669057857863204878) (lf 1941733) (lf 1941733))) (node (node (lf 13758505101) (lf 138547525812229) (lf 140752253927494) (lf 13758505101)) (node (lf 6863008549520194945170) (lf 1144040757645852716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 1022439170734014478) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 1135006070466052148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 1022424878559035428) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153060609606910172) (lf 6493974574551758274586) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10403111055) (lf 125351037140999) (lf 10403111055) (lf 10403111055)) (node (lf 56630687948871) (lf 1008908577555464250) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 140754334302278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 8560226086891635212320) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204817) (lf 3514795) (lf 7969849224932702535736) (lf 204817)) (node (lf 12416524453) (lf 102259816349740) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 9371981935014948159574) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248936169) (lf 6125057700878335901710) (lf 17248936169) (lf 17248936169))) (node (node (lf 3288473613) (lf 119852807585797) (lf 140752388325470) (lf 3288473613)) (node (lf 1098979476296319140) (lf 963872580610506798) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691792317210304249880) (lf 1044959918052671508) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798647) (lf 1153043560330412052) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 918836583665713157) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 837769591484006454) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067261) (lf 1153018271965249562) (lf 17249067261) (lf 17249067261))) (node (node (lf 6509830169) (lf 1008926172358901850) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 8486484160886587736122) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 17181925596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408175) (lf 8191147092427720228900) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3391851) (lf 990910678028714046) (lf 1384593)) (node (lf 3288702989) (lf 1135019264605519916) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 1022395190134030348) (lf 14698602707) (lf 14698602707)) (node (lf 1153052362330144976) (lf 990900779202691086) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1543675923) (lf 102263507337262) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 138546787287086) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 1044959918186889238) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577798329) (lf 7231862349700968775702) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 516129) (lf 1135007169977630774) (lf 516129) (lf 516129)) (node (lf 123709890961569) (lf 140752723509296) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 8560027928508030550048) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 1135019264605585484) (lf 15638143177) (lf 15638143177)) (node (lf 1908937) (lf 7010483400919983849484) (lf 1908937) (lf 1908937)) (node (lf 3506491) (lf 8560081975002093977638) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 1153025969352065062) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1144039658604183652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 8412724216084984234060) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 7231862344203410636812) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3359091) (lf 1153043563148984382) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 123151745400876) (lf 34637770743823) (lf 34637770743823)) (node (lf 981902380672499858) (lf 1022407284762116108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153051262549885104) (lf 1153035863346249742) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12013707411) (lf 123154362794030) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1135026961187029038) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1022421579353014298) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443580633) (lf 7305658333195195957270) (lf 16443580633) (lf 16443580633))) (node (node (lf 120409073868939) (lf 963882479503720524) (lf 120409073868939) (lf 120409073868939)) (node (lf 466977) (lf 1135007169977679926) (lf 466977) (lf 466977)) (node (lf 123709622460577) (lf 1022431476971077688) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 6789194540624220913696) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3211601) (lf 7674701315354766327856) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 119852807602220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 1135026961187029070) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 140752253452300) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7969930297422576746566) (lf 7453250302387237781643)) (node (lf 3691405347) (lf 1026940568519524396) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1022401787338113038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 5903651739295679725588) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 981883683873701940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 9297996781644673400884) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520908) (lf 1022425977802244128) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007707) (lf 8191291199919214952470) (lf 1007707) (lf 1007707))) (node (node (lf 120957017686156) (lf 125353386082382) (lf 120957017686156) (lf 120957017686156)) (node (lf 112713432342723) (lf 9298194941127789690934) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280644) (lf 124809335308356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 7305766425083811184672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3342681) (lf 1153035865627951152) (lf 1105927)) (node (lf 3288670245) (lf 918834384642424876) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784583) (lf 1135033558256894036) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 6493947546356924235790) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723237347941498886) (lf 102263641554988) (lf 8560262142076933308496) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 837769590141796398) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1022407285298987028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072821) (lf 1153012774004375572) (lf 2072821) (lf 2072821))) (node (node (lf 3825475609) (lf 100064618463286) (lf 3825475609) (lf 3825475609)) (node (lf 483373) (lf 9371909858729212428340) (lf 483373) (lf 483373)) (node (lf 15101321431) (lf 124809335046180) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 8560009910810986151962) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841499) (lf 138547525812308) (lf 14966841499) (lf 14966841499)) (node (lf 127008023060679) (lf 1008908577555513402) (lf 127008023060679) (lf 127008023060679)) (node (lf 65427854647335) (lf 140751447810128) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244321) (lf 999920074293493792) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 990910677626060856) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1026922976333217836) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 9298194960918998990938) (lf 14027432137) (lf 14027432137)) (node (lf 16040730801) (lf 7674638246268285353998) (lf 16040730801) (lf 16040730801))) (node (node (lf 9731956877) (lf 126450682658821) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 1135009369000722478) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1022408384944848918) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 8559982887014198624278) (lf 2023607) (lf 2023607))) (node (node (lf 1270064576834265106) (lf 102263507550266) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638576148527) (lf 8486340043499488362550) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 140752723427366) (lf 123710025212121) (lf 123710025212121)) (node (lf 2105597) (lf 990906277566218266) (lf 2105597) (lf 2105597))) (node (node (lf 1843361) (lf 1135026961791287386) (lf 1843361) (lf 1843361)) (node (lf 7047094345) (lf 9298167921729048674362) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059530792) (lf 5903597691702104670220) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3309873) (lf 1153030367264423972) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 8191246172719034187814) (lf 548875)) (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 9372081008709192351820) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 6789194529629104635916) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 3506547) (lf 8191246189211708604484) (lf 2885787659)) (node (lf 1450033) (lf 117653516222508) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 1022421578413490188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 999920073085534222) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 138547391594542) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1135032458745249838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1022435873004388378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248886969) (lf 8191147084731138834454) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403094669) (lf 1026932874287022156) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 140752723574840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 7969786161343779700768) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3375445) (lf 7969876242132420296752) (lf 1335443)) (node (lf 127005875314855) (lf 819754091852234796) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793849485) (lf 1035953265466703950) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 1153002877996924942) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 1153035867104346182) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 1026943867054456876) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1022413881966198798) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 6051252713483388846100) (lf 2056371) (lf 2056371))) (node (node (lf 12282175639) (lf 1026919680147488820) (lf 12282175639) (lf 12282175639)) (node (lf 833265998702641304) (lf 9371864822732938641460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825498701915) (lf 1022439171941974048) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 1153040261929697302) (lf 2056411) (lf 2056411))) (node (node (lf 14966595739) (lf 138547525812302) (lf 14966595739) (lf 14966595739)) (node (lf 918844288368394372) (lf 8043699252721969889338) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 140754334285892) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 8191210140623480274976) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3473755) (lf 1153040263674527792) (lf 581639)) (node (lf 7046832169) (lf 981884780365135916) (lf 7046832169) (lf 7046832169)) (node (lf 43435743043599) (lf 9298140915524447191126) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 6493974567954688507918) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174434898054) (lf 5234851845) (lf 8560289163674697580624) (lf 79174434898054)) (node (lf 101716973740181) (lf 981884780365135918) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1022421578950361108) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 1153025968144105492) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 1008906381149601846) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 8412724202890844700724) (lf 8389091373) (lf 8389091373)) (node (lf 17114587355) (lf 140754334023716) (lf 17114587355) (lf 17114587355)) (node (lf 140204310257855) (lf 6494001596149522546714) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966841487) (lf 1008923973335646294) (lf 14966841487) (lf 14966841487)) (node (lf 8486466154191170060422) (lf 8043744288718243676218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 1022439175700070488) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 6494001601647080685604) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3457383) (lf 990899682912272446) (lf 1384583)) (node (lf 12550758563) (lf 112155421147180) (lf 12550758563) (lf 12550758563)) (node (lf 15101206729) (lf 9298194964217533874272) (lf 15101206729) (lf 15101206729)) (node (lf 17248919761) (lf 1153022669206519822) (lf 17248919761) (lf 17248919761))) (node (node (lf 10805715085) (lf 138546786959367) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 5637783598) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 1022424877619511318) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 7010483406417541988374) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269899) (lf 1008908580172857402) (lf 1269899) (lf 1269899)) (node (lf 12819325111) (lf 8043699250522946633782) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179345) (lf 1022425978875985968) (lf 123710025179345) (lf 123710025179345)) (node (lf 3187075) (lf 1153040262198132762) (lf 3187075) (lf 3187075))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 1908967) (lf 5903624713299868942348) (lf 1908967) (lf 1908967)) (node (lf 3408183) (lf 1153043561404153892) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 8560262118987189125158) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1144052852743716988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 981896882577490058) (lf 126450682986574) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056429) (lf 8191147079233580695564) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 3219847) (lf 8560226106682844512324) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 138546787287084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1153049057485979662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 819754097153851444) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8486322028001467220020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1022407286104293408) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913526968) (lf 990896381692985366) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14832378005) (lf 1135019265209892940) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1022435875420307518) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 1153018272367902752) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3359063) (lf 990900781484392496) (lf 106501)) (node (lf 8486322021408760414342) (lf 98961684070444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793800333) (lf 1008923970718318676) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 7231799294908138962958) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270329483268) (lf 100064618266629) (lf 1153040265150922822) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 1135032458745249836) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 7969714097152671875092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 1135006071070359604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124557991190806554) (lf 981883680853753908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 1022408385884373028) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131228) (lf 8560289131788860375062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819112079) (lf 119855827861588) (lf 12819112079) (lf 12819112079)) (node (lf 1026932878649892996) (lf 102260219166778) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229124) (lf 1022439174492110918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 990900780410650656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8560289146082511536176) (lf 1630343)) (node (lf 12416524455) (lf 1135007169977434156) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 990879888481452046) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 8926167084) (lf 8560289168072744091736) (lf 3288473615)) (node (lf 134702591025301) (lf 918836583665713198) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 1022435872601735188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 1153035863748902932) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 1135007170716205110) (lf 12416393365) (lf 12416393365)) (node (lf 8389042221) (lf 9371972909123995729972) (lf 8389042221) (lf 8389042221)) (node (lf 53332690018385) (lf 1130507971215212582) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099197104318) (lf 7231916395095520575514) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581619568782) (lf 1135024762768031830) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 124809469722718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 7231916400593078714404) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3260777) (lf 1153030369009254462) (lf 1384581)) (node (lf 24741897609229) (lf 1008918473160097836) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 9371981942711529554020) (lf 5839167571) (lf 5839167571)) (node (lf 17248886961) (lf 7674728318260832927758) (lf 17248886961) (lf 17248886961))) (node (node (lf 14027071633) (lf 98964972404782) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 138546787237934) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 124809334931478) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001689) (lf 8191075027137100775446) (lf 17249001689) (lf 17249001689))) (node (node (lf 12550627467) (lf 1135009369000722437) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044470) (lf 100061195911222) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490593) (lf 1022439173015715888) (lf 141302345490593) (lf 141302345490593)) (node (lf 3449251) (lf 6493992592248802672672) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 1144037459110920197) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1135019264605536332) (lf 15638012101) (lf 15638012101)) (node (lf 1908965) (lf 6051252709085342334988) (lf 1908965) (lf 1908965)) (node (lf 3178809) (lf 7969786164642314584102) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 7010591507102250238000) (lf 1597573)) (node (lf 30239724216359) (lf 100059182383148) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 1035945568885194830) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056431) (lf 1153025967607234572) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 3441021) (lf 999920076709412932) (lf 11476787339)) (node (lf 3959857203) (lf 1026938369496236076) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1044959917515800588) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007251) (lf 7231799298206673846292) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 918833289090400308) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 8043618184630142189620) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 1022418281220735008) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153055660596461752) (lf 8560172038198548529174) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 990879889287708812) (lf 117656804573262) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55531042086981) (lf 9371954895824997842998) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 140754334236734) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 990893083829141536) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3178841) (lf 7969930285327948841008) (lf 1155205)) (node (lf 2751782949) (lf 1026919677798285356) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1035951066443415636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072813) (lf 990874390923231246) (lf 2072813) (lf 2072813))) (node (node (lf 918813498284261508) (lf 9060073516) (lf 8560289158177139441734) (lf 918813498284261508)) (node (lf 1482805) (lf 1144052852273938476) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 1044959917650018318) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 1153009475469443092) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 1144013269854748679) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 1144013269855010868) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195735) (lf 1130511269615927332) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054703836) (lf 7010483408616565243930) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12819062935) (lf 125353386082388) (lf 12819062935) (lf 12819062935)) (node (lf 98530627489893313900199942) (lf 1026922976333381690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1022435876628267088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 1153035864554209312) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335889) (lf 3375461) (lf 1153025970560024632) (lf 335889)) (node (lf 15637749925) (lf 102260219002924) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 9372081014206750490710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040927441) (lf 1153011674090078222) (lf 16040927441) (lf 16040927441))) (node (node (lf 5435957261) (lf 119855693643820) (lf 140753059414120) (lf 5435957261)) (node (lf 1098979476296319124) (lf 981886979388424238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272279) (lf 140752723279892) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 6051225692985136201750) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 918836587491065914) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 7896044233139708969014) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457315920) (lf 1022435873809694758) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 990896381961420826) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509830161) (lf 1026940570734198874) (lf 6509830161) (lf 6509830161)) (node (lf 5436416069) (lf 9298140900131284402234) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 1044959923018727518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 8560081973902582349860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3457387) (lf 1153040264614051902) (lf 1646737)) (node (lf 3020201997) (lf 1144026463994478636) (lf 3020201997) (lf 3020201997)) (node (lf 14430134467) (lf 1022398488668962828) (lf 14430134467) (lf 14430134467)) (node (lf 1153052362330144944) (lf 8191246159524894654478) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1812111379) (lf 102263641554990) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 139646433132590) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 140754333909014) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577667257) (lf 7674584207470803320854) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 4228325425) (lf 981884780365381686) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474257) (lf 140749300523056) (lf 141302345474257) (lf 141302345474257)) (node (lf 3383707) (lf 6494001599448057430048) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1135032458745249797) (lf 12013854883) (lf 12013854883)) (node (lf 8560262142083443769540) (lf 1144026463994544204) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908905) (lf 7674566187574735667212) (lf 1908905) (lf 1908905)) (node (lf 3522875) (lf 1153018272770555942) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 7305793449980110340134) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1144039658738401380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521091) (lf 9298167931624653324364) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 8191093036038052151308) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3391859) (lf 1153049060707205182) (lf 1138699)) (node (lf 34637770711055) (lf 125351037091884) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 1022408384273760268) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 8191327224318187470862) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 125353386082350) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1135030259721961518) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1022424877887946778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16443580601) (lf 8191102048734865047574) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805797013) (lf 1008918475777507404) (lf 10805797013) (lf 10805797013)) (node (lf 401441) (lf 1144014369366638646) (lf 401441) (lf 401441)) (node (lf 141302345441441) (lf 124809335210040) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 7010555469509138186272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3244369) (lf 7969849220534656024624) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 125351036829740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 1144034160575987790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 1153043559793541132) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3408255) (lf 990906280519008326) (lf 1155085)) (node (lf 3691405331) (lf 1035947767908483116) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 1022405085873045518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 1008905281637974068) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 9371783757939645825076) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1022431475360464928) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 8560226081394077073430) (lf 1007675) (lf 1007675))) (node (node (lf 10805797015) (lf 126452897726542) (lf 10805797015) (lf 10805797015)) (node (lf 125907571876035) (lf 9372080996614564446262) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280612) (lf 1022439174357893188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 7674701306558673305632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3359067) (lf 990910677089189936) (lf 122887)) (node (lf 3825541157) (lf 100060793061420) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1144040757645852756) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 8559982882616152113166) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863934074886) (lf 112155286667269) (lf 1153040265822011472) (lf 9961593105863934074886)) (node (lf 3557072917) (lf 918834384642424878) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1022408384810631188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 8560081965106489327636) (lf 2007269) (lf 2007269))) (node (node (lf 5972959257) (lf 100064618512438) (lf 5972959257) (lf 5972959257)) (node (lf 1024059) (lf 8265123228703135580212) (lf 1024059) (lf 1024059)) (node (lf 17114603743) (lf 1022439172210409508) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 1153009475872096282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819030159) (lf 139646433132549) (lf 12819030159) (lf 12819030159)) (node (lf 127008023044291) (lf 1035930175722389562) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 140752723771472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 1044956070567280672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3359079) (lf 999920075904106552) (lf 1106053)) (node (lf 3154485291) (lf 1035930175722176556) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 9372081016405773746266) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 7969786151448175050766) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805715087) (lf 126452897726508) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796967) (lf 1144016568389681198) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 792716004433461270) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 6051252714582900473878) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265098) (lf 102263641767994) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 69823216705591) (lf 9297996782744185028662) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 140754334040102) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249050849) (lf 8560226083593100328986) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813465) (lf 1135026961925505114) (lf 15100813465) (lf 15100813465)) (node (lf 7047159881) (lf 9371954898024021098554) (lf 7047159881) (lf 7047159881)) (node (lf 1621353596925313064) (lf 6493893502061884063756) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3375413) (lf 1153035864822644772) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 1153030367398641702) (lf 286739)) (node (lf 125906229469349) (lf 1144040758115811430) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 119852807913550) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 7010555458514021908492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 3252619) (lf 1153030369411907652) (lf 1812062219)) (node (lf 3288719405) (lf 119852807913516) (lf 3288719405) (lf 3288719405)) (node (lf 102762974708232082422267924) (lf 1022424876948422668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 140752253468686) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 138547525812270) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1144039658134208558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 124809334964250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248755897) (lf 1153018271696814102) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832328853) (lf 1035940073407561804) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 9298122883533751631926) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005126304) (lf 140754334187576) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244301) (lf 990888685782564896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3424597) (lf 990899681972748336) (lf 1597587)) (node (lf 127005875298467) (lf 837768490630152236) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 1135032458745249870) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 990910678565584966) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 1135030259721961516) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022421578547707918) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1035926879268028468) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1035926877187457076) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 1044959918857977888) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056379) (lf 999920073622405142) (lf 2056379) (lf 2056379))) (node (node (lf 10805764239) (lf 139647037456462) (lf 10805764239) (lf 10805764239)) (node (lf 8412634141899923931268) (lf 8486421110491804434490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1022431477910601798) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 8560145022098342395936) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3490139) (lf 999920075367235632) (lf 1171591)) (node (lf 7046897705) (lf 1008906378532012076) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 9371927891819419615318) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 7010483402019495477262) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 8926117932) (lf 1153043564356943952) (lf 1187857)) (node (lf 99517816152213) (lf 1008906378532012078) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1022424877485293588) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 990899680093700116) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1035927978913873974) (lf 12416393367) (lf 12416393367)) (node (lf 434221) (lf 9298167918430513791028) (lf 434221) (lf 434221)) (node (lf 17114587351) (lf 1022413883576811558) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 7969741122048971030554) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 855771900466610318) (lf 1026938371845161046) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035945575462789254) (lf 8265105217603160948794) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 7305658340891777351716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3539303) (lf 8191237178713918963774) (lf 1646727)) (node (lf 12550758539) (lf 112155823800364) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 9371981940512506298464) (lf 15101206673) (lf 15101206673)) (node (lf 17248919729) (lf 990896381156114446) (lf 17248919729) (lf 17248919729))) (node (node (lf 11879456909) (lf 138547525812268) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 117653516173358) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 1022425977131155478) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 7231844335302459260950) (lf 16577781943) (lf 16577781943))) (node (node (lf 1532059) (lf 1026922978682372154) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 8412634131997808754742) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 1022431476434206768) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 999920073890840602) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 9298194943326812946490) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 7674512144379207122956) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1153049058962374692) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 999920074696146982) (lf 1138821)) (node (lf 1026919682161262724) (lf 1144052852273938439) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 138546787287118) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3375485) (lf 1153035866970128452) (lf 11476770955)) (node (lf 11879645328) (lf 139646433132588) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721031) (lf 1022435872064864268) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 5682272796012252938260) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 819754097288069172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 9297978767246163886132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 1022408385615937568) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153056760913395896) (lf 8191210135125922136086) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14832377997) (lf 1135019265344110668) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 9298140897932261146678) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1022439173955239998) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 7010591498306157215776) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3424599) (lf 8191246178216592326704) (lf 172037)) (node (lf 1035927981128999046) (lf 963869282075574316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306960629901) (lf 1135024762163740756) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 7305586271203111387150) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940491) (lf 8926167047) (lf 999920076843630662) (lf 9731940491)) (node (lf 12550824099) (lf 1144039658134208556) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1022435872199081998) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 990879888884105236) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1135006071204577332) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1008905279020630068) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 1022413883442593828) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975724) (lf 1153043560464629782) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966595727) (lf 123154362794068) (lf 14966595727) (lf 14966595727)) (node (lf 1630279) (lf 963872580610670650) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1044959921408114758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 7969930276531855818784) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3473761) (lf 1153043562209460272) (lf 204807)) (node (lf 15637749927) (lf 1144014369366392876) (lf 15637749927) (lf 15637749927)) (node (lf 44535523156041) (lf 9298185951520720978006) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089199) (lf 8560009904213916385294) (lf 2089199) (lf 2089199))) (node (node (lf 5435957263) (lf 9060384812) (lf 1153043564893814872) (lf 5435957263)) (node (lf 134702322458773) (lf 102259816349742) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691760790363645214744) (lf 124809334915092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 1153040261795479572) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 1144014369836744758) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 9298194940028278063156) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1022424878693253158) (lf 53332690018337) (lf 53332690018337)) (node (lf 9408965512754617893054) (lf 7969786158045244817434) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581619536014) (lf 1135024762902249558) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5436416071) (lf 8265123232001670463546) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 127558584336488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3309929) (lf 990906279982137406) (lf 1646725)) (node (lf 3288703013) (lf 1026932871938015276) (lf 3288703013) (lf 3288703013)) (node (lf 6107603027) (lf 9372081021903331885156) (lf 6107603027) (lf 6107603027)) (node (lf 15638077617) (lf 8191237152325639897102) (lf 15638077617) (lf 15638077617))) (node (node (lf 14027202705) (lf 100064484048942) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 119852807913518) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350227) (lf 1022439171270885398) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001657) (lf 8560009908611962896406) (lf 17249001657) (lf 17249001657))) (node (node (lf 14698111115) (lf 1135009369605242938) (lf 14698111115) (lf 14698111115)) (node (lf 516153) (lf 981884780365332534) (lf 516153) (lf 516153)) (node (lf 123709890961617) (lf 1044959919931719728) (lf 123709890961617) (lf 123709890961617)) (node (lf 3482023) (lf 7010501426313609642016) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 1144037459715145824) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 981896874993287244) (lf 14564335817) (lf 14564335817)) (node (lf 15638241481) (lf 6493974566855176880140) (lf 15638241481) (lf 15638241481)) (node (lf 3277113) (lf 990888686185218086) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8191183127821809025072) (lf 1138823)) (node (lf 56628540153895) (lf 102258474074156) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 1135024762163740750) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1153030365653811212) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 3473789) (lf 1044956072983199812) (lf 13624270987)) (node (lf 3557187619) (lf 1135024762163740716) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 140752723214348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 98965106835508) (lf 12147957909) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 8264979113515059462196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305037) (lf 1022421579755667488) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 990900779739562006) (lf 2056315) (lf 2056315))) (node (node (lf 120957017735316) (lf 119855827861582) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926090784102505085681668) (lf 8486529194683838267446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 1022425980218163268) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 8191183119025716002848) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3211609) (lf 990906279042613296) (lf 1220741)) (node (lf 3288670247) (lf 1135006070465789996) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1135030259721961556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 8191029986742780477454) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 98964972404780) (lf 1153043563685855302) (lf 1171471)) (node (lf 29140480991253) (lf 819754091852234798) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 140752723230734) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 6493992585651732906004) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 1144013270459334708) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862875) (lf 1022425978070679588) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 7231844337501482516506) (lf 2089087) (lf 2089087))) (node (node (lf 14966546583) (lf 126452897726548) (lf 14966546583) (lf 14966546583)) (node (lf 98531217785703672605851654) (lf 1035930175722340410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 124809335406672) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 990910676015448096) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598033) (lf 3391845) (lf 990899682509619256) (lf 598033)) (node (lf 12416589993) (lf 963872580610506796) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502259728) (lf 9298167939321234718810) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040927409) (lf 990883187016384526) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288604689) (lf 119855827861548) (lf 1153049062854688862) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 1008908577555300398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 140754333892628) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089207) (lf 6125012669280108625942) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 918836583665713159) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 8043618185729653817398) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315872) (lf 124809335062566) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2105599) (lf 1153025968546758682) (lf 2105599) (lf 2105599))) (node (node (lf 1297089471455625232) (lf 1026940570868416602) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 140754334498910) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 1153018272636338212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3506539) (lf 999920076306759742) (lf 1384601)) (node (lf 34637904994343) (lf 5637783596) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1022399588180606988) (lf 14430134419) (lf 14430134419)) (node (lf 1071986469257216176) (lf 1153030365788028942) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1812127763) (lf 9060335662) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 981902372551442478) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439131) (lf 1022405086678351898) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985321) (lf 7969732112650693017622) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627467) (lf 112159246368844) (lf 12550627467) (lf 12550627467)) (node (lf 4228325409) (lf 1008906378532257846) (lf 4228325409) (lf 4228325409)) (node (lf 123709890896033) (lf 140754334122032) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 7010510433512864399392) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 990879888347234316) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p32103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc2fe8ddf240617b4396872b0c4e08cc018855109c602141d880ef087a47b2901c7110e561ab4350872f06ba36740e5831306e9480627184e906ea47ce0998312a3e3056c6f1c0f301092126296805100a625e450683130c921b4c4aa89ad06ce10143a488a71136212487789c492e723bc8ff86a90d42187434c867d0cf61c548f8825f01ee25cc6f18085227601542eb91f3141947de01285a108ce15b42bb8997075e26b44e2839d0a7242724b9c9731bc701040218de31a9a168c6d6497381ee1a64350871504be47c4042913b0c3a1aa435085d700aa1cbc8f9834712e547ce6f18d670b8236ea6aac2231aa923be8ff86a90d42187434c91f323ee17d433e867b0b6a1c5412f80f700860214477872f118b0d4c1a388c491df1cbc4bc834511dd47fe350861d0d3217ec33d91fd87ee1c4a8fdc0f5010947de39791f706a647e61a38a64a3ef1cbc5f58345156947ce350872f0d3247c48f987171b1e056c8fac3851a6547ce2fa832b23e62fac1a18b52a3e70cac2fa8b2186a20d1c59051f18d421a64389815d0e2947be1dd89a4a3db14946ed49df8aa2377a4eec9df13ba02128f4c2230e561cbc1ba91e8a3d71f243c051e9846e35523c2c785023222043d3515789b601948ab8842a3cf019423091e58f06223c41351e384be0a5a3e5c88f0f9547860758084a3bf0d746ce51dd82ba02128edc539183d476687886bb0c061cca8ebc47b072a0f228eac2b9056e461a8e9c72b0dce19643a851d18e4e0d9c42c51cf912220da8e6c4cf21a5472e42d8820a393057412f80f701091ff640087fca38f1fc48e2c88310d9470e23c852909d947061dd8db8a37f226c42a516d8b2e45b28dec6d30c921d028ddc6230d5e143243dc3bb0b8d1a4e424887b0d2546e639790e5067e439c15b82b923151ee644987b8a36f455c03250e58e5e18a4136826f21c9129623c84a4a36b18fc33d51b390fa183a8d8c6570e9d46be374874ea35b1c8436a8744a3131cbc35982b70572462428751ab8e5e142435983408ee71dcc44c51798e4a100c31a9178a35305bc8d25119914a211a3a3c7230e8d0616397826f030a0cfa451c64f0e8d1d5632b87549033446440c48598dae1d123bec7211146229c3be8773112e21248d447798ef221628d4c4f109de180c3458732a2d31cbc1589168a34f148c21f51a58e5e0ac41b6833aa347098414b51a18e5e060c8bf44c98de204cc18b44c389921a9426147438ca21c8c36b836b0e85467e391873322c2467639186d30c921d0a2e5c5970b95466e12b82510b6d1a4e27686930c1d21e63be88790c1d46662a285908fb7183c144887b11361f6a8cbc59b0b3e08ca427c779109d4656397873ca32718d48c8c5390e46463c39988970efa211c4519104a31f14e4202864f0e461a1c3458741222e13b28c6c89b1091462e2099189882200ca8c3c40f081600ca8c2c741222f445c4245183a2e222a28c0c59d0b3e00ca8bfc47b0a96143a8bec6d50a761d0240ac883102945ee0bd817f00651db63b68797018545e645387731092228c3be88970e661a2c27651778e461d0a8bac6f102660c428b0d16111450a2e2cb860f10f61dcc3ed8869114e0a2c2e5844f0e911f8635984ca8ef71dec3f047778e461dda3bac7230e9222a43ba87ef04d60a8c8b5917387060bc28b8c89110d545be1358288a1e743cc307516d8776172a41cc86d110620e23bbc26706c61dda8b5c74922ba0a223efc60f109a220c43e47778e9222ac3bb87df051e0a228b4c36d0671459e23a84a2a2cb11ec378854b0266132a3a0c7230e81204642388a51021458e4239161914a225a8afc8830fbd45763ef88831155456e0808120a2b3014c118515791021e128aac38f0795454e020825103ea0852171c2fd06590b6616c869f05c545463d1914f912a1f0a0b3c47b0a1105960b3800902c93f0608381050d693eee15583389f6f3eec7e083e51f6d3eee1f383e31f75453601f8155010944de2e783ef226d452e2cd85d10c5545260fa8212a28f1b2416e514380aa450a8a2cfa507b63eba8a1c393079145061f483eb08713e0e11f824d1f0544de0299136a27f09341248f74a27b002c0008277040944ee0298255010944e6206862aa26f08d401883cc9d7b01541f780849d733af43a58eb8a26b166c39586e70d6944ce19691318d920b82897c19305c11f2644a87c8a25b094402981f5046944ae0298253046d2026449880888c7118c04251298e5219043658736a24f01e4274487f902e183c3bc887ea24b0edc891c475099e128a890c6e309c2130288fc17d030200ca88ec47b0e5a143c20883ca8ff31c8c15186d7066a1fe43a1511ba202157288cc8a510a5445e3b988a6884b11642008424a1c7438c287511588b2158287ec5950d8218cc87e511382661312888c2ab05c1443e267855ca21b16642da510b8f62223c3cd51098de21ad2883c72d081a1432882c7230c9e10143a0869109d9440e1f98712a20343ac42950ff875200ca3fcc8a711361fe287ec2030b5543ee22c855ca1f31c8c42388490efa1dcc44b88a70e6617fc3a050f78e461944133874321eb183c45390f3913621ea878c72521df11dc27650ed871e0fa436383b0a1d7229445150e98ef222b2873c50d0d660cfa872c50d21c712042418032a1c314bc20083bb08a1) (ReplayFast.packedGroup 6 0x396c7e7844d0515183e2cc860e8d2721ac448881c8c1f1b1c2fa85b4853b1cbc38f872b0e5a23bc4b985df0bda0a74356879708aa183c23386928f2f00f40218627087a1e5c4ca46ad853a00f402189730bda23bc39586270e5e18bc35c86ad087a21f43cb898f12ba0d748cf487d868e25ea356c8ef0c5e0a7401e804112e61cb433b887d12ca1ab243ec03d00821cac4b288f08d5b233c8c888dc8d2716544f28a1512ee282c47589f1135609a436986490c6614b420286931136206c43488a708a617243a482871219183e2f685950e5a1cac38f872f119218c435689e5142a25dc50588eb080609a4324860f10fa220c42689ab138614e487746ad8e5e1ab446a48639106218a4b2cd7f1a9a09e465048c992ba26541a688c891ab25941a688d48d5b00fc01e804100861ab434c839d1922334469e827d058e0b8445f47979b9236b420f8ca08edb011c3b645c78c92171a3c1c88f0f0601923c6c45f0d434794032429d9bbe1a6435091ff12e617f430e8c230d0223bc14e8c53241a17b4699878d0e221e5a66fc06523d60812420c861112222723cbc3851b1d1e366e486990d42483469980e10e2e374c1f181470ab6117c4138823104a223c449889510821e5c3c684db09b2125467e83cd071e36b401d839d090e337c6ed914d033203a46508cc1011202ba67ecdbb009a126c67e814f010a03bc0748ca1198202240614ddf8d321a848ff89730bfa1874611868111de0a74629920d0bda372469980e11bbe1c5c6e983e3028e156c90983cf23da36ec074804d010a45340a78cdf241233f2909cdc91ba60f8c35586a1092a1364420888f104e118490991ed098e03a490ac14f0109484e20b83cb22aa00ac6d6841f194203bc05e4ddf9b92484c271808501d233048f6844b095a377a909cdc90e5a1cac1e791ed1b7603a422280851bbe139c2a85211a42a1362906d1f11ace1c5a904c0fb093613640939207907a1eb644987ac9bc7139c0424d9da38a21326b3c1591bc5314e317804f00aa314c3888d6723da3672443c89b110e1a528f6cdc91b76111c6604d9d8d56014402a86a1098e26746e9849b1b75359e0288cfc98a7014c028872d0e561ab4350831318a633f46b382ed1b1d359e0298d6698a7252c4a2919112b1308e4b991ff18a61a8434c8c230e2e19dc2fe8d7f23da02140ac83271b3a34ca3c2c78500c947de0ef92130f613676395872f06ea0e046ce51ed9ba635fc35586a100a2013c029805519fa33046b38dbb098e0a0424d89029897312c08c883f0f4722543d14c5388de47b2625c3df09b530ae03280ad184f21243c04c238cee1c4461180f51b1e309c6bf4c238e2219dc2fe8d8f1afe308c042815b184f0e246994c23809e014c02886a10d5a0c4c6c78d7f19fa33046b382ed050223e2610c0fb024d306e60d85290a5614b46104c1b983630ac29a8c52983714dc29c8c1a9833308c29d8c4a93bf313c2978c26894b14c42998c18853b25cc2f685fd0bbe23bc8ff872d0e561c7c35686a10c3a1a642528681053a1c5c90491f7243a481c8f6808509c6277a8f6c46b0e5a47b2903d20d0e561cbc1ba85270d5a1aac35092110266132c1899207079548866388c5f0a6e31428a7d14f0f194876273920388de02128fbc59500a2014c4f38a19141a0c4c8fb86490da6243c4aa89f3044614b490185c8a41b48246ce429d853a4826395872f23d22fcc1b18ae4a3d30d7490451df86b22e9a6aac2f311521fbe44887ee853b25cc2f685fd11de47fc6aa921d0539355630e84a50d0211bc4b987110bda177c47785950e5a1cac38f86ab0d421cbc6ce91df06460bf49068d551bbe15448f48bf306862d626aac6ab0d42149c2629210853b1c442ca872d0e561c7c35586a10e5e021475e913b00a2279c50c8979141a131c32486d313ae355429b847906461d2449b88a9053a487e36088899122222434a521d864e477a90dc88f108148663e0921791261e5a90ac8412427223c3e252118e5a1cac41b8c67186614d462e51df8e561cbc90844a592e612948ef521186ea3672907c35d06c22d9a906c72f17de0d0c5ab51e98da6192426391e90989480e8c18748a3d3149c1db87492306171a8efc5fd0bda1a8434c871724061cbc9068323225635548ef8bef15ca2d9c1b191e8a3bf1cac397837523bd3556395872f06ea2834487895506c63552906c72f240b4814534834f164948161a28343147d480e395872f24032fcc8fac345157912964b985fd094a47fc3958a1923ea31c49019201240a0212905c6d9094620e42e3520986b62c4a900c4a50e5647d48ff89730bfa28643978bf30e2219dc2f688ef0b421cb435686a10c4e01e407784e91626376c1ad85251b3a10f490083b1240f00c411952038e561cb46338ddf0a5630ca8fac72b094a1cb463384dd18ba376c2b28ddf23b714d461944a58e5a129426e88371bbe15946ed4849912a1e3241bc8370a6e476a41bcc4d0a763092252c72d0e5e129462f8bdd13ce480c2998c24894b25cc38885ed23fe1cac38f86ad0d421cbc4248c6d094a14e461444a597ca0d745838aaf0da6192426687770e92086c11188a917362244189830f106e048c90084a518a121264b987110bda17f48ff871f0d5a1a84397884923e247d46c752058e5a1cac2718550a40747fc47785a112e6)) (q (ReplayFast.packedGroup 6 0x1ffc407485190a221da3f2c8510fc91f6642887d88f9f21443e7476f912a1dba3ddc8950f751f4644987d08d2b223434a478991161a523c3c8850d2901963c480648f031e1c032477f8f0201923b8c77f00c900563b880148edf1dbc00a48a38e46228a19ac72706691cce39087328e931c8c3a444f18e4a13c227ac72509e913b639284ec89df1c9427744f38e4a13ca2d3c5950b4d16a62ca85a88b5716542d5439380aa0e4a467c59d125d0076395801c908f1cac46747298b36211a14ec7290539452602a91d68eab1cac3aa51378e5646c2877c72b235d43b61289158a1d316648cd509d807e456a804c05522a9401e327917c9f9f1cb48bf41678e5a059a7ddc72f1f753b4e12891489da3095c89b423380a608ca11ac053046908e60298238879b01541e643d180aa0f421e5c05507950f2602a83c8879f01541e747538e561d4a3a8c72b0ea11d3e395874e8eaf1cac3ab423780a608da109c0410425142e396850a8a131cb428443418e5e0d02287c72d0a1d141e39685068a1b1cb428647398e521ce20ffc59f03fd0e662ce8398819b013c06645dd8b36177209ac051026902f601e80bc824300fc09045b78b3216da2ddc5990b75176e2cd85da8bb3166c2ec45d78b36175a2eac59b0ba9084602082108433010410c42158082085210bc041042d0ebe02183ae875b010c1d643b380860eca1d8c04307610ed602183b486731cbc19c433b8e5e0cea19ec72f06790cfe397833e8b7316642dc45bd8b3216f239ec7290e791cee394873a8e6f1ca439b47358e521cd2668c72119a123d602088f48c1f18ec3074e5b8e5a46ea715c053232d382602190ec9bc709ec13b8e089bbf027c3154ddb80ca045c3d187809ba70f342ce83950d69372635a81131b5936ee312826f04da1ad423fc47d08fe00ca6d6c6251b5923560a1803b11a936b631180a52301363e18781cb062535361cb8415004e121269ec1a5033e025405e45c98c921722410d0e910410e4e1c983ca9a671a6c3518712922b1b1c2cc85b70e2a096c48a4cfd8d8e17d43894cd18e4a1c8c633497192e2328602a84c2992316542cb8c7288a7100422c845298a741ac1c48fca98971b4c36a8c58984f15148894c239ce20a0480248fb864e23ea505ca0b0a6614c460f4a0b985214ec62849d5a1b23fa42d1909c8b6b1b1c88185b48e3b254c38e4995825e138c4ca49c39f66168c7bc49718dc6130c4b884c4932b1b8c26184c507d625c61ca83ca92a714cc2968c248e3b30a429c8c5e8e371c6c34b871c928324a42c9492f87da0fcc1cc492989ca378a48cc151029e1c5a48ac7130e2a057419648fb864a021247bc6e50bfa0c9438a48f580da008c10a48c99da638ac2238ed0917f0144029831691331b94193812d062121f6875885c903b165c32686db103921b68df8898903b088c2e442318d3a12ac38b40678b36275200ec6df119d006e00e829d0036019c4e186a304622074467887d12a6366a40ec6a306ea46c40dc81c5141508c6464886c80eb10148784067803a270c1a989f1117d006e00e829d1386265440e873f00ce006c03a895310da2324118837513aa401447a834711f523d61a3897104462502436c347123120764ca80430c1e019c00d8075184608c44ea881d06c20d8c47b481d80ce01d400d8231103a27c447a481d903a27c4497481d8ca21b4c8ce88ab110621b44f88929122a088c40e49f1807e01044f84c23919227fe1a988be932b27fc43e86df2362195c4678547038a06e44ca4a0b807e00f40cd499580e200fc01e8017003601d403b819d052e09c434089950c5527fe4ff86df06e2233a4ffc03f008224ec4f8c6c9222127963dc816093ab17b4370884693870d4400e49ab8bda195433e436f86de233a4cac42908e1259623c853709dd207e441881e92a70d8c1ae88fa921b14dc3a048d5890e312a15dc2bb0d692326364896490d7471c4c7401d90d601d4033801d0bda006c119890d1416010446e89350d9225944a982231fa121ae00e85ed1416243432685df0086183c4ff8595053a235446489530db6088c2e4886b11221f744758797851e1e5a4c7c29b06360bc24bdc6210d012326464890d00ea019c00e85ed003608cc50586970d3e1b24383893512f6254c111831b200125ee49a807500ce00742f6801b04660c3c1b6834312ed23264b288c892e70eec8464965807e0104154896491ab0d8c46a86df1429259619182de803b00740208d4b003a010c30789ff1b56168c6f0495d847a358a477cc2700c9007600e86c9126a23761a788ea919324d4021860f119227fa46ac35706c62854467c6570ea1232610188ea908f19542eb428b8a9e46c200ec0430c1e27fc14e828b142a1b7c8d886570e261d4426685270b2a019c00d801d0082010c03a80770a9a153c1b989e513aa26ac1e4890d0462254c23c86530baa282c1dd822324163f3c2d1900685170a2c4d5481d8b2a01040218fd10b92168c804479784ce0a2238fc847114a214c2ae428b851614cc29d89f113aa1ab637184dd0e250a2e021860f13fe01c403a88eb0516282c32a82970cf90a2e319801700ce01c4066890d003601d42df82330516254c3728715069e0c8c49a428b80ee007403385bf07961b4c133864f0e4601041b58223051609dc8b5428b8da6193c391836b0446) (ReplayFast.packedGroup 6 0x16c47bb82c5022e1e9c3c887cd015e002c10452ff87a60f5c1ee8fa524823e8a97ec38f0759031604480c4a5f7022402f92f381864bcc3cc52f98e163ec297ac5831f61173607f8163024e1ec43de45ad87a6347c69083d708ae0f8c1f28fa51f523ebc02a9009071e0f242e68495095212cc2568eed1f5a112c72785ad0d6a4bd40e952f7a5e61eba97ac04300c2017c04d810f019a00cc03c80e901ca0ab40fc8f871bf63ddc13c80b10f1e1ec444181211d6116b62d683b0a5e7212405752f18f721e2a977c6b10d460c4a976c25904294bae16e82e125d3096c10952e78dca0c3a972c139259a03fc971c79b0f62049a970c5b107692c965928345147d4b7e04980bca5bb2f4c1a38c58a5b711e423a8c3aa5b3298c1a98be4a5670d1c95952d786a6297a96ac8410b494b4e17f82fb0e514b4607f8124a59f03540698f8aa59b023c06152cb81c2035c726502d87c60f748164ec1806e00ec01c8ec0a5930f8c6e152c784be4ada962cdb11aba17046e752c381de478a960c78110a2179a95fcf8f208f411c2ad903e8b8f1b4c8ce91830b8d26561f48994a57b07c410252bb8ab6235295cccdb058e352295bc0e9052d4ad635c919ea5670d1454f52b18ab603ec46a4a2f86a60d1c1a88a2ea55f01f414b52ad8e8e44042b052ab8dc61cbc15586c9067e189435a51098e5e0ac488452a9822e4a9e3d187aea4eb0a6c93a52a5849246da951c33b067a1a9c3108750a51718c494552a18806109a947c6e5251d4a7e348860909d90bce18d829b05e54a761919294a53722b445087470e8a17fc3438732a5330ac435a5249899a4922947c6c9251d4a5e3288746a52b0aa48a352938d9a1cda948c2b304654a3e1918716a51b0aa419182da89df11dc277528b873a16aa944c2ab1b763eea943c73322c21d12942cdbb067d4a0e367910ca48f1b1c92352818c1613b293fc093006549f637085dca4f70aac19f527984460a2293bd183103949d62cb86db111149ce155833a9843194c610527184de0cf2300c6010e6549be3c38896a4db1e0c3cd526b84aa08da934c2ab05b9499e3d1877ea4cb1aec8cd9163125d498e0bc91b8a4c305e492f455f8daa133c3a291010abd497e20685190a19497615586b48d431a8422e525b909e22b43a252598c5e1ae439952578a461cf292ac477249544f6206913ca48f1b84923524f8d761b54267924f0abd494e1c883aca1f31b9c32c874e8c0743e427686030c121ccc8b08740a4a31b0c444524b8d76224c87c84ed114e492a927c85510a61dcc875924d8e6617fc3a0524b8c121d02924c5df0e2520d61ce86310d7e11d42448831105a218c41a85a50946177c1db85d4a48f17ac8745243909e13ba874c5d50bb61844874924322b149160fc8210a48707d42db5241871e0f228bed19b08b245f4450523f8c62133c35f8475238f0e742448423102a20c22f9c6e70be648fc389451d8a3a471a91fc6590dce0fb41fd85d4a47b07b42c9523b84ae456291cc155065948de0fe9158a46b463427652338e261b2419652318d76466a917c4cf218548b632086cb0e6916d62fb85b4a457221c4535229873a484a913c6c522d5489612f832ca4471e043ec8224a43b128c8e7884a9e87090c3c14f419e82126c7a14c5398a6415a613c631184d484e873892ea41b229c8c6892ea417147c2c952098a3210e2449d18d0ee6224a8ffc39d099e11d435f8488a3db1dbc3cc51eb81f6479609491d98f5a1dc28ebc5210e71471e3228734a387185c39a51bf8dbe1d3a8ddc40310e942a622c90a8a36716948d8c489235f20cc432519b8c6a1cca8cbc6450a2e1cd2445c4591115456e31a915b22c61cca8bfc81f109945f63bc855ca2d719142918734a2b711e48aac40309d944f62888506a23b096410c5105880a13b2873c48921c720bc42550e18c6a467a6b3c47b0a0d309e1ce85a49843099c4304995871e0f324b2c84f09d924be20190f08eeb0da43ba48a580d6265244dc59724152256236921c91271c848ec48918e5a438a2dac5990b6921ee36c887a8eef19443bb488f80aa4472446c72f21cd1fe629c910486cf0d9c3fc488b8c9643822e4c5970b9122163788c2684631a94118436f8e560dba441c0491841171e2cb85c685171cac145488184be359a43bc72312c921d639291c285c7053c17148598e462162439c245227916962ca85a4822f00dc08b42078072081a104c0390411081601c8204874300ec1d0439f80760e7a1d1c03b074502c601a80b0816700d405940ad806a02b2057c035015d02d601a80b48253012409441278092049a095c049025504960248124823700dc08d40c1808e0302062c0470189030e02380c28193011c06440c7808e031a113c04b044d08a60258228844b012c112422b809608aa08cc03702310efe02683be878301341e043bd809a0ef21e1c04d07851d16391874490bf226c42f4787914a1e1a433c8a510cd20d64528834802b220400a4805910220123ebc8810fad1f3644087cc8f2322043c8485b910221d23cec8810f3920a64408828901b22044064801911e21ca3eac88f0fa91ec644787b08f4b223c3d247f390021fca41dc85b107520ce42d8832902f216c40b4861910646ca3f4c8910fd120be448882e900f224443047ff8ffe201a422c7ff108920ae3ff882a901f))) (q (q (ReplayFast.packedGroup 6 0xf141f783eb07d244b474a8e851cf239742aa85a30ba6121c7168e8f213a0654367859113d5174e003805700b213541d18805108512fe0fe804b1cc6013473f8ed11d2a12fc745892b0102020c09a802d0202174c11a492b897e3a2c0268e7f0096398c7688e9512564e1c09a492b83fa013473f802f005a04041e685d39c5a013473f804b1cc6174434b86c91c121b1c9bd8e791cba121c2d189ba897f013473f804b1cc63b4474a81fd02a204d408086c91c121c243638e2d1cf239b48a983059cba0b142d1892a83fb012c731804d1cfe330465f81fd02a212cc1f68305026a00bc99185d307990c16028830b060a0c0438a85cf1ba507f625f8e590096398c0268e7f27064dfc0258e63009a39fc6608cbf03fa00bc016810b046a12e404183cc83fb05340258e63009a39fc6608cbf026a12e40d881fd1ce208d412982551cd60df4736538380964e1473144bf809a39fc6608cbf271612e49c1804d1cfe012c9bf8e62897312e425f86b4a717012c731938b009a39fc18281fd26fe08d29c5c25304aa39ac1c48e6ca7131f0c3d18116a707012c731804d1cfe4e147689383270f053c38d538586160c0438b5383826a3b44016871b2703095411a537f8b9e174c389509d829642729bec1f504214dee10a915304ba175a9bcc2b704da0ce291dc5dd247617529bbc5bd04ba44329bac0ef01ee10f29b9c6f70e061ad28dcc1790a3246e29b8c6710cca18aa288c40d0a22142a9b7c18326da0d028c4c6b323114db6314826d04de22422d2c39d0b49492e23b853924954dae2068506a6d3071419f536780ce26ac9b2825326994d9632a85ed0cf54d8e3ce87bea6c318f4949535f8daa11e4301468588f24d6a341c6850c221a0a9aec63f08ce19ea43dc59710f5140e35984f70a0643941a0535b8e66458c88253598e3e44128c4c50f08264622486c6d512194d5e28191b8a5331b9494c5355880211429a9d1a1030618a41a052998e5e4a629a8c233061d4d3e1b09176a27b096414b453d8a7a44f29a6c0f7052d4d2e2f486550cf54d2632b90eea68f218c42645a58b4a108c40bc81710c9440e1da83f522054d1629f874ea6870fd41da53418776401c29d88ab103e114299fc3bb11354cf615486b4a67707d48ac53398d4e0b6a99bc2af023a0b7299ac6a50e314cce2e090dca663055c274532f88f6497a944c72f25114cb635d8732a65717f400d8084a6531c1437c86b4a64f0a1c1125325826a4c8e086810b0d694c760088009088e030c1de879f901e1e7a221d31d0ee110ee308861f087910de2218617087510b621b842d0c554c8615682b306594c7e15b826d067d3e8e1ea838d02323e8c1cf531d8f5a049298dc6690cba18aa98cc2d102414c5e36785bca623203c3db530d809a012479047e58f021f9414a530786c60d6c1af8b68a5fb156c86b47ff873e1ffc3ca523387f20fdc041808124654bee041807f09d14be6092800f04494bde08b92df868605828a2c1710a113e9e1f783ce95df126c5774fa58c22187c21f4fa38ffe1eaa727d053032a3b223f0d02b06ee408a3b6c08f0ed916ce1ed87828b5b0aa497344c98de204cc3f084c8862b1b3439e430d862a1a9c18642cf828603ec24d812880c70f4c1678f8700c603dc7d383d707ba3e947d1838f075a105c1678f8700c603dc7d383dd1f4603bc6fd80e91c9e02242d692fa80c70b3c7c380631f460f841ee8faf0cee3e9a031c2cf1f0e018c02185b31f4e0f5c1f28fa51f5e098475e45b39f564c1c7d483d30aee10bc23844a9a38a1e22167c2cf1bf64be425444b181ca4b7a254c3d31f5e45141f283e11f4e3e8c21892fc859f4c1c7d483d31a3e3484053930d1eee01041678eb125f23ebc8a283e507c201547d38fa3071e0ec41d685b3082e10bc1e484b109521ad40fc92f71c9e4c44019809b03394bde02f808925ee4c1c7d48061092a12cc4418eeca627043c35a5311804e16be07580cc85af07e410a42cfa6224c347bb80a7260e3ea403183d31a3e34849898fa307c20f541ee8faf1f4a3e9c37c85af02420b5c16786b5034212a498ac57709d116be12e802d1f820b5c2d78214a6274c449868f77014e018c1e983831f2e0b4409081a1005e0ec41d685b1085e3ebc1f28fa6a6234c347bb80630206048416883831f2d4c3e08b800901594c3610083d325f23ebc8a283e11f460e3c1d883ad0c860c0e36385b685f30c0c17c86b48f271f3c3c9530b8f961e3c05652f9a60e4be47d453098b620ec2983cfab07be3e8c1e983d91f4a0e3c1f18fa7260b10bc1d6530381fa0462980c09d01994bfe3d792f58f460462031c0631f520f7c7d183d91f4a0e3c1e983ad00c63ea41ef8fa307c63e9c2178faaa5e703ec08c87a10f5a220a3d4c7cf0f513eb604492f29e7b21243cc406389c60f4c0318fa307c20f547d78fa50bda0f3a031c4e325fe3e9c03c83d300c64bd4238406380c600c40a88eed02ae3ac407d815d1f2e01fc03083a91e7a1e3c3d28117057a0b1410a8f769e7b055c27192ff1f4e10c46fd80630752105c01883d324823e940a88eed1d6203ec0ae8f9700fe018402f80af0112022c7278f3d0426070c7bb8fad058a127c953c117254e049a031c3d309c649048a292ff1f4e054477681571d6203ec0ae8f9700c2017c03183ad082e10c46fd83b10b42) (ReplayFast.packedGroup 6 0x24aa9d9c0e52765523e1f99390853b185414e50ed83ea43b2804c3e920113b4e0208ed2a8cf1b9c91d50f58b2e43d48ce51d5855e519a0b9d18723aa05cc19f545f8dbe517aa46c1e303c20212a45c40d0a32142aa44d4230ba9521e29c84f0a90b1bbc2ee51dd84be4772a41c3af005602f225ac4b50269520698f91588fdb221c3f682f0a8ff0c042558134a8870eb4a2183b0a8fb0fac1e7547b8dda176aa3cc049027a1e0a941c2112506084a957c083255d081e0f882069bbf03a406693011bbd51de1f594758dc21752a39c5cf079551c626e84c2a5c30fd497042158b620852a37c1490f0551b614093e8a8d700941d85469808603c42188085004a0eba989c6e30995028e07893128143028c050862aa8cf0ab4019546581d611c2a31c6350806108a8fdc14d23f551863748846a8bf1d7c89b525d8e5e4972a2ec5230629516e0ba945982e64602a2bc40108451476362851c8463130c3718231098151562ce859b0d5e1a8c260945387d60f2a885d2cd01fe442a9b7d2170f5a030c00481248c830db493943c58c820f12861c89f10c616aa858c6b30a064dba1b3c26b06cd3a1e74390c3088e42c2a28c6550ba9513e28681ad0a0d359e2a58d66a89b058c3dc87a0a5ff03ec97f544b835606e428542ff87ba0e3422282fea8932124a0d54478c7616da989c431017904460889312a88b022406880aea887190c2db5441804e0332a1fc1f1044950f601d83dd236d50ee1f68084a873156c0ef5405811e5012a1bc08b006a038409c80490ee21dfc3dc884902c20d149e654358dfa1c247e0514fa29e02baa19d1b710861362a18c417015d50be8db942d8f8e077aa14c02f285150ae20b83aca85312cc1e45401a6220f02885d10b024920fe0ad940089af135c97a883ea7134e240ef542787ea0ec2a12c3ef0799508e1c783e9075950862188470a83f0fcc274541d81ba107c057541b811602baa0cc13923ee049a9eac26301094bfe09b92ff27a9505e180941584aa0cb2a09c08901a2030aa08c5f50c7619f200ec75f0039503e1f683c885ff127c1de42f585fe0bd435a540d8dd61d4a2d9c04d0b65006600c802101090b4e00b801f01090b2e16982cb0d69502e165821485ab048416682d50d694c0e09f93028133025c04c862aa813112c061530987ea4c22a03c28701814df6128937ca80b111c0614785806e1e12a01c38d0b820efaa00c03d01da02129ffc39107651e4e24d8126885703c42158099017902ce059879325794ff607e82c5022d02c613c80b0a7f7012c1ed85c10f021f6411453f9806200b41d8808102414fde01c813d00920f9c95253f5827203fc8fb8124a7e700ac066512780fa449a9f8c23d03e20822979c13725e54fbe23893ed8c7e11028a8c1df22a20462920c3e924814fae01480cca60b0fc498253e9811e03029f3cc950ab6325a6b4c385070e35a26c0c38506f636029f2c09b23014b9606992e4a7c734342ad8d0aa7c30c8c9d153df80a2014c977535988ee4d629e2c051021234e60b6918099974f1469c82c719954f760698cb4a7b7330c0a18d28a7b30b0c0a08116a7af04dc9eac0fb02494f0e35186b1036a06bc18b41db8f1e076c3c153bfa77e36a41ee8dc292bb4f0c4ae8d48a7a70b1c95e53d1828e04fc66a53cf860208d29e6c0d92797022c05652ed8b32167c97653c981c6035465a53c7858e2ce29e2c2c3058233129e1c249048634d29e0c03b007234ea9dfc3e507c2368266fc1f119bd4ef606c80e119294c3e3c1877f0f1e1e8c98753bb886a0eca9dcc0370076333a9dbc2d127454ed66e1855b1b9d32ae025804719554ece04980cca71f0fb49c753b1a75e34a469685551a4d4ebe9d78dbd0aae37029d7c55b0ab237329d6c7b3024d4eae07e88d4a75333342438d90a74f03448db53a581b2022c056914fa29e077a9d1c5990b3e33029d0c5a31a454e7e09c8126a73b01340248ceea7371a8c357859b0b3a0f2c26353999a564e5e6df855b1b954e562cc859f04ba08528d9c631073a46ca9c9cdab090e37429c8c5990b3a0ec2428c8510f014e3e2cd859d095a0f32435c6db06be2074111886aa71b2124056538b9ba2371c2ad8d30a70f10bc1f883aea70b06bc18853839b160e246bb537b9a72168c6c151fd81e211c2768c5fb0cf50606351869b07f247f20bec18102fa4602660c25b0429306639f8c1b183124866988d8d071235ea45bcdb51b9a126c67b47ab84a608ca2e9c263065912fe3ad9136878b1b2c39e43058a6e14b45e741fd979a14c45eb40578092015c721405982a212cc09a405783fa1b240258e6300ae0c0473681fd009a39fc84e8e2d00b23a2c70486c70e0a39e48a983051d29016684e8e2d0096398c02b83011cda07f41e2848700b239e21e2c04b1cc624841628e5d0d8e454a02cc1fd009a382473f405783fa013473f80571c1239e202bccc11c5a0f140268e7f097e12cc74584bb1d2612540fe804b1cc6121c45b8057124201642e985a122a639742d182c51d2a1c1c736405980a2155c2aa8e591d0a053407a80852276094473682c51cb9015e2438e93092a001c002805700b20af408d87a70f562014422839f09aa105c2a985570aaa396474280f508e133060fe89bb8d924272495c38f07610f160268e7f097e12cc74584bb1d2612540fe804b1cc6)) (q (ReplayFast.packedGroup 6 0x40ca5a559388ce1a0a2ecc6550bb156462cb84a91039563e28f84670b1d1a562ca839d0d29563628a816686cf19441b3558b876e1142ac4c11d02d604c408954b388fe461ca5980328d9f02e4207843e8753190c8c383a90065052e0a5813487530ea421c45bd8c761b3c2de5581ab021cd22eac6550dda17a42ea5587804201ac090558584be453292bc64524ad0e9623283a5087149be2ca926f24b1560e028804f039d560634e8506aaff100487b557da336458480351d1829e04d2444c3f908e1181e8e892811152181c444557b881a145c6b353538306152c8c49352a5031c943a088a92502229a884ced30625438e23d9108891b123487184ecaaf3194c2008878aaef14649b555758c764432ab9c6b3056a104428754b3a96655c61d48398a8cf11a4a33850682ef05dc209850e8b9719242e543fd87660ff2ab7c6f108f604cc2a584c4a8db0354a3642b585660ad20b3c17102cd55b606981de876b4d0c1da83f10cfd4c5e31e875b0e69059e2a581668b7b16f498b527984ce0a3c93c556b82f249ec31491a0aad3010401f82e0aacf048c262556586c6556287ac64921e9558e9068744a9131954a4455618dda4a123edc5970c9a088c3ed5185a30a24ba5a6c39d169952262f4948922192d3e427892e963f2d3c58f835117c9557e76c90d3090e428296cd54125b1557629c8074a50322248c69280aab714dc92a48778a6e496c43b55598ca245daaabc6ef0e5155560bc948aaaa7445c8825545aa8a2f9c1b18adeaaa3075c0e9809b01992d3e1a38343169d553eaa78b4f069e2abaaa7c35106a628ea320c16f0c810fd61fa9390aa9b0fbc261554b898a130c23e83caaa933f24834838920a5551e9d981d0aa8b0d741ad8b08aa87094c14b5541868e54fe1a28aaeaa7b11941d8553b82f24392a9cc6eb06e6211aa9bc0bb052d52f62a68371030652f2a9ac54d2a6705c4a45553187e20ed2602c635180953c607d813729e147668ec8126aa5f52cc91d43218552047c19082dca9530fcc1da487f90fe515a38fc4590a561c7c49745bd808601042de5317a9524c5aa96c3712a3d54ae2958074a45311dc914552980d200caa93c40d087d54964178488aa470554090552182f206828f9c6f123e5516635182b106da52640bf88bf28b1547e0b79272aa3b037c126942eaa37188c35a54d78306535aa8cc6e30d920aac6dd927a855f0ab41575517a3aa1ad2a8ac1472749535623a94d4aa271b9436483230e31544627384dd0269543e1a98a6aa66b1a7499a550d873a515aa85c35314814ea69d48d94aa130f7ca19476d8eda208aa83c35314f953a61ce94e8aa0b1a7c3538718aa070d4c55555018a6a01d2a7fc40110c153f602980550bb91f5e11287d70f6553ee0418232a9f31eec0b054f783ea0c4aa7ac1f5046553ce1c39026a43348640ef514f811603648a754f1a5520492a77c0fd022d4e2607e813f271153b601b803b092153562cb94d4857700bc01882baa9d7115421154e989224a8408a80a703354a36364928ca9cf1bdc16a54e5890e3efaa71c81725411a5624488330d2953860b885410a11537e23d86b4856b0ad401945db8dde176aa6ec3b1086d5176322945ca9b70e6c22a8438a9b315040b88510a9af1504a4554d58db22222a69c103024153461f983aca62f4c5c2db83f50759533e1a28aa8a99b0e1c1bc8faaa9974a0c2dc4e19a0c6107c70c51398c7e44e2a64c6ed0e51531e03f8079052d531607780bca987121c7c454c1a6da462419f54bf8c520cfa87fc6cf21fd52f61a086210c521d5c352850ea03b165c36d82230fd913ce23b840309e53e5e80e83871f2d52ee308861f087152e61f983b09a7b06940778d3ca1ff190c88690ff0b6d52a61068032a46b48d4a5483ac8b7716dc2dd83e9071e190c1d654b78a421cf2a5ac157024152ce02a83c7006552c612a8232a95f187c28754ad88ee13caa55c051009e075a1cbc397090946ae8d586290a150f1629083c4a95348d404183f5042216daa53c16f067952961bd8f8ca6ef2e9c1af8b12a1ff083487f52358b7a4ddc108490d921a11e429b9235114d4ce613582a304461fc6178828922be1fc28c5c6972671169e31786b90b4d0abe35982af2316143aa51c515294311a488f85090a16120ca33c413006511a624084110a0d0e56018839528cd118e2348462a93f4c7c109549d8a2a498a29ec47b0a79526e0bc949985620cfaa4bc1710a1d525638d85850d05480e2369202a65717ec99552858e5e4a1287ac72321e9135e0a184d6816708f405953fb84864fea16ac15505a9454609f91508abf14c42af4dbb8e5e36ea6e9c0551ba51dd63288774a83303fca0c543781fe50da182c13903bd07f618281fca63b035c98e53418c9e4d029abc4f726ad484e23b9212a4531afc91454678cb2519aa3fc15128fd51a61f89468a3f701448fd53fd82824ff2a02c0d7280902c606d80b0a813035ca04540387c2500a3c9c13d0f254f4e11e93d29f5b03447d644b582a212d2a39c3ef28e5085612e8214a817096ca0552bd847a4af2a49c155263116b619185ac90f7192c43d534b8c764d2a062c0d10189524612c8212a59f035c96752cb81c64b2a2e4c6d30b91220e09b888285171ba4145436f8dd60dba28ec7670a394c06074930080af011c02b492b87d2) (ReplayFast.packedGroup 6 0x57f61f583ccabf71b6443055178d921cb431184132a2d57e60ca82e0aa371cb4a8d850eabef1b4c3a4525188ee4942afac35b205553fea7f8896abe7474c11955f18d9243b48ac825505b557be12e8212a2db0adc13683408fb7099c14787da90c3192c8b6427384e62182af6c4790a6e1b543015487880a521a92dc095006513c692d84f0a56b18bc95a55eb8ca20d8c3a454df8e5a537aaf4c6c9008200fc16f55b382de49ea874c6c9266e0474974911093bf306c4ef45d78bd243a4ad985d6a26f1d8c89b4cdf8096337a8dac6572369157631784590ab952bea578756a477195491d55e787de0f2aa08c59528214d6e318935b0eb957960fb8270a5ab18bc96a9258abc718bc8814429885219ea420c8410eb9576633d867d01ee11c2aebc6290871574e81885a31fbd137e2a2869d0d2e137c09784c4ab3f03a4aa1557baade45941f6888ea99308bca64555b8a6614c45db4841908248c2a7fd0eb0e85441e0c1910685270a4c8db54e9aa56538e88b8bdaa82318cc610485986c221629eac65106c61d1a9adc81728ad09d63068274a1e7099c87950f1a1e2213c94d5317873a21fa5f1c76317c5482e233920aa38711d48e152a982e2497a92bc477073a124291fc0fb026e4aa28e4c5391145470e2678488a32f0e74a71928a8c0f1b5c30351638daa556a881c47726b5428e0af84f497e311dca744be989e6458c91849e593ca1e825f1c65726892f6e32785390e812f4e20291c28ea70dc42a3875295c7151c5714bbf8d8e2efa213c5f50d0509d613a8426978f1164200923e977f195c36f856090a321442f24baf925e4d1c945486d87da0f32348c6e30e3116d68bc929b0e8a213c348959e8ac318ec2fa941119fa16d433d91c90e29157635c873310da158225fc3f927a90f165e395d70aba2f8c1e2851d175d0f162ae8be32bae12fc5e984170ece465c5ed840324ae0f145f4839d17e2575c2ae8be30ece1b1425f8bd30dbe440c5df853521450f16aeb855d078a2f8a92bc55d17c612fc5e9854717e32fc45df91c38c9e24328cbc55d17c6470caeb4b238a9a517a2aecbbf164612fc5e9855d17b646ec88c8853232d157659184bf17a615742a68bf1200e22b43bc9197978e2fbe22c852f221d15765918459097e2f4c2978bc7099e157442990eb200e517c5f84b65a24e56f2591cb232232575c5d784bf17a62f1c3628765232e2f6ca808bbe96472c8c5d74407880e1024ae14b23897e2f4c5e384cf08ea214c41695d70c8a2c8c244839b0a462d945ed85290aba115421c83ff10ea2efc42788ad200e2fc4362931696cb575c2918645097e2f4ca9a840d17e210e429894fe9647575c361945d16452b8e1b9940c94cf151ca2f48218a6a456a25fc82117d212fc5f188578dc613743b58cfc9043208425f8be317de18bc2a18bf1177e4644aec48218d8a208425f91d717c5208625f876717c512fe5338bef177e574c37184bf17e214cc41084cd15c62f6cabd8baf0802116487d885710a6207c87584510e820edc36b916516c92b8e41084cd178e2efc5338bef0d8a1c7c92b8bae90432f1c5df8a6717de1b8c25f8bf10a66208423d8bdb2a56213c45688a306c62b8a410ca6717de1b8c362882117b65794af14821977e299c5f784bf17e214ccae9854b2af655bc2608baf16ca0edc20084590dae11444108740abcb2f1c5df8a6717de1b8c25f8bf10a66574c202952b109a213c40f88ad0e821b5c5b28133098e0edc22884590a462ebaaf1c63d0e7912fe2a784beaaef11ec2a59576abc314b492a55df85361b0c44355dd8a5a576e3a38893114d4d3e36b934eabb356345ed55d794ce2fbaaeac6c50e6d299e1a98a66aba72b8c3288bf12ba3153ca2f55cf84a607ee0fd9158ab9b1b7c3ab4cdf847a337a97cc7b10faa4be2ae5c089018157261f98043009e03a48ee55c7a09a3b2424390308237050c07e811aab5f1d741ce94e2aa7756bc28d953aab8b04840cd55c3802a1efc0b055c188f214d488255b78b4e210492c559b8c7e56daa70c0fb0f0951fe2018860874b102c1d251398e5a44e29afc52d26bd4c761eb931ca8b31454a70540b8daa566a945c6bf2515172e36985ca984f1894a2c475d8d7e309a086c10d28fd141e3ae850683f307e4a0555af8a3605e419f869f2b5e2232221c04b088556fe5808b1107762bd2ac0d55101d2075a289c63128ad141e29f85130a0e1cd4ac086970c3e4d12283c53f0c22185c9a286a50a0d470e29081710a82470aadec3f708e156ee3088736ab73119c21f84371f4a102ca13935cab6f119c34055b583ca151cac755b3a1da16eaa2bc39d28ad56c644f881528ad21fe200887ea8af1164a2b55af8c2e1cf2ad6c8550ab956ae04785cc8a871d8c2a155a9a84e10f2ad3c137254d56960b881d08a87150c9a452a781f64a9aad1c5210e75568628d8166aaa70e3c1d751158a6644529aac45926a953fe22a855c8e4f18d4a7f46cd8d9a1ce2303c2a30e4e14b423b8606a4cf14cc451520d838a067a8bbd20d0e9122beace85392aa51ff68bb919d0c9e30c23fdc7fd115e1fec42784790a6e1d2430484f48237499c08d559f8a5a455287dc53321f5567632785390e91470e284850b0d3a470aacdc64f0a761d22acbc6512b2d01ce039811f1a79566630b861f0cf9565e3278af4ab2b)))) (q (q (q (ReplayFast.packedGroup 6 0x246648c8c6f0e1a24843128fbb1b374c1c6cd4c6f92321c34490862515a63eec57383591b3524662ce8599284e1c34388859b1242167c13182350bbe1a8c34d832d010224640aa886b27363594b148c6f2c574e4c57e56298e221c342ce8599284e2484b13d393170d31be2cd8223188e316c1af84cf1b2921ae5a88c6f161221ac5ce492192421a6c3b286130e6d469e3118613234d2fb655b834517d9587e13e8c8eac373504642841f1a75581613b8d18ab5b06646eb55298c36184c33f870d0d01543e1a3950ea9fb32746a4827d157a0d1c5355393a7263372490d61f12414cae193870d26554d466418d1904f23452038c59f0b3a01c4a944a058d62189419f88f311e2516a490c9212c06248450293511a5e19d46985351870a362c33a8d8c9243166c2cf89210f56248497786a30d6258126b4c0f3052d248650289211ad2166c2cf938326a135a66b48d76a6a31a8c3589350a707095c1194d698d361ac416d8d8b1a920b0413b8a409243248430d861329fa55a433f4921942a586c4904a158d461a6c38c86730e2d24865028a150d461a6c49087150cf24e0a50acd2f124319dc3398920940b1a8c34d85df2c3e1c6438a8a050cf228546b495ad2c3701041fb93df0d461ac407a815b010a09449a8d61b061d35a635185df0d361c5433c8d68942b4a3450a862522d228ba502ca050d461a6c2ef961f0e32186c309867f25de4d442599569291e186c30985df0cfe166c2cf87ab26f6177c9df92ef05ca1a8c358830f0362589a259c59b0b3a12cc1e653518d46177cb0f869b0e32186c309867f25de2814172859b0b3e020c1e983f307da4d443d581b12ad24decb13c24f27824e840a296250096589c6a08d3f01c2170442856278b4607c46d08d9f01c24feab12cd350b46355a9a8c6a30d62166c2cf9350984f166c2cf87aa940b28542cc8a05184e0d1c5f6562386a22d52b10c3f12721587e50a83232c42587c1a8893aac430d4449f561f8646285431286b1145e5866a2d833ea70b186c309867b030203dc47d4a15942a2864b0c938516b14bbe2cd859f0f564bba9d0d3a11a294e16191869b0d6216642cf82db29221ac434d82dd2c064e1499b961d8326061c6d65619ac320d0c5f9561b83620c4ab0cca15184d58262cf859d2c11585e624961586a22cf2b09ccc9090e35aab08c6130d36065c39e560f80ee01bc35186af0d621aa434d819503163722b06c1970871582e35186af0d621aa434d81b103563722af3c59b0b3a579ab04d11f1cb5581e0c5833eac0b06c418753858d461ac40da9384ac0735a4ad6cd1d07063462ab4c5990b3e5242a7ec5990b3e57ba9f2cd450b4636929b5c6230b32184c2ce83f1269310fc1d9531382124f92944c6190c4219f28f0c6c92ad24a228b5c26f02fe5262710c0f323c525861fb91e08b9746f48c185ca90ab3de47c782791bfd1ce67e490cb0ab2436a374cfc921a6156c8654693a08a3f9c13c8e208a93222c349887a8a2f17ec2fe80848a0f1ba428b896d0a92015402784dd0d8a1d9c4b489630e72214c29d853512fa141c4b547398aee1ce2374c51712da137442a804f00aa15244b1897912d21ba44b5853512c2214a87dd0c91d1a111c85b49618a2e25b43b0896722c625f2374c6e90a2e53644b648558a2e25b4374896310aa25844b4853529b225aa4b7c3bb2175258628b84dd12d9215628b896d0aee160c2a490da8dd31ba44bc46eb9d0a113c85646e98a2e25b42a486eb12fa1d8c37446eb92c21bac2a4851712da258c42a853b09ba25a242ac04f00aa258c3b58853a19e42fc2238e928dd7013c2a4851712da258c02885830b0a1ba44be91932b4a25aa374c05512c6014c89b865926921bac1e2896912860eec80785d5844623f228bc5490a2e517c4be45178aa601ac03784e90baa25e42a486e910aa25ac28b885290ab15242ea89790dd214b437191730d66148c2a4805300a2436c80b8f2f0e1e419c18982ed1285214e23d936a8dd325842a484cd10a625ac29688550dd2258a42ad0fb12c5214e2a487f980aa014442945d58a92015402885d512d61fe4429c47b26251fe62a991028bab258c2a48055080a517c4be864f121a46444b4862f12de17548b546e9880a0154028885510a64634875910510ea1fe4239896912fa1ba426554bd8a561164ad69341a31a1dcc8aa868b233545ae1e286d32bc2259a881c06f00d613a22a4c9630a92231646289788dcf10049a045498a921d9489445498a9225e43b2854912f201bc03494bd0dce489c23845498a9225bc029806722d60f122a4c96f0c5e1ae4293854912d21a142a6896a8a93149c2a48967220625aa373c96f0dce25e40298067078a45ac3af86b9297a25b429384cd22fa25848da85df29fa21a443d89690a9225acaf18966a9fb1dcc92c516b8c5e149c4be91bd114e1dcc99689668dcf1d944b786c5297a149c035806f099a13a44b3854b12d648a48b589608cb3196437394fca97b258c2a385450a8225f44b48bd312d551d62f69474a1e718dc879542987da50a402c54af84aa4562a1dc6d706c2263a8b9c05100aa132a8b7c1711f9d21be0c194bd0d4e1acca5747f380aa50ea3bdc65305460d6436e82232bf621bc3bd87f322e645ba34ac6bf0d2936766ce95faac030a6c36195ff86361fb23fdc6d50ff5) (ReplayFast.packedGroup 6 0x2442174d50b05d257e41209569009634ec9e081f124450ba6afc8241009616642cf82ed05d233b46c895e9038e06f46918cb11a0e52440a295e727d24f0493655f99b5619d433c93beabcf034c9dcc1c7196112eeafc8d23063255a4af382ed19da333c69d81f10d3605049dc824100961a8ca858dab2c2e1dc43e882270cea36a42e08d9f09760fb438c44bb8b3616741e684b3092a12ec6d18da70aae50cab0bd6130cea36a2b09c3d318d60f6cb06c4b31b3d57e6ab495e92bcf333c0a082411a7607c416282250fa21fd418f4ddb81f6376aad6c2bd25da0b0469d550b8482542c69d81f1070635acad695e71a461f44af48224abcf1fd4af355e985da0ba467681b11b21579ead68d232a1634ec02d824105820ddc18f8d9105da06c467655ad81c236aca87c6791b41542eab483831ad553f631186132c1a12c2a5bc13f022d4ce65f682351b060e246b552c99ba6367a5b4c27d25792b161b08ac4941f166c2cf82870472355a4abc6130d3652da490c0d301be32b2488c03f2c3901c6490807106be01c41ab891092432484569892112ae256403883570c4a1ac4983945b068101c65b4892100e2255c4ac86130d361cdc5078ba696d31d94490807112ae2564149892100e22e9c1a38b6899f70fb41e54a0f868e0a4c5b442358b36167c1298234927700fc2cf859d0136040c01948f18b36167c12b8234852306646d6407180e2166414888f1004201ac47a893f0242332a478c29111e224ec520834505262c9a478c34f068623c41498a6a86cb339467d85c119dd0a4614889130d620a443128365067e283c1a38ae6941f01c4358869b05ba0b6c3098a0f0e7a55a40ca9602941f0a4458943658d3601c435882dd0c260d940c7873d16250d9603886b12bd20d1ca2d8ae6852324842cd859f04720d941ba8d5304460a441a28aba86cb1ac4312833f0b36167c490823900e20d946a88d5303560e1468b43659242166c6378223141e516a148c3c504462b9a053c6db0c9a0d9499c4071852201c405386a30d36523c38940a78ed6029a4fac08101060cb2410c6b91041029e053807112424b240408083065a16642ce945d07650c5635886130d3657e418a40a780e216642ce83b3052224845f6859b014e31e403892c907e20fa49d0948f258a0f4c6388a171a06257435186af082e31242678c5d098e13044fa81b321854e869c98daea187430c69252c9a72201c28f3d1e707ce0f946de51e7a592373a4fac1470ab603844fa91e6a70f16642ce9386a727370c2e08d5aa2f716642ce85190765430e68b85c11a5d3eee20b83b29b73167c2cc82129b3718bc35c90c324b131ae1f083e71b452fb62cd859f270124662cd859d079519f61e58d9e816f367c2d18d3e80e30a44351869b016e1c4c6cd93b700e1029e1a9891880e336e46cd87650cfa02dc03880a70cf224645f68fbb04f609f469b4bed8c4a1ac42cc818d067e06649f28bec814f16640538fbb0332064c9f28d2b272e31aa7ddc599190a24642d1835318ed029e3118613014e10f448c827d2c360d4c6064db99b361d9469d8db9191e09f448c4db9833236926cdc765016e01c435885990d36340c17096171b36353c69d8ccf058e542c5ac4d4f8b46353a6cdd62318ed353e6a184871989340e2cc859f25d128166478c97090e31f233ec76b016e0a4469940b78e1e0574038829112421a8c30d86130b36167c2ce869b0cf619f439b923304be03dc11a801905a6006c01987f3142235942e08db880e30a446f0870f0522248405b80710102340c35885990b3e084c6a49133123209f4ad68c9c9233281455e40b7852224842cd825b04be09546a48d771ac609dc52b8abb044628aa038cd030522248448c8155065a00fc2cf8599042601c40428a05143101c601f80690526047403880b729f92466148859f0b36248411a8d631b9e36a466d848712322bf2681c2910eca3782637c9591422088c4894c5ba74234ba502c353140a543a5ced6131ae12c0e66e93ab1a2521ae9d58d0285271894358961885231c3438882910d461abc2cd805100aa284426389af23822762148c70d0b3624842cf8263046a3594148870d0c261a6c39b8a2b06a62c4a148c2910cee21ac386871112421894358829301e6164458183391b352c0e31286b126d20dd2149c59b124217ec131914d052624666238223170d0a4e38687110b321674a139392852317ec43585530e1a1c442cd89210b3e098c11a861b0b32184c2ce86812b3611bc1d795e71232453414882931606088cb134b038b3216742fd870d10d6186cacd83af04c6184c340846f0b3624842cf82350e22579c48c914d2726311a149c5990b3a17ec386886b0c36566c1d782630c261a04237859b1242167c11a87112bce24648a6962a85234ee46ae8d4f1aae356466383df009a050c2438afd09b60a441498842923324842cd805112b22844489939b044627646ae8ce509363562488c9210c4a1ac42cf859d12222b4c489835915ce45ec1a0486b973a21ac57e8b0912321c343888c6f1f762c0a5cec9190e1a1c444908b9d170e31bc7dd8b9090d7246438687110b3624842cf8263046a177c1ba886b1aca088c6238c6f18b63eee2678dd098df1c343888c6f27160fe49cd81cb28a931be35186af037206c4262486b924218942cd95b310d5)) (q (ReplayFast.packedGroup 6 0x22fc6ab8a0f05de23e225dc0c5199e12ec0ca8da48977348c25d8da49233013c93f44bb827203fc0628ccf0332323c04582dd279a1e3c3c587b10f961ee4092816105ca0d0c1c293391b06355c9db92bd1a750ba61fb84e8825736940628ccf025606546918dab0e1e0e146c1412b8256369c0628ccf1b46155c25d412b818a333c0958da3031e06540cc8d071a46323c0a382e891e3013c49d42918b361674afe412b8256031466786a30d5e0fdc0ab84e922e612ec0628ccf0332323c0ab83f709d212540c78d07007e1ac434d80d9283233b4080909d1b5a25841948d8305b6051412c93a504f635aa095cda71b4223c448c8d2301c204ac683829119da488ca0c42919232348c1488387070a35ac9638d82852303146678101007e01440958290923303140ca8cce91e336846d380c5199e156425dc1951a450ba69d282dd84fa09ec936412b818a063c66740c5825603146c1824b048e49b2095c12b018a360c0a082dd19da03ec25d81171ad20ba225dc0c51b0616642cf82bd09750ba607d80491b4203146c18141006e166c2ce87a10f4e1eb48db83d3277e0f5c6cf83cd092a04a417282ed11e2355a16ec12b1b4203146c18141006e014417489190f4e374c8fd8cb1008e1dfc3e482dd1a760b149fe81171a0e03e400782052c3e496e2cf859d007a496a16ec0c5022a1ac434d82dd1b5147ee48c87a700a203146c181410b32167c8fd8d3b00824c4c68380fd022e0af410b51fb92321e9c8fd8d6b025636846e982e900a203146c18141006e0b149fe81171a0e001400793130efe00f43e48c8f04f208128fdc0c51b0655a469d93fd0376341a6e9c0d701c232c40d78d22923304ac6b4812b1b420ba40628d83028200dc8db804b1aae24640418e2a923300dc0958da105d203146c18141236e013448c8d9e85d30f4c1f183d72c1a368a095c0c51b0604ac1748d22825703146c181410b36167c6e9812b0f56355a6e9cd6b018a0e0c6c14da98b32167c10b467d8116036c05644bb858a085c69d42e9871212ea062cdd3018a348c1c38d6a818b4ee406288491a0e0ba46478da91ad619f49644da981b64ba49e5467d9a0e0ba464793c1018a21249e692e9097735ac33c8daa85d3341c07e84bb278203143d191fb1a4604fc08b82bd274634ec17494b7048a09246b586771b510ba69e0859b0b3a0f4c17487111b520f6c33e42e981e200f46d18c6b05d20f646d4814f1b3e098c75e44bb809612ec5f68d56a3f753f46b591fb01fa03143d18117057a0b1c9d18d3aa3f705649e080f1007a03143e48143026e368c67683f7227647ec6ab825b1a7609dc9e954fda78200f407e80c50f46097ca7e8117028604dc6d18ced07ee47eaa7ec59f0b3252441638d3aa96f52dc9618d6aa96f348c09f8d07006e037c3c1879b296e32c49f482810506355c6c882fb17d952de01b8d23027e037c3c187c5007a045435786b10b3e167402780930066044c0e48da703be155ca5b53c19ba635ac9e083871a4552de6d1870f1b554f066e98d6b018a35a442493c1191e065c6d253c1a5d24f2c68393b983163692974c5990b3e09e49744dd3818a1f244888d572586323cab48dd31a754b267108d22a26703f4a5b4dd384fa4f4a6b4cda101ae03740708cb1191e53f4691491184aa38aa3a5d1b70f664f5a062c7af018a35a45f640c58f5e045401b8d57009624440628ced026e4f043a5877f1ba644cc6d04dd3818a33b407d8dd30f5e0fdc1f593b91b4544ce35885990b3e038c0708d6b1a46097ca4881592265374e0628ced0f5e03ec35186b10d52166c34d92c91b464e6c6e993b98f26367a964c0c519da1ebc0ae8883092a488c6d387d38ada13a23a5cced0b3616741e982e90e2236a41ed8d9f079a12ce24a888285d30f4c35186b10d52166c34d8da307b24e6c96440c58f32543c6c884b305d235ac3a583d300ee031412f814f12220cb40288d5700961f4c01b85990b3e524469d81f1047a089c28b8da90b82367c1f683eb1b4636840a1950b0efd1fd606895ca8e97031412f814f00a202140d881c7007a348c6588c8f2bce572a062c59b0b3a01f407480f701de32c46d08c8f018a111c33e42e9aa1e364417480df0e950ba66ab950f1b2200dc1748da92c261fd409f874b8362348a259d50f1b22355c2598d6b05024ee2259d50f1b2224443cc825f05c60af4259945f0e9636aa259c0710966071c0e581bd1a4632c46d38d072bce4b342999388aa1f543c1bc8d6aaa1f36ac12f814f1222355c02580370e1a585c6d4832d0e1e090c6d181430efe543ca85c6b10b32167c34d80e101ba348c6479491225d24466ab87d305ca244417e950b05d236a412195ad044a07c49f08d3aab5b3644351861b0eae0d8c038550b85fa364417287d30b32167c9e0950b03e24ba69748d3aaa174c9c0e48cb0a783090c1748da8a4db34ecab48d6a92230b943d78910a44712542cd859d0932127c6d1886d1b3d35a618082e512234f5c67647f58096090c3bf44bb809601246ab830119d90ba63868daa82570ba409582e505da33b4259c1b1035e36445078cb0825755a425d8da91a7607c412083190d46166c2ce869b1ad2020c38c95ad063e1fd43d687d1045217046cf83cd096612540958cec897719d46d542e989760ba40a2813b1a4633b40288101035e) (ReplayFast.packedGroup 6 0x2124415941b270e11844224ccf97da026c0a3831905c201944158cce983330640624cd3808603149c391e71b3e1eac5f6809b028e00dc3c18cc58f8a3312667c0c5270e118464a4cc583be026a170c037007200d41708c7c97db33145f6939c997b4eec9de4ca9818a1664495809b018a010c9c38dc301c24ed40a391e71b6e01346528c9d006a50ba652c0c5008630662cc859d27752cbe07e8784908b334c0c78d0a8f57341c062444381360314021938701b24f8c3d5808b006a16642ce85b30f1e2cba170cc85276e322a021c0c50b321674a1380c52c42010a167c0df01b23222058c147027233ca021c09b018a4e5c8f38ca51b720b3c0a082e1008632dc6548c19028e00e41248065105632d42cc859d0766105c23040438136031402185990c26167c2ce80b1028e4f4409c8cf30202014401986cf076502c6170809b018a32946dc82cf0282479c9cb8043088602c44ae824900a605ac68040b1818a32946dc80b1008e026c9cb942e816300e40588845031a3402170c09b059e05040628ca51b72479c9cb8cbd1b9e352402381470072077c3e282e10f053316026804b1ab10b3e9d982ce997735a46d942cf859e0312657cd3b018932960419390983301346838cb2908b00e401a8c848887011c04d80c50b36077c3e087c7242e402417091b700723504a028d3e85c308ec715895c842f48649f4414181c24f72058c0370072331204dc0c5013605040588216859f58846ab4217a722085c0c9936a842f010c9c8884526d502c604d82e10b0203149c3948f028202c40c58197032a0b3c9c8808307d2479c351861b0d5e06d40d781b7273a131c3ab88b71c5601c46768d611a4637046e68cf71bba365c66c824305de00d406e814323d5050604d82e1042e031402186a30c36188c31286b119724e1c2c08cb50316065c16793911a0e3294052833f00de583c6599181036206cc0988caf19761d5c1988c1b088a2ee2058c3f50189026e1708217018a16642ce8ca7284e58846978c191a2a092401c804f0086166c2cf8d2707ca026ca478d290282346466780e301621f2ca3c8ce1020246040499351088609549e744439a2e4af415e909c816323c467f878f1a5616642ce93bb0766320c20b808b016105062ce8d27028203746418599277634aa0a0cc191a2a309c68b809b291e34a44788d2f1a4e0f941248039009e010c31286b10b3e16740a08c83012600cc07c810119c204f422182ef05ca347c19f8d038ebe0dd20a0cd17009633fc6978d2707ca345412480390b32167404581410efe2124597d4310765050667f808b1a2e523c694813d19c234ec20b909d057a02ce13e80b2813734bc69383e519864ecc64180dd165e026c0a081431a3a5724694409b983234546138d17009634bc1248039008616642ce877f1092026c67f8fbb2835026e6138d17009e167c2ce809b262600cc67080f908860bbc0e08d1e999f1a8c34d84cd0e3130666818da095e7098c8a648458b3e1674027809310890b86062948f05c1211601986af0d6206bc0d4811285c303141fa8d32859f45ec72d4217818a085c17080c527220fc42cd9009108a333c2ce859900de0ecc05f80c5059e010c35186af0d621aa434d816b0366372408980b9230128ce2998c188edb324c2278c9a85c3166c8048d25088e35aa10bc0c50b32085c170892b1a490b86062962105c105ae0b58d3885c303142cc859d284e1eac6838db705c234ec20b81891a120f9406b876d08b90b861708d3a8f5716644958dae842f03145198d6b2c42085c167c193032a355a10bc3f52c42370c1ed83b70b36334c10b8d930f56056459780f3059e4e846ad828715e50b3e021913b046a0fcc17283011b7a33c416787af1092368a597c61b0c2619fa3d5cd931b0a1eac1be8d6e8f57361466980430d461ac42cd869b2ad2350416f82c5165e247c9c982530e320fcc8f8421799a602fc2cd859f1b4a1eac9d0859b134e010c10b960a9b4b00dc6e18047017e35bc9e4824d291e36f40a187830f1e368e2cc859d076636fc20b8435288a32526d0d48f1b3f1a8c34d87189b2304dca704d8387b251ba6b5d6211a4d2fb61808bec946703141eb8a331a56035c2cc859d0766105c21a8c83011202bc3ca882b08b928ce51980c49ad3372c24d8cf4963711d42484a3388aa16642ce821707660b866ab818b032a105c8d3939101060b847d68c7c85c316642cf82130d361ac41708625067e28cc1638fad1909085e31286b10b32167c34d8189032e58440c9833f19ae4bac2cc859f042e35141638a3396362cc41a68a329aaf188c2cc86130b3a4d2269dc5990b3a0eca691cc97192a326c2aa8c189a0f166449545758aea371a677cdd51b66127c67a436986d201c2676c0710d461abc2cd90090996306c252c4a51831333e6e084471b6932c635c92d4916f22dc6588497093233ba658cdb1093e33ca647c0510212496a422c44b089e36ba16ecf3d015904ae09387b7108a1362062cda50256031466781951a460b740a38da30af236aa16ec0c5199e06546918199191e063c68382dd279a21243e180d90256154c0ef4a0f81b2506249dc6a30d5e12ee0288055098d04ae09584bb0366072c691837b1b2112ee676893b0976341a49dc12b018a333c01f86a30d62040c478816d038a46046588d9100a6))) (q (q (ReplayFast.packedGroup 6 0x3ec06b80d51a4e34641fb94910cee08d468a8c5b1a2e0b1c08b87a927e102de35786b10226006c00b805b0b32167c0ad8197016e035c06a8dbf0b0a0fdc27484951ae6524466b88451a8902de0cb80ab1971006e00b831507ea065c65c86b1002e031418a83f5032e1a6c2cf8599292244bc06b8dbf1b96167c2cc9491059e0a4433b8cd700860e6c2cc8487003636dc69f80b7278d006e07d801a87eb024c02d80431a52330c653848701f6035c08c8d270f420b3c14887ad0f26349218ac017007a1abc358804f015605ac08940c58126031468c8d291986038c07d8d270fae349400dc49b0035031600b86af0d62065c0c48113015603141fa8cb709360c521fac49501ae03546b78d710522126c6b64315995a32cc1fa93c8818b35cc06a8ca301f6006c65b40ab807a167c2ce89188037017c021848709ad005e049805b00860e6c06280db002e006c1678291062a35b468c8ce91ae2126c6b9819519922e7407d8fa301562a321b4c48725fd0c5600d801705d319dc33c8d32859f1a8c3578369098d01de6b182ed1b15006e00b80c501b6034406e80931a4e32d46b78c271ab636f467886a30c361abc31286b1036a364c18b81b703520bbc6e084c50eae0d0424c8b5d06ba01c200bc01b018a037406d8d6f01a232d46138d5b009e024c6938cf1059e033c351861b0d5e1ac42cd869b002e01dc1fd83ed27420ba40da816b1b260c5c0db951b05de1c3c6e084cb0e9e306c5ca42e9818a037406d8d6f184e356c67880430736188c309843d0b32166c6c292ef05da2e7c5b8839d1705005e6138d5b009e056c67880430b32166c2ce83cb002e47740428d8525de096413082ed1a82370c9d085a3173d005e00b80cc80370b3c06280db01a20fdc174801b195a1f5c0ad86a30d5e06dc18a401b818a034406782e9184e006c26a457580860e6c2d1962526f60bb467144d58cee1a8c34d86790e290c5626584e880370fdc33c8cbf02b6097c309804f27864774ab4832d062a006a174c0c501b6024c68c86791a610b3e0628093059e0ba42c285771a550ba606e80931a4e161c6e342cf818a037404986a30d5e0b3c26384c50fae15d469342cf818a024c16782e90eda20f426a8ce10afe33d241ecd290afe372a3b6c0430736188c30984410afe15f469844d58aa6036c049805b00be010c2cc859b0eda34646928677184e0e3424d90c307822ffc62a8809073a20f426a476d8b1215fc6ec42e9818a037404981e51a4d03160628c930126320c174938f036e31ec06b8c9507eb0a441b4c3eb27350ba60628c930d461abc2cd859d059e33ec26242cf8b3616741e841418932135a062cc7f0d461abc1db80c518fa03ec0a0852709960b3c24f852700860e341db809319061a8c30d86af0d621a6c1fa876d18f606d40d487572a3628cc03842cf893e31f407d8043071a024c641839b07ea111464a8585140a4bca0a0c0931906326c0a081b718f505060628c7f028203546448c7d00b64a9c15e82c725da32120a0c0d7192a326c0498c830ae6125424d8c9702b60ba2062c0931906065464c409380be010c06c80d3059e024c9de8c7b0cee309c64e8c870fae324c1c685c1018a31fc4fc8c8101fe05041b483c126224e7a1b4c7d71926125424f849b1936325c2b683f72661050604980d9018a31fc02f93bd01a631ec1678c27190e19dc64e87d7192617040a08043071a013c06786b10b361a6c63e83690936325c1fb91dd2ad2322c16f92ef190a0b141768b1493f3010c3eb8c93071a23c40e18c7d1936127c1b4d4011105031606c8093059e4ef433b8c9d01a631ec6138c870fae324c2e08141009e4c4c0624141808616642cd804113f2168c64240c58126036416780d318f6309c64393bd0cee32743eb8c930b82010cab48c850b46071c351861b0c4a1ac42cc859b191a0d041e281c90eae0da45854093859e031412f8093256e0502490c499024d031604980e10189024e0698093059e19e465f423580a608d48ee92ee87eb016c02f83f4908b0b1c953482b80860e6c05b85c12c49024e04980cf01991f5e2cd859d28a50fd61fa81268f570e341de45b38fae04921fac7b3101a0ef2167c0df01c224841678d6f1ae610cc25842e181fa45420eec3d7236d076e1ed91b6818b0e146c24043818a523c06283f50086026c021823b1c55026e11d85990b3e084c4ae4043818a010c9c391e7013616642ce81dd1b7a03840ed82e127760ecc64b818f082e3434a0d84438f2a20ac23042e183ba1eac6d881db0136031402193871b7a03846e793d119aa00dc2d98cc483b703142cc892b1b3e0c6465282e103ba325c04d80c500864e1c6de80e123ce2fb465784172722110c68681db2835110e0628043270e479c0ee8ca5192e367c18c82e117da32bc20b809b1b7a03842cc859f0106063c9e8877f109202d4109827d1a85077604d8c1903ba026c60c8d9f018a010c9c391e70f562fb465481470b32167442280370efe21241d980c500864e1c04d855b275e051c20b8435192a110ca2281c31969211604d8c190ab6367c0628043270e479c3d58bed028e0c642cc859d27760ecc42282e1192a105c65ed4490efd306606285990b3a3eec0628043270e026c2cc859d197a010c062938723ce367c3d58bed0136051c18c8cd318320b84667877f00ca) (ReplayFast.packedGroup 6 0x15142d48951026643a41f794708b53207448541e98bbe00e401d85a90d7e27020f3c1e703d20212879c87b2306401a874c5450266552a872c649077614ec44d50c39f8252d26c2c3190e350dae1b58d84891f00ec01b84cd09ba123c23a89d29413148c32283f491cb23945198a08902f205c87e50b588ee53b2472c35311c942c635d847729da20c440a8035007618d49505093807200ec35c85aaa11b1aec65b508986a20d1c58c48ef81fe058233ec0db047e23bc33e416ba7a60b1c3e687a7022d00fe01f816a92c300fc4b05077807e516a81fc03f2c150a4e01f82929fb700fc9c24fbb807e582228bc03f0a2d3eb601f95169e7b00fca4647f3807e1fca792c03f24c52efe01f8bbe8ac300fc2b04f1b807e54ea78bc03f29653c4e01f952e875300fc1d44f0d807e530215ac03f05693c0601f94669deb00fc9a94ebd807e558275bc03f2ae539de01f95189ceb00fca514e73807e43fa69ec03f1a79118e01f84629cbf00fca5042af807e0aba72dc03f293938ae01f920282e700fc0b94df1807e47526eac03f23b9374e01f90b09b9f00fc8dc4dc9807e4db26e1c03f223d370601f93c482fb00fc0be4503807e140a6ddc03f231136e601f93569b5f00fc942447f807e11fa6d6c03f1b7536ae01f8dc89b4f00fc6d64941807e250247dc03f11f524a601f8928910300fc4404895807e22526d2c03f21c9368e01f9186912300fc4484da1807e44ea6c9c03f1d7900ce01f8032810b00fc0424d919c2640fc20f902e9b0b088cafd91832815360e11b926b1adf095c38d4d6d890211ec1e84d6b8c9e1b54297874122022fba6b4c13b02491a1629486848baf19542eb41dd809a077249ac3e31269358639292509ab301346c14d4f9a9e010a6abc2ab23c1352639090f299bf00e466f4d3f8c6254324efc55313bd181635f95e284eb181413a4d3b805a43a22dac52d0b6933b635c8cec992701346494c7fa91e31fa69cc54b2af5348e35f92569a2f18c4ad74d0b8c62465a684c531249d045e09b81169a0f03f49ec47ab87aa1eaa680c23d287d010636f804099f7034c9f4486f86e221ba1d2c63f07490c86364832099f31b249344cf78d924972679c6c9266d0b6e36482da84f3012413c46998d321a6c34e869705a933c631f95b899db1c849374ce98d9244ba393c7210e4d338e31d948899ab1daca4a4cd387f251da3bac6d70ee91d8e3b195b4999f00fc1fd826123e13316a0485592431045e07d811699870e44a1341dd81c2077265fc41f183132f609b80fb093e00349d649358aaa24d265bd4ff233532d63629194996701a400f80bc995f08444bb4cad9e42111c7924ca9925e4d1c3ae4ca5a37645fc44542df8d920b7a651c08f01a61e843d192170f721f0c96681630a56077a4d5c7030dee4c8a2f7c63f140a019c2cd829d13564d942f795cf22864dc225fc03f097d327611f8049027a0f9c3f24c95893e5062649c3db0d15323601a8cbc85c3034c170421781a6085a006c79d101a030c00683bc9917168c2438b3887470e341ea83a2990b09540aa82cd065932061ee803b01c205143bf4c7f82ae0fcc27487090dfa1c44a1a82d5292611f4a214c7d8dca1c62263c6f10266131a63dc30d25220c4262ad0731cde111c83b4c1981b2506a5ffc037006a37b25cec2830502400a5cace691cbe09fc737468b80724a92249c13d024d122e249868b091527fe3b5959293e300fc04291dd04c21c524bbc63b0bea0c0a49ac14309321364903888291d70a1c993800b0191237601f80512429230e17593d68bdf18fc32a84650bde19ea01fc8c3068e00fa461c8eb11ba230a475c353007d23764f888dc8ea739341438f7c80831d843a9403f91ba1b2401f8041222228cc4bb834511d5237651988dd13fe24d246eca3306a223725c1ce1704fa3f7a408c513102254aa5b8c2232bf5006e00d8e751cee11147394b5d880a1f7ca954b158d8a1d9c8eb4b0ba422077a519c63d0d8a28ca214c4292bb128ce3b28736940b1954a3a49f9844650ea4e1c29b0f51262e3b29360923318f41fa48e180923642465c6e10bda1c4a422c403121920f602491e48f53165490f476d84f63f6a3abcfb329ca3ada338c9c31f8d18461dd90b48ba31b6426785a58776459a2c3c08901a20b74ae544d58d7e46ca1fac7650e750fa637886c90552537a1c0c39d21f90c5602980510d661a9418b4279862a18fc18a930d0c760e041fa8f2500963c1c18a863b1da63c041f48df1083e232c4c582790b463c343358f3487eb012c78383150c763b4c78083e91be24c341f586710cd2554c7868f351e3609e42d188e087d3011c71f83150c32184467c8cf7096210b479743819e360fa4aa94315808e38fc18a80eb01d201ec0258f07261a0e0411b85d10b9e19fa1c0c0471c7e0c540738ef501d23c340258f0707020bec1c48f128703011c71f831501ce3bd40748f0d07023c5a18ac0471c7e012c783930d19f2027e066802b0052027404f914b29f60f2a11ac0eb07d64fcc1e540c5806a011c9d340b78db6564201ec6310b49006e00d9093088e423200dc44f0896422200bc093002e006c670819719e9006e00b80930036064c0cc8d2a8037005c049801b03120644695401b8036005c01e809300b6033c021839b0d5e1ac42cc859f022602ac05b8cc3194e)) (q (ReplayFast.packedGroup 6 0x93411f8ffe9fe33fec7f8824320413fee120824f04963fea800d001047e408a888d0ed1ee9440617e91d0a1ff05443f950fda4e200ca65ec47711c9002e140800a8fff113c65e4011827204dc757400991aa121c00480110ffd38961eb844519791d468658e25083e4282362c7590dbe1b14add874f8e9e06e43a850e99cd6111c81d4e1f90a6112c2228e7e9bc737ac2238e1e9707378c5c150c7940a0f1285ac64b267d42c623c921d2b81424e26e91988ac31b1c2b04bbf8ebe2efa7f7c6c90b361bbc99e4fe58d7a43827e8c15901ea12fa7d6d2770e853e9636a85310e89258602789609ed303fc1f1812a9d671494242839703320e4421e4e15888e50143cf83be9c0f00dc9874e0581e20fc4a104def8ab654523cac80f0f2937b607d939e9a17126c07d84d6996b056c2744c8b86ba157a59fc73f15322cfc5514a99991614b42988a9899172aac2948aa0971b1b5c36986d5171931862ad8f6889b70f8c26d4c1b8ab63b525a5c0e901092d1e5a38def01c237b25a3c0dd01b23aca5a2c05100a60c325a0c4cd2a49181e35f8606902f144c1ce8816967f14dc54d4ab7956e14b42988b3e956f2d1c29b8b40956b2d445a5852916892ab635f86c316a91db63b6827704fa38523b6c76d1c0d2a9697e90ce953b09f42d1864495270b1c5204a858dc62a12543c5590aae431a542d54d0e2529de1638c8a94cb00ec01c80351c09294636b82f0947b15dcade44a5983612924efc52d0a722a12252c4a513be31824e3c8a910cd27062d183e12581238e42691ba908f57bc16d46458c8a2ab44238b151569211e4238ab711c62a944e38a65152646a452886d724962a1a471c9c714ca238c51e8a930d76191455689c714ca27044238ab706da535c6858a50944f22b43bc91148c8b2a4c4238ab713820d5c5138aa511b629dc4e38a6508ee14b42ff884f09da1824aee8ab50c8a148c65a4a27938e29944718a271b9e29da513c9c714ca238c5138a3d9e362ad2513c9c714ca211c55b86bb2352294465b8a26938f3e945568847156e271c54989c106ae0d0c51e945d14ee236c55295a1153a35ac5434fa5962a271a6f9d3b3039d27065198ab523f228cc55a951f1381342e5138cb714ed2d3e15682129567358442549c186a228f2423c9c1144e517c2a79539108d280e23b960093fb0aac16d49e38d920c8c38a4847908e29424e9c4111f5927063ac8ab5068e0d444e08a64908f1b7c54e884706e22994543877b15664d9c31e89c7868e2ad24e0d52d147926e603c832c8fa30aa419182de8bcb084c16d417b857205ec19d4229873a46c494540138b82179443888090fa20efc009822893631ae48ad49a98a6214b462649a38bd255d24c9c5310a6e317a4c4c391076126062868107024125d6045816092a303cc89e493381f64f62490c0d12795242e09e83d909361362095c13d02551ffea0e841f0ffd058e07f816291d3166436386b491cb17fc296924291b717fc2968b4e91a714b42ff87450e8e213c94f45b39952492491440c185520b6a005c23f25f21e6c0608009001616ca466c157283d231e07f89209183034490c87f49177096416d460b8dae17fc427852d0e4611dc27686090c161d24aef88a691631b842f586c70e29221e1f59464910b12b42a845ff946614b445688a111461d143a386870bfe19443998af490cf1924afb4861a9f21e6242fc25129e920c631e876526cd0b76a09808905b91fae08f82de8be3026405e422d845a17c4aab472984c2094c39447e78c7617d433f44318e4a51fa1d4c43101720ea22d3c40b073114ee2fa867a83d307a429d88e510ce1fac2ef85a70da620c492587e6906300ec65889a28b4f2184202885f0b4e271c2a189b08b4f00e435d8477216a20c441688632232169c2768a030a4e1b7c89b486186a6233242fc03910f621a48c6885f2a02169c4dc47eb91ca219c01c876b0fd6147c233863f13fe4d74430861f1f4a10e405d90092a863fbc7f285c11fa11fae3f589890c5e1ae48498865106642d44c048678fd60d4c4bb85f5118e21863b5851f08ce27fc9ae8fa504b254da41dc6df0e2d1fae85887e786a6234a2e5cdf31c46126c70f45a984b60cb229ec46f247914ee0f48353068e236c4588e5b118107a658a81e8891f0d8445741e991ca22ec0f484cd09ba27044e986d90ed623a424789fd177e26a450983bb0a76459c41d88ad2bd6242a247c9c1007200ec35f86330b5646bc24744a786c246720f4c8e5135207a429e89d3094e25443b589c10b961fac45585a90fce24cc50986c910c1172e36c85ca90c31b7c38947e786c2502a2e5d1c510c2088c48545a9807200dc18d829b0d860b22253c9a911ca14f44e983bb0db207a42cb86e52a2624cc2d486c70e261d845098723200e14ec45488a70b96473c10d89c108ea1b0c25388870686048c14c897506da0c5a2d4d51312661b9436c88bb006a00e44fe876b0e36270419383251c5616a43f389931a16278c5f1900714251f9e8da8a13121614ecaf545a993fa00ec2d4453d83d223944d486e30ed6150c67e871b0d5a284c4fe89c106321a7435b86c90da624cc29e888512a116a6455886321fa23a229ec039006e0d8414d82c90fd61f9c43190eb251656744c9853d13c507a62fa89fd0bbe26a447281e910ba219c43d89d30dc6) (q (ReplayFast.packedGroup 6 0x19e433a80731a7a1bdc19182d1219243649928fe901c20f8c13c8039049250ba62fca9906a648825edc4f51cd22f6c293816f0342067c8d2814b09620742430c0ff10c1314633685f095470e1c62880ef208d17c607885f089eb317c27a835315462a6c55891631521317e2528bdba50a15445ed4c51870e0e1482391e320c6156c8324c29a31e4d7a5edd0d11f8a156c1c390c9132719e482744f598a231c436a899318be11e4668954f155e30a42028bdb1156229c8c684f502be06840cf80b9023a047c1418b071ce65044634529f899e3a1a8ddd1bb2503213c2ff4e69a52239a45f38bf317aa1b545ee8bc929d22f02734cbe7252218244d4c9a91cd23172304c609299d21d63728cfc8c134acc9008479068a0d0c1ae86d50bfe2394427815f066621d48dd81a1033e18249408a3f023a047c53d80b905062a5473986bf0c89475e2fd91d69cd314a47345291868e0d4c530834706a629ac1a98a5f06a6458c52e52858aa2436a141c5fb05052f9eaa08bcf17ce2f945eb9163068e2f1293fcbc108b22ec2937c66124dd48ee30b861f0d011bb6376923a9d8b38b41408ec4a4ef1984a5d5271885649be336862aa4db42fc86f85c12035422e1ed83e12115384e1fd83f70cfd37fe7098f8f01b637fa709c0df01b2384a934c3fb07ee1a0a8f5c3f323d536de02183e107aa36da21dc63f0875498e4db89ed073a261a878d0f1112618244538746891b11dc246518781fa461a92ed0bb2666406292bc06d052d49460368069052d493e8428fb10ab241e2924c39b0c1d490e31c87da891f1b5c247523d8fb62a5a48ac5f5122948ae39186d3245646f2704c6491c110a0e31f85f50a2e11ac05d8282a44718fc23580bb087710ec340521f86520212873c47721ce54aa90ec3610c1548663178644a3af17d4a358516984753140ce4283850610fa207c04f23ad102e20780cc8507102ca6e427f984609fc1418e629c2b0f5c70a46158c2a189c21e52159106049c07f8ea4a42314ac9ac5207910600343d951b181fe4e7a75bc1771d6d33160708cc4a07f06d481f4239a4d608e226dc14709b5231e0a388c6825304dc0944e9f827e3a7a103c23d040d43be205957090df15344374bf18c622fc264ec0391939046e01b811a991b036464647db86be1f6a789c6ed1e2505ce31481729c131b4c8c2404d809a46c2495c54f21dd17e63718e090e2a17e4661892aa22b04dc88a51fba4a6508c26544af839e12bc0ea506b9db647ec835492b9256132a704c6e30d3a38242655203889e40ea79ad02b1e1e0bac8114f219e423cd42e08f0682c7023c0b151fb858a3fb2734c9a918cd2cfe06980df1cd12a6659f8a99156137d613b827b1be908e68768239055a0b6a10ccb4f04313a0674090a69c3f0fec274485397820d0c59846eb9c3e1bac42940e381ae038c73551f98e22452a8f8c0db01ba4112728c0db1ca1447e618840518c9379e88f8de69d4704fc09c8ea29d03113c74051eb87ee10da8f3c15d09d1479606980d91bd50e561ca8484a3c30e442425143a28641626d5c69b0d621abc6d5511f81be447a8a1cffd0b8240ea7d0c0bb03c60682719ce332285002e06a800a8fc33e843f0514b9f42452a4f8c0ef13e14776ae99058a3af03a44f8519981de17c25cec6b922f92e565ce8b95233240a27cec13b1f39025604a80bca3ab1f441549108a3a313ec29251b9a35e066425a51b3a766066a8d8c0491e3d46be30986230871469e309862308812d3e5a79146a1fb4de40bd90fc969f2d3c16c5199850e3fda0a5c101029537e66fb83831bf13e76176800a9b033e3c1c18f9c9a3f360468f4ff180923fc25cecb9d1729392e13f82831c95465e35c8684a3070e141c39020a25f0fb41e74de98b2a165c63a42d784220b5c8c14d779bd235da7f8c04d225d37f611d82371fe137a606f8de89aef37a407180db1bf934de62d93510c8932260218c891aee2a7469b51958c32575a15dc59d057546260708049027250f4a164f0580923c12719c0df1c65450e71980e32285461e9788160a307167c35a518184ee1912782c04d00963c12718c0491c6141260298253010938f60238e3c9c8b4f2c05680891c892a962ac855b20912a1e5438aa49c63011c718517f8112502271bc0e11c6d38361c28e0c9697013c5a5517b9eb6385c65f903085a70b4c05e516780a602128a5cf951ccb0e14811431f85da0c7a728c0d101ba3992708c6c906521c626f4cde901b203847084de99bee03747c54de79bce39340688df69bcb37a472880dd01ae3792728cdfd01a239426f4c0d901c2034c6f449e38dca278a720c04f01ca021271bc0d31d0938ce96792cb1cc932061f88c80992738cc7208c931c6d379e06c80d31bcd0b867358f951d920b847ad4c8181e232027d0c38707063e82886c13f2219450e06a8e50a1670f5c85944db8ab6136a89dc3871d7544de0a78301026944be0238e36a23f035406d8de4825303ec0944e0784f6381a886c143026e3bc274fc139028e3a7a640c2d30145076e02681da965f042409a4ab78f4632021cfc6c72219001e09f9303165e1e9c0038805073d2ad655b8ab4a22b012401b877109671eb425984e89fff056ca0f4ffb8586569a25ac6130c4610f2184c30909691e7e22394050f3e1eaa7cfcf9f07063e427f8cffb1fe2) (ReplayFast.packedGroup 6 0x4f46704ce5809601246724d35848a08fc69a4df9a766411a68ece0d1bf133ae6758d1d02763382675c139028a33aa84ac40d212940063d984928d43111c35044bda0f2156c83e4317897a052a125c24b20010c4618b831098c331847b65003886647f26d8c3d507be36c27cdc63f2a4d3c46a9e92fe9ccf0f941f190b297cf399c7888be71f353f86378831282ff43f40bf803283b7090c0ed4c9d972a40a48018fe121023c54737907b01aa32729acc1cb0fc14d5e070943ca21b4da419c4d938462364c38d4555a10a41f42aa9078a137426c822485590aa419a84dd03b1cd640c43cf8f5a92f718644bd5095a4762224acc4f9d9e66406483490531f3a3a3a74fc5cf27052156746904f1e5e3e7480b467190aa19c43224e999d3e3a6234bc6970d3a1312848c44b259940560218cd71a1e4eac6e54e81a02a3a02756c03700723ab280ac445089639ea75ac5551f193a668868eb5027a3a62205c40b212a43141f09090907b03ec41e440b87c640521c9d009081610f403e83929ccf051c733440b881610f280ac3dd07ca426a7facff5209608fc80a4ff5848609347fa509587be0f9c84a4f9989c6138404245eb8bd60e7a51dca41147614b451c4d5586c21b5c6aa934e958b0d745624b898ab63da21e5c2bb0e3227d41e549b986e20072445c49b1f311b6e03d89b88c9b1b6c3268b8890332fbc40c888a957f0d8c1b08abea6a70dd48424a27944e401a2d2c6d90b492ace55980748dcf116437346a187ae1a8229dc63b0a7545761b1955922ba1e5a9a8c5970c9a10c29a4c03107991fb62cb829b04460c6c1af87ec989f0d8c1b08acc9713088c1af829b06361fc24e1c6dd13852bfe6278aff0e862e2293cc35f0c9a49e29a3c637184110fe233863f087d4cfe0c18f0c96b70d845ad47358c7a1da439a533d868a2a02915c59724554c5e2ca9316a3bf483c8ef53398d924ce2597c1d7165e075299cc9810e2d4cde0a79324958b0d8c562533388aa562a6ced5c104463672609c6b918254cc623c80b6a64f099c3ef53238d4e1c5a3efc4050fbe570218bd4b1062d4c4e4bb8644895311d42544ced854633b2987d2f108714c3618d829b06be40727cfc1d505c60742383c7071f3d05f635786a302f94bfe20693eca5fb09b415b81fe82fb1ac40be951aa5f300c4a074f9d81aa3e72978c6170c3e19ea975c6c9228e4ba63538714a5b3129486d52d58d3a1a9438a4fc381a2442a75ace9f221a3ad2125c24104963ff2009c243002512d6021839b0969143613780a48a07140c2864fbd84b608427c0d4cd20520dec7c74f479f023ea41bb8f9a950f2a1c7e14c6198c23d1a543ca871f793f0e5438fc28433097410c52cf868a4f2a965c1f729214b26045808f1bd54b1e7a385571ee538ee02480471c754a9e30b861f0cfd4a462f69382a4ff1b947dc501f8d3e0c4a383c387070a407a37dc7070df61ad27e5c6190c4219fa7decfcb0aaa3ef290fc0fd289a53ba90ccb3b099e2d0a8a6c38706f640aa706c3871c194506a73810526e542be07e944d2265416e0b1936325993e061bd838520b50bae1758d68980b18bc6024ef187ce0f6c8574e67827a05247754e539cce3e347298f9b1de23e747c04f11828a04e47885109a1a63ccc24d90baa19303fc3c946ff8dfe1bcc35a50c18ef22fba852cb8d0e813eee1ed90a49f731b2499e4e679f72037c0698e669f733e3406a8e529f5b121c6854d2d81e202525f3c13b1de12ce65c687448d7b1aec35c86bd16711cf660b873d15f5082e10582da935318dc90c40998c560264af2473d986e2e141b58c4483f709540fd4609945229547d68ab880e701cc1498fb90c1201cc34d86130e7a2f9a304c073052601cc34d86130e7a3ee46ec804307364a4430489a9235e19e42a8904f070e34b2304c0730d36184c39e8fb9252226a42cd8071189634ac304837b17ba2ec4ab18bc89f733eec0394fb59de63ed424d8fbe964f3ee4593506385520c8c94686e522112c9e593834f14d53ee61a18345148101ce51980729ef31dcc91843b3952a0d145e4407380e63c941d992d8954745048a443b380e63c941d949818656487a429c32b065248821d9c0730766317c8a68bda8767430437480730e5a05c40d0819f15463ee442986c9023a047c1d992a905061a949d99513264a411a1d9c6c91f723efc396906309621acc352850109023954864804701ae3f1c38c951329264c944bb8f791de60ecc01c813d13823eca429c171145e214c206863f087202e4954898109061204019485390a6116493f83431655430603990c104f205c40d0819f085603c40aa850d0a2e4a9634e86a50e2543068a6807298bf4a9462f85570ab24302952cfbf1f8a15547dc52858a2e1c4a910c46b08ca02128a6c72d02e206840cf842b01e231448a6850c930326049fc81550bea4cd28a6c40d0ce6119499a914d02aa0ca44c050c98e1a196c33385f505b618ac0fb95eea0cb4fa49b18162a0c7143430b861f0826274ca6286f30cfd31463308c50a08f0dd40e74f85a13a551a6c0c3871b0139a601c8047138309244e04c6982e2142a62fd0c90ab643425edcfc921a6155c86d44f589ea0de41bb8f8489eb3e5c1c18f8684f3452c33b871a80e72f6c27a8e6918be1cbc2a890d121b63f14aa78147070e0e14364904f20ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63405880951a6502c6058870d1bb102c604d818f0127002404d93b700860e6c2cc80b10e1a19e40498d1518b658143224093812602c40048679070e35ca058cdd90127026c0048199276e024c38685990129024e04d800903324edc31286b1067e055435186130d361c4c39b8677122235ec6b280b10126047469a40b18096010c01d805100aa02c410f838719fe320c6fa867c812b168c33c886a812712fc0758da68013026c9db81550012010c1cd85990b36167c2ce80930206534c15e8323270202548d79399031a498c01980871b7e351464c8d5f083e02ca04ac09b031e024e04981a10126026c9db80430b32025438680f9059e168c9da8a9d05ad03e604a876501364edc04980950e1a03e42d1c0430b3234ba07cc0090126026c04a93b70e1a010c1cd86230c2610f42cc8c8f065204749318da7070e4adc64440958012024c9c586b10c261a6c39b809b276e1a8c021839b0c4610f435785990b36167c2929263191e546c191811d2702369c0e480948127024c45b8d2a8127331c04d93b70012010c01d8599012603e438688b72732372c6a28dd7028e09242d189eb285d22de0cc809a85af350c2ad8d4081f3026c0cc8dd881370b5c38680ab013603e40b7861307ea357216bcdd901f30b5c45b867901f10b5e45b870d05ae026c0c88043073616640558d36916f34c416bc2d701f219e404d82d70e1a02ac0c8859910d70e1c64442e98b3e1674292886b1b850b5e351869b0e2603e433b811b870e35ea04dc19f146603e4004819b0866149417486b10d361abc351951b01f203c445b870d0ebe026c00b80930392329c68c409b80e21894358833f00860e6c35186af0d5216642cd859f0d36357412d82d727c20af49c0837501362b149d48d991aa636546828ccd18d6012c08d48b78d361a8c07c800911121c4a435c06f00d211c2148c3710aa103e600480430736331c43591af27320a4487e80430b32498c92d80f91ae2372a435c86b0012010c1cd86230c2622dc9d8938b032210f43b291d0916f21ac00480430736188c2cc86130b3e16740c8843d24c6370c85987650a4921aea9485990b3e0a449c594910eca1ac4898862516490b3e9f38c82852354a400486250d6216642cf8291067e52448988765163d0a46a9480090c4a1ac42cc86130b3e0cfcaea8b1f0227524489840ab80860e6c309859f04b64a0a004c0ab142a0022055c1130156184c0c680430736188c004818f08820554a698dc1059e0a441948e2b030332ec3b341138302044c0d241818012119c69680aa822702ac00486a30d36159c28f85210afa1c4c0c0826308de1f5ca2a88dd116e044c3b3c0430b3226144d9839d139d044e351869b0e26167c2cc95ef20ee3572055c009142a0024435857d034221ac00485710ec21d9c08986250d620cfc6478323023a02ac1ba81d490d7002408981550d461a6c389818104c611bc71588dd10d623c42b381a091e3013c0e8486b8d461a6c389826302aa242a089c0090aa61a8c34d811311e21c5a089c0090aa6186c312886b0646044c0ce927b0ace15f48df8cbe921703c40c0846705a521ae5a380430012154c01d86a30c26166c2cf869b2746044c0ce85670a4215f438981810cee098c23787d711ba2fb400b88b71f3e013c995938110d654246e841138012154c08988f18afa4052421c0f10179044e00480f10d5e154c35186b10d361c4c0c0826311ba044c05590150ace074210fcdb10085002634d86a300121c5c6cf86752c05002666385530b36167c0048155276e087c421810311e2063c6f2858b0b26048438683232702321c4ae8cab1605210e3b5821f12ae00249db85530b36167c2c88c8f06464e0464380958162339404a80170d461a6c3898cc7008600ec2cd859d236e325c4218495284a50bc6948ce112163492647c6250d622c9619f8d34843f0024021839b2372331c2a9859b0b3e06640c6858b0b261c3410f8323023a4e04055809b19562c94643c54502952c9600b8b038162343210fc155213a0484013821f0db602f210fc21f05f612c40e7421f8162005c04d8d26812b352c11e8d648013331c2a986a30d5e1aa42cc859b0b3e1a6c5a3809500122c0c6998767164a096c16b93e1057a4e0464381a5033615a46e0816f043e015401f421f8d5e1a8c262804b008600ec2cd88b725ba4b141b295090486087ca788cda964b34cc3b386b10b3244c40cd816f145e2c941d992b9069e353c3224b038aa6025438690b2812b2d1c66385530b36167c5818cc9191e005c04a93e12702026c67281911a1902566648b031a661d9c021839b032246bc04a4d7191aa335a04ac09500d20a4c6ae4cc9960634cc3b087670aa61894358833f199235763588d5ba26234d6517920499934f8465f4b038e1a164c0c885530e1a010c5818dd090d7010c69a8d7110d6332264bccc7008600ec64b4d2799ca3432058c0b11c193436021803b285e34aa64bd509192e34a2663c04307ba0f7c6de4cbf80e20dd45629046968f4f449ed40098086024c5a38d291a4e00246414c878086321c6ae8d5b0012331a64bc04300761dfca8488491b7a343465f8c96a1fb010c6e58dbf19ae002464c50b3808637441ef80431ba2371c66e8009193d411e0218d95199a4eac6824ca781aa329a697cd1519062a746974e0d9a52) (ReplayFast.packedGroup 6 0x167e00490c28b3b00244d542f980120be21f4c00907d1166e00494de8b33002487140a1801202822bac0092271140e0048dde89af002467b411180120442165c00905950bd600482f485ab002416a44c5801250d225cc009097112d60049298885b0024216444380124ca2220c0091f8110a6004862a87eb002435a43cb8dc64ce21e0c6370c6a29f203ac53900ea445c8e443a98a72538c03a437d903a088c2ef8d8514a10d9631f9364863f0e341e042f78c32188433d42e9805600c4208889085bb45848cd42d78c9e4d3a167d565269e2b420bfd37902fd0b06154831285270d1c5db424f8d3e4c8a123c3ef2291010e1ee8042845319448ae421f8a0646aa0fec6b31d6d060606882dc812b04ec04a407789c201da0bec2f71909046e35f8bf08227041c7594103828e2c2a07cc617085102ce01c89c0816310d41d440ab8a6a42c204ac241063d024e1ec8d0a80ef1a5c54240718d7e08a2009c3db0025010e20f80dd0886507201fc27719bd005e07b83f71ba90026311801700860e6c03b807100d201bc01f80090b0a4fbc01f800900ee1614038801700a201bc2cc8193196a125467a8cd72b4e0af416388f51a8901de0048077012a02ac0c38071007e005c02a804f00de00240218093196902ae038803f002e01bc00486a30d5e068c65a81ad22e502560388043073646bc65980168127343c6d98cb91b7e12543cf407780e2010c1cd91af002e00fc02a8051001213743b3856f19dd01c601f801700aa014c02880090d6216642cd819501261c3c38593df228e23d4665892d1262245c415807706c900fe00b805500a20024021821f007e01c40c98dcb1b6633d47d68cd680e300fc021839b002e188c3098441012900fe31280090d62062c19f819500e21d9401f4071802e0024021839b0c4a1ac430980930e7602548d38193031201c204ac05100aa24ec0c040938d36002431286b10c26062c0ca873700e30cfc01fc6b1002e01b42cf85990129005e04980ab0cf200fc00b8009012603d41fb858500860e6c311807103264fba038c03f01561c2c00b80710d62451c6d481028157005c1498071001200fc0ad809301ea0fdc042861307ea1a8c358869b0e2a09740584071801200fc04980f507ee184c00b83f51302091a01fc093015600fc03840ab81260024351869b0e263f4438b4017802e00240ca86b1228e0a4c04dca331a6901c63398d9e802f002404980f50c261a6c00b83f70e1e260416b40178012024c2bf81d90086186c34d8293031606540cb903f002e1f5ca2a95cd02fa087c03884a51b9a365c66c8db51a220cc40a1848701fa135c5e28bb5144e3e8a049c09b2ad20024049809b199e02cc055861307ea0a4c35882db00860e6c2cc8d871bae35149f282c116422d4a04dc0ab013602ce055811b012502c616d8d3481570024049869b031606540cb84b5002e05f451980090af61492049c6a30d3600fc38b8d9f012619d404dcd87070635ca049c03f1b3e1a6c35187170cea1ac401f8009032a451c0cb84b50d361a8c38b85811b3e4e5466580f90526062c69a86c50a3601c400b903f012628ec2968345163900fe004809b01621c340558dcb1bae00fc08981a3276e02ca089c0430d6216642cf9491032633a46a28a7719ad02ae38680ab020502c66ec809b8012026c0cb82930d5e1a6c0ca818b0b021c3435186b10d52166c05591311a6a1b1428d8071002e02c408984c5098204cc1e54113956a2a641a481fc8163010c2cc8ddd19362a746a3409b8d461a6c38982630c261cdc00486b10b32167c0ca8293012b084c6ad40939aea36241be8d96802f1a8c35481b7036636aa004c6b10162044c17480b102260024049870b012a014c12780551b6e010c01d804500a2005c675877f0f46561c9ef805500a6014435885990b3655a416f8ccb122e24b4498857506ca362c4998cda812b026c0898094813700242ce811301621ac40c781990b460b6c67982591b4e309c0748f9901360b3a127c67d049e090c6a8467d9b1609046b142cf8c4a1ac419f80b102264bbc049875f06ea0b3c03845a3946616740c78c8e8b3b28cc0588113052655a435882df1a690b3e5628d1e812702c42cc859f02261ac4049949105b5024e1678009004252d405892ed0d461a6c08987150cee0b3c021839b1996247c2ce89270b4624748d780430736188c309843d008a024a2d1c0b10d461a6c08987150cee11646e3459d859e002448f859b1262015426e91c112450ba6ab482da85af1cdc12342cf81621a6c08986130e6e1ac4ab482db048f0a4c69a41138226002408dc70f1bb1044e08980090e1e1c449db8199048d044e05885990b3e1ac408986130162010c1cd862302364dd48f1411b823634f40584247808616646f08c9f153a352a08dc11b0162184c12f80430736188c9ba8296823702c4004815d244a184c34d870f0e6e1c4408d819b048e15dc17442478c26186c33d411ba98a007c7ed40938322024a081c043073616646b98dd71a8a4f948c040b1801202c4387960281f3010c2cc8b37169a2ca2059c0430b32375c6a28a9d193102c608d8d30813742740a581c70b59024e0218d311b8e352c66e8d131b1a091c55b93fc8013002404940959a560e146c34093ac0600246cf869b0d4619d438b40098b32026c9db80090126)) (q (ReplayFast.packedGroup 6 0x1bfe29386ff187214e460846ff8cd62f144db933e8df345545fc466b868a2a4231bc6e30b35137e23d89d31f9d0e46372876b0c1e23a467e839129a112a6254835314e112a65198c00891f0aa494789e31132387a18bc5970db212a443d430b86160c5a1a5d307069509fe13f902a8703474c0e590f886972b141a5436f9c961d4a006c0d7088e003219cd4f11db50c3e41c85a484f31dac13c85ed061e0df49b2861907020ac41b7871b25a60ce21b7c30f0ed60e041b782790bda278c26e851505ae0d441a98a37146a458c52040438112010a1c0c2790bda1dac18789e3145d0df63b5857708de11b447d871a861f09e40338a050bda1b843b5811b0aee1374341872925f2456213cc51f0ed609e427284e706fa0e041878565091e0db40b781d4891f1dac13c84e506fa0e0426f84dd0a2a123a26fc6e5053a183c4bb85f50d8e494c12c89e3248a0fd2187c6e501d2103cacf830f038e23ec80f448f945e0a744f186a3251a197c3358d4d259610a21c0c76b04f215dc8fc8682861f1b94074840f2b3e23ec34f830e86fb09e42b2837d0a3e0e040b784e709ba123c0e895110296009ca62819a891f05bc98093b301d256cc06680272b890e061be82790aca139c27284dd0aee1dac14e868312f617f438286f90b4605bcad981d10b3e39040cd40ab877602aa1bec2790aca517c1c0837509ce13741be438184f21594a2f85770ed61a0c38883750fc10df6597958101d25104a8842798ed6046ca9c876b02360df42c8846f08da23ec3b5837d04f216421bec5150dca4a3c67e837d0702585435e852713521ccc8c8889721d646f460a438186a22cd21bed28f0a3e0df48d4852724ca42221bed28f0a2a0b5e1a883531471046e53385210a2a0b5c1be8c670a3e0e043648c0d18921dac4658c33023624bcae0852718ba18dc2c8411b98923034426884b102a20bc8fa8bf302de046c48e8c768703148416b837d18922d64361851518ce11dc28f8c0d19a21dac61983811026212c49795c10a4e31742c8885708aa34fc63b43818ed62d645d3927518f217b403386e111961c6ca0a8cfd09be31dc4e18c5c86fb0b5c290837d170a14541c086c918761dac4658c17091e4b6c61b8545212618de356846f114a145a1c0c2d70a420df45c2851516760d8436b8c3b182e123cace847325b622a461b87ef0a8a1b8cab382f286fb0b5c28a851f0a420df45cb876b16f614e4aae884d109e218c45683810d92232c5d2886706ae547c907438196e62c5c31b8a55123a0e045d0463786862d9a1bec37d08ee1b5c16b85150a3e148431b816f0dfe547c73b83572b2e20dc457917717e91bfe290851f0a2a0b5c1be8cd108ee1b5c1b088af16622fd436195970ed611dc36b88af22ee2bd441b87ed1862232c2f6806709be505438d46378ed611dc36b920f116e22bc5fa834316621b244658c310c9245dc29388370c6e16421bec2d70a2a147c2908c0319a21dac612840106fa2d2436488cb15522c149218c6486fb300c612864f0ed61b5c6688b0506fa57ac29388370b22215c22a8c630c624c5c1338aa886fb0a6c1b086d7115622a48e287ef131e0df410d806718c91bee1b08363159512461ae8b5a87970d4c530434b95a60d6457342d785ae1dac28a852119a2147c37f849107820f2c5e58bfd15fa0d2c201893311e10f2e28f82d706ea145437f84910ed628bc37d859108de11b4aa8933913020f2c0a586a7228d1bee29392650e7512463b58ac509221cdc51786c911961f5c2c8846f08da24ec37d47d78a4e151448f4491958a1dac23b8a2f0d92232c3eb859108aa11bc236893b26721b44457880709211f5e293854512211bfe41586ff0d760d1c4ab463788de11b41e54491868e2ea216bc4910ed6145428f9503123a18dc62787d70d761ccc44f8897102a43ac4ae845505ae26143a18b6c930b1aec65b8b931a7e2dda16bcacd05ae2bc24aec5912126149c8d68afe923b1dac307895d07e211bc49d47d7989e18dc5fb8b7d151e303c57b86d7080232dc34490f689231dac28f84910fae1154237846d12761bec23b8807123a19441b195db0a720d4c5364807a462227c40a9463073a0d4c32246fb8df60f2c35e890b23262bb465b8b748faf12440b7876b0a3e1644849895d0a4e1bec8b1898524aa1b5c5b546fb8fae57b45e98c1289231dac28f86fb135611bc236893b08aa05bca83898506a61aec23b864515160e7469f853510262a84403882f07964a2c5498490935705bc3b585910a4e2574a838985925e21344258353102a20bc08d864492bb14ec2fa84270c424abc38d95b30db624ea4abcbad16be32dc56e493b8c1e25dc2fa83ad0e3600c44c08fbc92671b2446546378c6e18d45394923a98e489248fd17916712476563848f15d124465c6925492170d4c53748f1970e48f462348b79782123c5b3486b98022f4c5fa482b97be0d34555481d86a62a3a3b3c3470ecd1f5e1a98a8c8ecf0d4c52e42a7854e570a39dc34717650d2e1a58b3c8e6f0d1c5d546ff868e2f0a37dc353152d1b16371847f09ad1ad65078e168013002498d46b180124cda357c00923311aa600486fa8d47002493f469b80121bfa2f8c0090be119f6004926e8c5700247dc462580124dca311c0092281026600480988c3700246284613801249c22d1c0092649) (ReplayFast.packedGroup 6 0x71c82b81cb038a3c3c7ad838f07ce0f841ed8704871f08ec03d808300be50dc6469045082e11c21bbce1701163f7c5c193cd0f1e1e2c3e587b925be4af20e3d02306923e5470b80d904b63f7c01c807b010601fc6d08ffd0096098c82c823b083641340e383e107b640c481d838f04c6096c04187092885071e11d902304c6416403d808300fe36847fe804b04b63f7c01c83491f2a385c06c841b209a0f74030805f0efe212482983771eb606f40c78f0f222a3b22030cf9500c204e40a3813f1e1e413476481cb037a0bf40e3810120ae3d6c0a580591cd6125481d914306ee113c3ca83c28837051c1f38557285d0f761a483bda29a3e521bbce1717064f321a4c05b1e1e096c7ef807b010601fc6d08ffd116e3b240b58b83063b065c82941af8a6a504a0d3c05b1e1e03fc07d889b1eb5053676483d307ee0fc41f5904d2062571c81d8143071a113c24b83bd25ea202a02dc1b1035e39ac45b8ec9029a0144815831d034e06cc7ad905701fa023c19881610f7a1efc3d2879d1a0e408c02d844b208a3f443aa9289067a0d2a02dc08f259a032402d828729de3ff415e9414863b0b9481588b71d92017c0d381b302663d6c82b940d01fa023c1988377063a0584811805d0f7a1efc18087d50f3a3ff44758287234a55142978ada863b0cc41bb816120461efc180879d280e3ff202fd05300be07947ca4145896239aa02fc05f1e1e0514170c1c7229905160ec805f1e1e0144735831d1eb60b840a290450ace15dc0ea811b05fa452a0a2c1991c2e017c787909d011e0d242b29057198a112c0a2818110d2408a1a4c4551c2e154c82681471bde1a0c8a7883917050b86735831d1eb6034c0ec851f0aa63b24170813f03be1f0490b92cd0692411422590e920ae508c2b295c68693017c78780510ace15dc82b811b2b8e113c099887a863b017c3568f0e80bf0d24829831d208a15dc826856720ae12647ca81390aa60f7476480fb1bda1eb43e081df00be04aa1eec18f03321ad47ad431d863a414c0cc8e17063a0d247ca80e10272414c2a981df0f821f0c3d68849083650740579031082e508c81d842120ae32541ee4421a0a6063c2b28f5b2192413220dd05301160f760c78f5a863b0d247ca80e120a604e42a98d7d1af23b2407d831d1c2e077c8a887c10f861f1c90b87ad10921e8c414939f27ae045c23a82e50dba0a6c36187870f1220b420d8e6b009e046c266848907ba107c230441ba88a1fd4a0980890836108461080ac863b3b2407d83491f2a038482985531afa35e42bf904d0aca415c44c830527121f04a0c8c9527ea454490b849d094240ec14d86c307da1e1c4168489231208ec18e902302ba390445248999132414a2bfc3491f2a414c2a9857f113306447ad457f899a3b2407d80e12832454424a849b10f6571a1a4c57f11323d6c07f90530ad615ec82b904d0932124c3d788490f7622dc7648349032e385a1a4c0ff23e2022c9e581610692569a45bc19520a522968488e6a9137061c76448998316414a2bfc57f20a521ee920903a90d30b445c144b389661f02433d33b1fbd215e0c88e169073105c20f92e12061204e1f183d707ba1c16826903b206212b492046ad837a453228eccad1c7d12ee60d8ed6890b0b0ca7843919c4e38042ab8e2286fb3dbc7b285711ee10d9631d89770d8e00643b5829d122a0e4447b9244816f07942a284dd0dc61dac05b86ad0d3a12ec2c6859106fa1d4a05bc545005e17ec2fe85ed09ba1dac0f38591114a38aa017c4dd0a8a1cda00cc76b08ce00bc2fe85fb0032137484985450e6e079a00cc76b053a14742338365005e177c2fe85fb0e0a204c3b1883909ce13342fa863f0a3e02ec0f294d9050600648eb958f004a121421c852708860ffc14c80b6862f20ac4d640b799a20c0c18b80b7134a25144d3899f1336267435f9330816f26a432980b713a227ec4f088e70b2a4c9a05bc8571396273c4a489b30d7e11dc05b48578b2e194c43d83bb10d2226c6a4847511ad0c5e483890911fe240c48086bf062d20e60f2920a90570d1c4b147058e0a204e01785f50ed6147c67847058dca00bc3b5829d102620ac02880530a3e482cac787110e0a2d1418982a90b3e4832415c813005e17f4233876b0176147c4a04813805e17ec2fe881303cd006e00d88c9090e3a1a409c51f0ed600bc03588132b3603b423391d72975204e07691a3005f0794017443f81de44f2017c9ff0ed6119c978851f087e03bc92b802e8607275c4878a19135a28341b58954805f27fc3b5846725e2147c21f80ef0b26139c27290490b1e24a46ea802f0dca23dc34f8d8e805f27fc233851f0ed6164c27384e525e210fc31f843901de24a412c8303076200bc6ea867b0c4246d428e951110261b248c589f090274ecc415881306e920ae0e7816f1a69204ead9816f0242067a403c33111dd1fb696789748faf03fc17781248eb3398c1768e428ea7046c2c645b78882524c2db47498236162a39dc721268d1cde0288ca08dff47ec27084c28cd719ac5e286f918821bec1b8816f0eb24a8a37dcc3f06a62a4237cca910df20d3c59b46f98dfe2be4328866b178a26dc36482ab02de190437d8b7f15221b5c3bb87490446229c61e918d1d7a30d439b8c3908f20d4c61f945d0df11cde3358bc5152226dc78d8353187d))) (q (q (ReplayFast.packedGroup 6 0x33ec0078ffd00c23f7c3cd80c505ca1f2c06482bd257a2e0c0cc905281930554003832c818b1e643dd879b0f4a016c0628f9480c3016c7ca8cfb0f321eec3cd87a5011e0184062cec9027e03f497b406180b63e5403082d11cc90186172909d1e1e0bb481181550b51003e7fe805b1f2a33ec3cd87d50f6234047ef805d1e1e018400780fd044a3b2412582d12139018602d8f9500c20d5c8a6406180b63e5467d879b0f62017478787990f762124069902b1cca072c82b805b1f2a001c02f82fd159e155c2ac904d208a0fdc46e87ed01e2385a02ec13925a1016e02d8f0f018a415c0d681b703723d6c735902b011e01743cc87bb100d017602d8f0f018a415c0db81ad1eb606e4815806101ce3ff402e904d02b639ac143808f000e4fa43fa80c9019e038c70b87f3208a40ec1fb83bb107e019c484405d85de39ac1438495027a126c3eb903b0f6a1ecc3ec879d27d20174071822b208a16fca3e40e780a6031482b81b71cd606b47ad800701ce41340a482330b7e049c1fb83f307da04920a4c0e7209a014c030849500b63c3c0629057035a3d6c07f81b71cd606e40248007006207bc8b681f51fbe00e40a4822f10da40ec79e808f07ee0fcc8229031280a0e348f64149818a415c0dc902b000e052411b4125a0764114818838d1c29039e0629057035a3d6c02d8f0f01fe06e48158007027a039c3d982eb024a408c172915924d645b40a4d1d30695039e030849500b63c3c24d903b01ce416409e80c520ae06b47ad80ff037240ac0db8e6b000e017c0a483eb208a038c9fb8fdf03ea069c876414981fe06e40d6814922b2069e17295f3024a05363d787bb0aa213ac0b14149806245b41e691d3045e0d2a073c3ef1d3e173c9a44061818a415c0d68f5b00b63c3c07f8061209a124c3d780e7208a3da40db8e6b0f661e7404780e3018611641e14127800e3cf2073c05b1e1e031482b81ad1eb603fc030904d09261ecc40681b71cd6023c024800701ce0f4c1fc83f107d640c481d803b071a0c7c00a85bf228607bc11940e7818a415c07a805b1e1e06b47ad80ff00c2413424987af00be11c420b83c280c3016c78780c520ae06b47ad81b9205606dc735800702b606a403080f5010a459c7fe828705de23e48d483310a0d01860629057035a06dc0d4800700c2015479e4061818a415c0db904501c6016c78781ad1eb603fc0dc902b1cd6017c6bf903b213601841eb8149240e1ecc76482eb18fe408a062c05b1e1e001c062904d02b6049c735804f01ce25843f98085208a40ec1f9849f20620bfc40787b70299049e062904d00b63c3c0038127093e40ec02a83ed1e79049e05f8127018a41340d381a987ee0fcc1f6909a834f001c79e812700b63c3c7ad80552076113c0a487b3029b220c72741498f3a2034a0994050f56385c822838f2061049e44d81a91cd60524822844b01c60314826815b00b63c3c003805f026e03ec712903b00aa0fb43f9883f1c2e504c3cd87b1024e12548934149835640ac0d48e6b018a41340ad852700b63c3c00380f507ee1fcc8b3808520763ff424f828705de240c26488f8818b05247ad818703c203120a4c05b1e1e126407f84930f5e21243dd831d1c2e022c0d78161036a39ac1a28920818b06ac81581a91cd6016c7878499099a149c0038ec901f624d482280f5029a02148b387371ffa0a1c48140078742016c0034059a3ee37b2003cf0f000e3d6c02c83190356061c79a84851d91001e02c800704c63e5402d8f0f116e017c76492fb092a3fea003c0c5082e016418c823b209a05240d38f0f00b63e5412b8e17000e414a12bc05b1f2a453c2ab8348800f105c21984350332411481895c71d9203848168006834f01648268149018a105c11d8049034e3e5412b88491832385c1ee87b30586414a1eec05901fe0c646b482ed1ade3ff212bc059018a105c0d38f9501fe01240a4823b0f5e231c1758d6920ae40ac17681cd1ffa39ac12b825101a641647ef83e700721dfa0d3c0ff02920f0c3d7812705d612640d343c390921eec18e8e17288a39ac0da81ae858710cc21a904526ae40c20d3c3c32055031602c80c5028b05147ca40c580b2016c0d38f0f018a39ac0da902b05d61ebc3d187bb035e385c0c98d071d9106be815805b1e1e022c40340c580b2016c787813b034e0c6411d807b0106017c18e8e17035e415c0dc902b1e6a0bac7e187af0f6621240628471288a115c82241af80b63c3c82981951d92023c09d8d0705861e84ad3921f242e06ba1e1c1b920ad0e8602c831922950d269ac905684c701640a2c31903b2452a030d03b21d211140db905680b301fc03d80832046368412d82631ffa41641a48f9500c2071c1e1904500b240ec0a2841720a610d481891dd071a0e84401880928064ecc8744145a08a098c0e3825b1fbe01ec041807f1b423ff4829823b03223d6c0a2813f03323b220a2c0e10072012c3b89217280a051202cd02304c601840e3825b1fbe00e403d808300fe36847fe804b06923e541e1904501c208ec02c805f285e15642ad9057209a12b48f3405980f601b40418139028e04fc787904d1d92040447d805887870184041805f2006414a1c7c05f1c09071e82c805f07ca0f848228e052061018681183491f2a096c03d808300fe36847fe804b04c6416470b83dd00c2) (ReplayFast.packedGroup 6 0x3c3c0078e6b0386415c24c810280bb017404fc00f276639aa02ec05b1f2a385c06c87c3000e413400a8f0f0272003c73581df00b3155c057400780b63e540078e6b00b2001c8228559015d001e02c805b001e39ac003896102ae057481187e11d920054787800f1cd6016c7ca805f038207347ad905720a6017444384170866385c60c80c50f1d01760078e6b01d6005478780072076127cad382bd058a3f7c9f5821080b30054787800f1cd6001c02f8d7f00b241144b0815702ba3b24811805d11864f5c81582ed1ffa027c44181cd2076127c82b409f81d6221c31f809e80bb00547878ec901f6408c3d787a327b1016602d8f95002a3c3c09c80e100ba3b2402c80151e1e0174764805b1f2a03840078e6b01920704815837f2046057405f90570272017c24f903b03be0fb425940c9817e415c00a8f0f00ba3b2402d8f9501c2017c7ad938927ea3254a0c903b092a0fb48f3831b204502fe00a8f0f00b63e5407081390092003c7358007038607344098f5b20560c141bf93f50f8e408c17282ef0e223ff482c868b10cd017602d8f95001e39ac02e80afa0ae07348a6405d801e39ac02d8f9500ba3d6c0e0914c80bb055c02d8f95002a3c3c09c805f00ba385c507914f092a107c466903080bb0054787800f1cd6016c7ca800701ca39043f983f3207640c424f82ff262246c200ac05b1f2a003c1708e6a801f016c7ca800f1eb601740de8f0f0272071482b801501a6017c829818f03223b2470b8089198a41141fb812523ce12546f695a70f5e0d3c9c6405d80b60ef200ac00f1eb6016c7ca801520ae07148a6401580b63e548268147001e3d6c82985572ada1f0490b801522fe215a00ac05b1f2a41340a385572ada1f1490d87c310921f0490b800f1eb6414c069805f1afa35e482281911c2e022405780ad1182504c31c82670ca6113c43f903b07be0fac26c849509320f3c787817107021292007c0c90d92040478780ff00b63e5409c815f01c60434007808f01a6011c003805f017e1ef43df87bb0f621e743e191b100ba030c0ef849505ca049c811815505a23f7c01c80151ffa520411b80e706ea17cc27440bf8192057c05f805b0202074478780ff1f2a04e4071810d011e034c0b1816109d60cbc09f92e5259a442c24a879b05ca1f2c1ba874d22961b246bf8441057a001c16882cd1fbe0fd41a28148827f016c7ca81011e1e04e4069813f03be003c07f808f02c209ac197816309d6032436482bd02be02fc0e880e306ae04346bf8653024e408c16882cd1fbe0d14199814505ca0dd43a6854f08820fd40a691b10dba1fc466f8377038e1344388904c829b001c3da87cf02934af47fe8395046d05161688fdf059a1b2415e8f0f01fe057c02d8f95000e01743da87af0f9e212495e87ed1ffa385c17d8df922b208dc2a7802d072a44d209fc00f02023c3c07f808f02c209ac064805b1f2a04e40718357021a034c02387c10f8e485c3d680c32362017415183850dba194c81187f105a2005401c8fde8193017c02d8f9501c60404787815f017e074409f8145021a0324732414585ca0dcc0a6805c827f057c05f805b020207442938f0f01fe3e5409c80e306ae0434007808f01a612542a791b128324b94ad587af0f7605841978375028a041c202865300b63e546bf8149027e13148a541499036472c8c685ff2a560d0c59e414580b60434a91914a827f4134263855b2b15040607181cb20ae04340808d7f213a1b2482981991c2e0494a4982cd22022e0c25c92030301038e086800f02be02fc02d8d7f205607540e782871ffa1f84185810101c50436007808f00b63e54764813f01fa043478781450f42328c3dc905702c2072cafa4145821a3c3c764805b1f2a04fc007800729de0af40a282e32295051602d800720561f84143814f1ffa0c04196410d9d9203f402d8f95027e00dc0af800f011e034c02380bf0246073c1ab810d0f821f0c3e392170f5a1ee43d180c3236201740b086530dba0a8c00a826b1a0e1fc2086cec901fa016c7ca813f011e034c0ef80c50f361ef40618161021a1ebc3d1834329dd0436007826b0ca6057c05f805b0246073c1ab80fd1f2a04fc01b808f01a6011c8d8805d0dba0a8c1a191330f4e00541c287f0802b125410e8221236e00541e983b907160f2481d40c580b63e54764813f00be1e943d8930329de46c402e84cf057a0c6c24a82e5209a408c0ae89f509d1003e0af805b1f2a02fc6be8d7919f61e6c3cc87a50f621eec007821b018a3c3c0e78139236201741ab86dd021a3b2498194ef1406058a086c10d024b049c811410d80b63e5467d879b0f620314787805d05ca46c424a80ff0272003c90b87990f76212406980470192085c36482d11fbe00e43f680e70e22385c82c81c704921dc2073c05b1f2a41343c9903b0ab641149bf947c818b003c02d8f9519f6485c3e08d7f018a039c0e59057024e408c0be810d209a051c092410d82021a64086830907e9049e02d8144824b155cab640e7818a003c02d815f017e07543f0830b020235fc071c17d226e12dc4dd83f4818b003c02d8f9519f61e6c3d28ec9027e53bc15e80c50fc2053ca0b40c580b63e5467d8ec9027e1e6c3d294ef057a003c003830705c6408c9fe8fdf22a622c4896406187b2040a007c05b1f2a399402d8f95011e)) (q (ReplayFast.packedGroup 6 0x154502804f18aa0d741b181a9112e43ac8de900713a106a692c8353035223f20e0c01b0ed605243af81890a9613ac0d781ad00aa2814029804f00a228444ec89af077631548058f1f1cf6429c7b1828701ae41920d7c1d900aa2814293802500de069c2a58519075a183c0d789f7133226bc2ae8a06835f06bc37c899b1366289c4c141af8d7606bc4f7898705ba46f20d7cd09133a12a42ae89ce834f01545028527034e06bc4f489af139218141a98347035225f20d7c6d3237a0d1c453877324b20d4c0d4896b24aa259a0d4c02300da547c1089312834f0d4c473418980aa2814ac1817102de06241a383c48313057c293817d03030d1c4be417d868e46f43be896a82c7170447341498ed6006c3b2875f028f271450c8055140a283436989f30a4e051c4eb89ad29d2152c4f34147a37a22a48e784cf0b4a26b209dc893133504a61a988de824f0d4c46b40e582c6279a00dd45f0eca051c00d80e50ed6049c0948c2922c61be2094c53513ee12540358055009e01bc274929f1391049e3b58765003603940a3812713ee27642958737099a272435d860521ce492450341278eca006c0728147024e01544d98a0524961b4c4e8412780361d940a380e50a72015402980510e6e463c38586e30e1e51ec8b984730d66180c18986d70da6253a072c1470ed6271450c89f301ca54aca7489d70dc6213c36b91730bfe04ec4aa40e597a6286200dc765024e279c0a38055009e27140a689f300360392093c12702521fe44da4129824e1d9409486fb029a26d2094c14700aa013c072855300d60154027805100de27244da89b309d214cc28c8e870a3a260c24d90a8824f1d940a3806b00aa013c03786bb0292154c072801b13d214cc09389cb09d24a7a093c05500a6014439b86e30e161c3c8b9947b024e11cc35989e11fc248ac094894b201a0b9c830401b804a01bc28c83ad0ff2006c299852f13b1006e037806b0aa613a402a804f00a2006c0ca818f03a105263b28147029227dc4ed87f9139a401c4538773246254cc4c341498eca051c0278051029207940e8816f02c70d1c4b5414d809e01440f295a482930154027851501c9051e4d6814586a6234209fc99d0ff2267a09dc357062904a6029804f0b8239842239010824f015402790bd1d22111c866412586460b02086c05500a61954a4241038c6a56c499641018a564412073c643073d039674090fa81c70684aca81a481c319bc21440d98ab23ad2064c6c91be20fd2063c6c329a9031629f850b0a12187c3529344817f18d432787210a66466c44f8897102a207c875842508a6228c3a08587050a1a3cabc40b5926e0d1c48d40af9f56062470d4095a25e3e9c38940618c76245202fc4770806471a02ec4bd1f61016e02d8e5900ba065c747405d80b6396405f8deb00ba39b402a8e7f00a6398c0288e4300d6008c716805f1cba018404a88f5042a44a474a85c10b52176c498835114190256012806f076238b40288e43057a045c3d3885b00a6398c02f8e5d00aa39fc2d085b11d2a090c2e083db0bc501860288e4300a6398c6f5805f1cba008c036860f0425017e13e816a80b7008c036805b012a016c0288e430272015473f80531cc601ac0368039047a017c73c80612b0e38b402c87a719020774742406180a6398c02d80511c8637ac13e816b00c1017e0298e63047a00e40288e430272015473f805707aa017c6f591e504fa1dfc0b588491c5a3a3c9e6818f1c91017e02f8e2d00b6561a02fc0531cc608f401c80511c8604e402a8e7f00d601a4036806f00b21e9c16981dd00be3a1202dc06b00d201b4037805b23ca38dc169805f88663a3a02dc2bd00a2390c02f8e2d022e1e9c40280370272017473680551cfe014c731802503b63a540578e5d261239e405a85a100b60e8a05ac02300da084a057c2bd00a2390c02f8e2d022e1e9c3e680370272015473f80531cc601ac0368057047a07c45b4820903ba46dc6f585a11d0a0f54a348e7880bf0af40288e430272017473680551cfe014c731802500de0b4472e805f015e37ac13e8b6919be1f2c1ea878f1cf250ac05a40af83323a3a04fc7bd02c9017e06f9251000d017602980511c861d6402f809f015e017471640af815e02fe0ca8e8e815f0e1472c405f80be027e15e802300da561c71682c5012b084472e405f80be027c0288e4300a6398c02f80af0fee0252057c0551cfe3a141eb805300a21d6445a8e43093e3a4c24d8e8b1cc6090409d805703ba46dc72c856f129a116c4a2409f9d0a015473f805100a60c641868e43093e3a4c731824102761b9404a83130fee0aa445981dd03723962030d5871c59017e02a8e7f00a2390c24d8e8b00de01ac24a849f0fa63a4a02ed23f0251016e24387111d1501661638116802b012c7a1400f86ce031a003c05f00b63e540078e6b002a3c3c003904d013e385c06c80af208a01647ad81c320a6415c2ab849900ba221c217903107be040a02ec007209a0054787800f1cd601647ad81c320ae126402d8f950aae027c70b80d900c240ea02cc00f1cd602bc822805b1f2a027c70b805d1092001c82680151e1e017c60c8417110e40ec24d8059141d02be04f805d1092001c82680151e1e016c7ca80af1eb645ec5c48495093621ea057c007209a0f8c02d8f950ab6027c70b80d9002a) (q (ReplayFast.packedGroup 6 0x26b2073c025003601540288583098603141a288d8818b1b5443b405f868e275a012c05f11e6009402f876506a6286205ac05500a619cc2ec405f8ebe00960128a6700bd024605a8091068625e2048c351016901ae28a80c480bf009458a805e80cb1b94092405f8036009402f856d0ace151402189d880bf286402f89c9004a0154027805100b605340e889e902be2fa44cc851f135e42ec22790da80bf079401240458c62017a012c01b08aa01a40378025008a11c428c8523085e183c1458657237e149c00e865922060a44a9c831700ca01ac4ed89ed0c0a1bea035c06b0122181490884cf139d02464d989bf137a259c4a384790db233b2035c055136a27844e5899f099e1842022c045123226b4032c659141a015402995390516275c1dd8021201d01161458055008a273432c89ef12de2682022c6590036019414591031366434c26986df00aa42ec86983d900a640644e885c10b8649742cb88b90e42013c02d8045133a19dc67e844d000e273c0a480d5050208fc3f2862f2b6e09cc44f4065892a440c021c05500a24422012c9f701222724021802513b1010e4e489f7008627a40328a1901ce281c92c8897223201aa073c0910bea0154029947b24ba2842048c0650122010c00d81450a4a10bc07341458bea02464fb804313d2019450c8a0724b2225c88c89c900d754ac4d74065803601a403780650a4611c2032c02300da1b3491688f3042224fc50382031fd5010e00d806900de11c428c89f72aee27644e48025a2064732010c90f141a088c4aa401b808605140c08043003a05144d781450086006c02a8025009e01bc02d907920ea0f5c0108ecd028e105c04883ad20e1008603282bd0086006c83c805520ea0f5c027805b01ae014c80280511e3200840a2806b00d20114036806f006e1ffc09b8117210a1e843d392171052076c8db92cd08be1174843823f047a3d7c2da8007210656dc32f84fb0a762772032c043003641e402a9075009e016c06b8053200a014478c8021028a0114011806d00ca4d2cac38ecd006e04dc0d386a1047a08447f141a780aa41d40288f1907ae013c02d80d70ffe421403281a70f36209c966845f1ebe16d484184fb13c23f9449241a780a23c6409b803700a6401400a85f5210d051e06b845d1046209490b8849259a51147af818d1c390196012806f11ea3f8c03283b120e101960299005047a00e402a9075009e016c0288f19008a0e3403295871d99024620f908303323872032c3d701ae04dc47080650d421aec40790e1077d00860a28043003601ac02a8053008a0084012804f00a201bc02d89ad0c7a4a4c00e8147024223d41d88ec103023c6483c900520ea3b347f1907101ae0f5c07d813703e208f41c6878500ca1dfc350876f101e10641ce841d01220efc87a8a06830300740c0836311fd0606489835f06b625648d4897c828b015400d8043009e016c09f81a7050e0514519890e828b010c00d8145003a069c027805b00aa04fc14386eb03020794ac1816f0353244c1ae88fc8303013c028855102e2073c0ec8903122624146848900828b51840d3804f00b6015409f828712260d1c1b088fd235223e209fd079088e41d2092c05300a20492021c01b00aa013c02185270dd6517c4d78145134214b4298813e828b149ca2f89af016e267429b814d133d010e0c08043146626b2021c01b028a06040d4865700d201b4021863f052e1a02021c01b028a06040d486570a76010c5198996808701ac034806f00da0b4c01283af0046084c00d81a7028a06040d4865900aa00843a88043215a3f9c84b81af1b8a28044fd863d2526146c2e289bd024224b44ee8ed5057e2aca0d7c39d11ae01a403682970d25010e027805b00aa111c22c8de30086423a0d4ca331431060602a8a0500360604a9c83711056069c1a383c50baa250a0c0c145135e006c0d38055140a31bc1b68180834f013c02d805500a6403c2239012828f4a4c0118025245a1b2c2919234828b0d5c00d805500a6013c50281450dd642fc80d8129134e170445588a724da218c3b985f5134a051c92c89ac828f489c4bf875d1335051639f801b028a489c00c81470e7e00640d4413b933e04ec4d641458e7e05140d38a33028d069e0a28b15135a02dc0a28055140a2c54625899706ae006c012806f034e145465983ad0ea1069e32789e722ee27120a2c055140a0d5c09488a70ee6463400d806b00d20094036806f028a069c92c83ad0c1e27744d2955d1379052602a8148834f02dc02a8a0506ae04a44538773004a01bc28a83ad0c1e052692c90bb139e47bc4fd414580361cfc39881450372069a0a2c04f00b60154012806f0aa2071424a8525075a3dc485d90cb0f3e428200dc01b0ed605243af8145035306e40d3835700aa281429381278352049c4538129a37a228c4d34127824e224c09441a986a623ca0d3c1a90a3210346b381a683530d5c02a8a05004a01bc1d6860f0352149c2a581c1035e269c4e889bf13222f1c4fd41c1935e27644e48999178e281a0d7d1bd256a22b44de898d134a43044e741a993ee27bc3358c050d76467a0d3c1710e5a01ac034802500de18fc20692a908721a7435284e923ae0ec438c85b7033d051600d81490ebe05140d34189856222fa0a2c01b0ed605243af8189035e149c2a581c1028a) (ReplayFast.packedGroup 6 0x7940228527125e48a442684cd102a53ac2c940458b1a163c266845500890b861ab88e485bb11ec0bb800a847715ac16e40818476020410e42dd8aca046a169c5df0bda15241e2429f85ba262c1718adb05c22b7c1698ae705d22b94ad0876515ba14b414f42e986a22b02171c2e30eca0b7616e8ae485cf0edc86342e3943e0b8456f82d315ce14c414f835315c90a7e1698ae7244e246441893610a360f1456c8add0c920a7a170c2e1162a2b92170c2d3016e2b6c56b8ae7200e229c3b98ad922c648c456e94d915a90b761a98a1e85a72b5c1698a6715bd0b4e5918add15b20624570881115aa1d7ca2f952b1096473c29595390a9e17bc56d85d107890b3617d80c082231104088819a854325942ff429f88ee165c36991bd230a22a4453895b12be2c646b0918d053e0a84277840709d90b1622c864f003d0b0e2208120858305c412b42b582e234e2157ca3312162fea144c6c9055601bcad94287940a1b842f686c911961c5425692fb224e0cac3f9428394660a0a142c97b04664a22141c81d187509fe1f183e7215509e62b5824081931104a91400b80160322139c00b0e91098e005875284af002c26f424b80161b1208dc00b023509060058278847b002c174417f801605fa00bc00b002d08ee00593388467002c7e8422f80163e62115c00b267d087e005821e844b002cac242218016214a10ec00b25090856005898080e7002c0394209801648820fec00b050507be00581fc83cf002c0f341dd80161582058c00b0161076e00584be838f002c57941c18016145a0d7c00b13a506a60058f3c834f002c792418980162efa0c0c00b1e2d05f600585bc82e7002c786416380160ad20a6c00b1e0105260058ef4828f002c73b4145801639d209dc00b1ce504e600584628253002c72f412780160aba092c00b1cb504360058e2a81cf002c0b940e5801637c206cc00b1ba9034e0058dd281a3002c6e740c580163722061c00b1b8502d60058d56815f002c6dd40a3801636e2048c00b1b5d0216005847e80df002c6d6406d801623ea034c00b11010196005889480bf002c6d240558016368a029c00b112100ce005803280a3002c042404f954a40f2021c63f0aea0e5c214402f954a4102011c0231e59009625d8eb880473be42ad8f2880370d6c1ac8ac8801f3e4406c8f8a8017003c00580430036002c0078023005e014c4eb89b3004a013c02885270ae615040e789cb06ae267432795da805f00bc0074053801e002c00d8053009e01442c4857103a1014e31e95a3001d008e007800b0046010e0f2804f00a20742011c00f003615c42b6856700850086421819c803f446c3a0400f9466003c011801f126e0d0c4bc86e500a9007e00f8023004a25541b0800f126e28348ce88a90fde0084a1d4023803e003c0368053004a008c1a88931122e0d8495a8caf1259014e00786e500a60d4448d805586da0622029c00f065e024200fc0551409003e032800f003e2b14012401f803e003c00d805f0cca187c30e80250e7e006c02a8053009e002432a866106ea41d4802908704fe1704484405f801e0094462805f068e243a02fc26b068e2b1402a805312f2243c4aa82a30e8622ac454915f0fde016c93e802080b71944144838314a1007e007801f004609c2007c00b24f618a4007927306ae01a431080250e7e006c02a8053003e01bc238851929164cbc92f91a92896149c35295210bba028c0948303114e1dcc30789a9265a24044a389bf13360dac4d9400f804a003c38e835313be237a007c02500d2006c0378471082e002c939835700da0a5c19782bd0e7e014c8d4805f0372016c05a86730252229c0078303018a030c0578f5105020d4c45e40c380aa014c81b8ff901864152062c05500a6013c7308e7d1d22030e1a98162815f01540298051015e3c1c7908281121102be04780ff02c21ef43df87a50f3a1e4408b946d288a3b0c0c98e0a80b7014c027805100b63dcc003901b1e6e023c430946c80bf1cfc02a8023009e01440e885510dda04a4453800fa31a4aac09d8473024e44144f3400b8016017c2a0800f02de039c4b5400f8036002c02f85670ae207140b78545004a003c012835d2105017e0b781710016057c0128a3300be039429380af12f21df40be8859078a04344a140af86ba17fc427812480bf25b41a389f28017002c0ec81870316017c0d58055009e01440578ecb20fe3c548398e6f0112034407d8137093e113c97180c280bf00940b7873f06c606a2007c96317a625a2005c02500aa0144a55817102de0d5c005850712d6130c4b486d508f222bc4b1400ba95605c40af800b14660d5c012801b00aa014406981450aee130c062805e801752ac1ab802500162464007814501a50496a438124801f2464012805500a2034ca38800e81a70d1c4f3400f8ff6017a005d4ab06ae009400d8053009e0144073800f028a05240698147202e3cbc7468fc50272002c4c94147828e0092069c149004a006c366922d11ea034c2968343124d034e02a8053009e014480b8f2f1d1a42dc7e28fe90272034c01c81f100164fec827867721b1052601286d705460cd430684f1028f14e429689a0828b0d5c1a389f3197a2712073c34511bd003e2a980e7004a013c028805b1f92436c79980d30a7204e40ef87c1242e003c9b74125868e))))) (q (q (q (ReplayFast.packedGroup 6 0x31745808c1f19ce55fa081c103153502a601a827b015217347ab8f5907ce4b02081ca81151a040c54f425f8aa20a4400e425985561cbc354862525124432128c25504a20b6a112c25907ee0aac0b7825f044a03c40f1819a84bf055c0a384e884b31cbc2c2857708ce56cc0b781a10c3218842f8424984be22ea112c215228d085e15582db042e06d48a58259256d085ead9826d0c420aac16d82252922085c29d422599e656cc137826d19f2047c1b68225049604d2112c2ab05b6041467c914b032a3e7210bc0f7227907a602480371bb507260e08682837f20b441790eb113a49320acc76b00761c6a0a1d04f0706419a0a0c1590b5104860b781a08217063c039410586da43b206fc0fb028103561689238812718fc1f983fb261d01361e883fc807707943b5827908de11b4036811b0032041401d865d0cd20a7418a876b04f20064237846d00da046c082803b0bea54c42fe88dd0bda02dc7d3804d04c500ee3b5827908de11b40368215124600ea026ca67038a024c0b7834a80771dac13c846f08da01b413185270236041402681c303921dac01d80190aa63a6476c80d51f7e3e3c7e38ef3049a03ec46a8fb302424ecc6ff40d58ed6434c3b5827908aa00642a9837d01fa4eac06a8f3120a2427c06f94232832126c85c40d587ce0354785902f0256508c24d903481ab093406f8121214101363b59289020a09e4237846d00da046c01d80d5009900ee00c8037007607a47679423140903563b5827908de11b4036811b04c6041405b8553037e053c0e58a671b4204d45ca810b06820d2c7658e6f1f563d7483d8143042d013608d876b21ba046c026824d0492090c7ec90ed1fed013608d81db1d321dac13c8019016e154c06a8b3f02420134a3e85bf10a20f9c1f0909883b7012471e404d82362cfc74c8553009a422c869955f22ad0486a11830b009a168477892c081ab3a647df8e311f1e39541f380d52866455c7da94230ead04160aa876b03ca09e4237846d042a04840828027044a534c0ed806d016e4a240a58a67019a073c19f8374862f1654360829b2bfd0c562f8819c857f4d0c0778750855f0abc254413f827e39c2157cbf5181a2dcc575836b1815084658a8210852b0d2c9a942118af609042b2945f0aee13343b58019016e0c5428a821118ce31246068c5d08ee4554914884b18ee473c9a58c330b4a31e2108c0b700321dac26684e709ca15942bb857b04820c5428a8295063a08442134295899a4b6c36a829505060abc8aa884b239e128c1db8a05188a02ac60b4295a5b6133418f8211057e30246018a7b15d61654319865104ce0a545fa4211a8be14ec2fa89770c4209641088b4b13c656cc1ba8b2e857f1b5426694a9057e1b840338655106a086c322877716190afe1e782bf062e48a41ce897318490c5e18b8c62863f109c34185df0bda0afc8728bf5185e48a4612431d989a12a461b922918ad0c5e0558c2e862b0c542bd8241016e145441b43158af609042b2945f016e317428a91db18cd0c3696a850e857f31946399229181509e62c98591047715a411d8ae304f20afc29085690aca08ec28a928f10ea081a15fc2790a2a0c34141872304761594290851f0ad2149c6018545189a4b6c36a8b052bd622ac4548863105e4a3c43a8b4918c61b043d4839d25160afc58d430d84f2148428f85270a8a21ac1868c37125e213c45693d516010c3620195971219014e27b805286174d0ca98868286130e64019430589020e62181c69f25d10846108911d00620eb430740818d92020216ec72d05b90bb611a82ec86030cbc8ef42ff8cc2184a17ec05f111909fe1ec827e85f73c447cd42eda7660e4a175c22f1b250a5639287de81f3187c07c4227833647440d2420798ee00f463341f18c7e10e2049d07320f63c54765906d090e024a006c3d7001900e60f88039047e012c06a82950fc61f943e587d5040e1784113429584920354140829485d30fdc2c28cb485c7093406f88e084eb1b8c274420587ee4c520f9c533003e1a1c8be417f890600ca0b0c17b02fd00f601e8019020300f45048101166630cc1aa8a8a820301140b09259080a011423b85950e4a31c4080884d157a18cc6108b1282c311dc44b911902c231c40808c3282c305845458897223254ac5584161912e446444f859502c21014a95873b161105861a78b3281bb1c945ae4045808a2cf2056ca331891011654b8a3306aa312201ec03d008a0d44046ca33157901161a7803d8b4216543928b2d167a100c3188aad08ee0b8c2a98205008a345c3ae84d5007a037442e886507c6446441984f31a460ba404580fd29de1e843d387b910521e44056845f089205841348878808b2cb41718b3d011a1684556889f0c6248c40228b58811b2cf4318839d0806218c40a928b08464a8412480dd07ca0bac0468275261607ca175cb3d073a18c440a92a10806108c06e8863251608142a985a1155a24e449e85950862112422f878d104a2124174882d223252b413e93ca85d311dc1ce8d2302861222102c631167a0e742018939127a16544978ca924522ebc426884b109e177c12483e7102a20bc45084232542348c22a80dd02861dfc3e481f30862191c102925916b108163b4863d0cf507ce0f9827504090b8e5968b3d16a220445994045967a0e7420185210ed6) (ReplayFast.packedGroup 6 0x2cc71880051c7503f674e8efb1dde0b1c85740b39d3202cc77f8efd1dce03f474d41839c5e3b747348ee280b33a64024805902323ce40598f3e823301240c180b31e9604647534183870e3d5208cc049090e02cc1718f4880b3012476080ff02d21ef43df87830d16093475f8fd51fae121c08c40479d82102c7198e99008e060c0ef804900b1077e7558f451ece3d849588f6a80b303fc0b487bd0f761e9490d87830f86077c75d80591ef5077e0ef8225048a412c82184cf09b5060e1938ef6808f3a640c18047064f3b947938ea11e3a3cac07ec0fd2575011e0238e831c8e2e247444047ab560e1c7ac40058092011c0028e291c724aec71a41839cae3d14ad58ef681e3093442840a3813605e438680531f96026c0b9833d037205cc051872d064d014e3b586610cda0ecc1da80f10db628cc39684291a6a060c0d3826f04da014c9548470864f188c0cd40f194661c0c07885991a6903c651983b300da03d407883270ed61d7c381870f00e60ee425a8d348773120c27f95c4876b0ecc3b5875f0e5a1c0c387840d0822104c23880f50db6058c312836709fa01ca1d9ca3313ea46a469a40d79ce2035c83c43af8aa24b62159ca332a7d039615994f6801b003498e90008143198c33780a0803f291c5198a1d075e295c1b18a550ca2007c52780e5149a5634525940b29b2229c5228f791491039651983af14ae295429c80e4875f007c5338a4e803f0ebcae8801e875f28cc52b83b314960ed45268a4714aa0ebc35d8a48876b29245198a570a5a29541d98a4b1126495445386d311a6294c1ab8a05078e05841a38a42876728cc52b8a550daa0ed41d98a56876b2934af08a48803f291c5198a4b14aa06244d4801f0d721a145918a4c8767291c5248a3314aa401c4568779114e1dcc454882f0a621aec6b5932d221e470c522862d08aa0e6c206920880d705c403543af9466295405f957714890396aed8a48810b02142d3803301ca56221a6ca3306990eb61d68e0f04ee380a1d6c27d04f63f4a1b5c4a914da288453c8a4506d629f2170ca3316262e9c5b88c78809f052c0e7402fa50254aa007c00f005e155c027415f82be0b8201ec03d16a9046607e89e502310d261bc94a486730d2419c43a3a67a2eda1d0ca9715162a8440c8aba87332a5c5458a7d15421164297922e872f13f40d7430f861e57ea1cad07d210a155c7d8439382a2168a0f9c4590c9e07ca06ec5970c9603721c7c35d06c60a7a1c6ce1920bd05360a6857d000d05360a6838183ca0dfe3b5827886d33e347748eaf06d23e220a6c579000d02ae36c80aa821f1acc159810f02990df628181d084af1b8c12b4377833e3e140d043678de2166a1a6c76707650d2618c838509e90ce627a837b1f2d0a06679813a80730a0401c402f805e3e4208ec11d0335082e156820a866b42542874149803e2e840a48b8b066a2e8c32b875b12550cd60a48b8b066a02dc5cc4335803e2e840a48b8b2b422e4c29687651062489c5cf8b6f1c122e0200fc335174605245c580b7003d0cd60a495d11715007e00f8b98829328cc5d08149066a007c5d14335970228cc5d086bb0292133c19a8b7922fa2dbca9a8b9313521a1219ac1490a5e2de20a4cb990292151c5d18b790a822f4c5c94149973205245c9833514ce2e8a19ac335162a2e8219ad163170105265cc85152a6651645bc8b6f0d3a1a9439a8be317422e8c19a957c803f2de400f8b931352464200fcb79068e2d8c19a8149003e2dba0a4c533233655f444b8b8b21d6228c1ab8148866b1aec5c04333869a02fa00fc171081a54cc28c957724be2e045bc8527171611cc35d864f0daa133c0df8489003e18fca6d432d8cb6199c214431f826e07a2131c06f04c625ecad9430b82de0cfa131c263063a0aac124936100de1cbc0b7833f263e1864310862904de0a5c17b853b01de4b2c16d87110d5209e418581a0863b1b8c144431585560614364872f06760cfc98f81730c52014c3a683f48617014c08942918556092495b4263855644c40b7843f0335096619c8f36844b0e1c7ee406f80de040e195811f19f102a6364928f0ce631f2037c22500de0ca42fe9335015249840378329044a1b242fe86910556092438d875f02b233e412f84a50e0e06540a140a980de08942fe8159010601ec238406f844a0aac364872f01521b8c03780910c6e0fd423e82090e5e05d408184150011040e37181030e2502a69a682630152517c086820914660894155822b04b225dc252852500e656cc67486190c421db43228233076a275212cc0a904c60824168829100a207041f8860f04b24a24ad9429181ea03c40b7819a84c702a4a2f810d041228cc112826301ea01cc115852484c70aac16d80a90412089402881c107e21c6c30782598e5e08ac1098031005207dc081c4150cf902a60868209055602a402883f10c1e097c051910d052e09b412c85e4815328cc11282ab0d921cbc03e80cf01ea03c407580f704be13ac05183f5096a096436886df0dc233e416d83cf029644b488681831fe209b419d821306ae168430785f5073637f40548d1d1bfa2f9c7f8826302060e0c1c38e5311163baa081c0351c8a040c3c79021207235648254263806a2f9c7f8827b0206460c7c94103a5820f9c1ed903281532f9c25481030c723474054835304f6)) (q (ReplayFast.packedGroup 6 0x4e61e882e1078d042e466810a824f1c5c119871280e7077c026c345083500fe1a383ca800301343968073024e13ec27b86230a32066c30d81270a9a01343968073024e13dc311870f0e061bdc000832302fa3a6428c84fb033612c431284d702721c3409d803f096505f6396854b0d6100fe39682cb055a135c1948323057a38cc1ba834b22b205f47db8f871eee00fc7bf417da9e6156c1c390248277198c33786ae824f00040b881730e061bdc191872d024e166c358804d1a06074a039c139009a000437b870f0ebe04ec23482dd00e504ee0d380010ebe0c8c1ba87030dee000402683230e5a152c0b8813b0d6237ca09cc04d00020ca419583230e1e046c2a080e10b1600a409c8843027705c40d040f18e5a05fc00540e18a8204a2069c43702762622026c0d3009a188430c800106521c340b8819501c2049c11e913103ee084c94193051c421f9a070c0d3009a1c340708e211f950386000854d0e5a1bdc27b82cb12ee135c0dc8527064605c412b83290352160402686210cf2334c25b40d3809a18a4000832906461cb437b87030e1e1c346b3944f28961ac406981710352142c2a681b71c4207ec1a58fcb08ca186c0d182d1075a3272026c399009a31a400086f707320134234872d025200a4005850506560ca4990840d0c3e0c8c070858901ea11c466980f105a208e40ff40f18856068a070ce210e1a4a9a026c0010dee0134052c501035d0136000854d036e06cc0dc854b035a0e64194872d0e1e1c34a27867d03520384359800d06460d2c0268ce921da019c6b68c551e2a41ec8398b9515dd0136191800d06960f4c24084831f360294019817d009a4ffc2df806703ea299470d8f152102076c814907b1ca204f4078439980020ca4191872d0dee16041cb84b50732149c2a6854b09ee06e426b8625059625dc156915900ce12de1a581d92552065c1d6836b0c8a18c41a684b30d7e0e845c6855f250e11ee23f841c8733000437b839708f61bdc00083970732525a25ac72d01c3198c070447b8e5a19f21ccc00108f61604387875f0a3208ac0ec832309660d341cc834708fe322c2494399869a0e64249841d08b6157a1ccc34d25ae0d4c684839889670acc531835307bd0ace1a382b2855f28cc15742079466081a113ca33044d0b3e51982ce895b28cc3fe44a3946647a2250ca3326ed0c065198300893f28cc90c449d9466182224dca330e79125e519911e822728cc089449394664802244ca332b7d121e5199596890b28ccaa7447f94664aca236ca331921119e5198c4a88c728cc4a9446194661c7222fca3319a111765198a0a88b728cc9074457946620da229ca33142d113e5198c76889b28cc509444b94662d9a224ca33172d111e5198b8e888b28cc582443f94662c42218ca33158510965198b00884728cc5e044219466307a20fca33166110765198bd4883728cc5ee44199466313220aca3318c9104e5198afa881728cc5cd4407946631b21feca3318e10fe65198ad087df28cc5bd43e394662e9a1efca3317c90f765198c0687b728cc58343d994662bd21ebca3316250f565198c5887a328cc62e43cd94662fca1e4ca3318f10f1e5198c32878728cc60643bf946623b21deca3318490eee5198c66877328cc58b43b594662d621d9ca3316850d9e5198b48864f28cc51f42fd94662d5a17cca330a490bd65198bf485c728cc575427f9466300a138ca3316e509165198b2a847f28cc5d842259466302a10fca3314f507e65198a2883bf28cc55441cf94662a7a0c1ca33151105a65198aae82cb28cc534416394662ae208cca33185d03fe5198c0881fb28cc5a940e99466315a059ca3317d5028e5198c72814328cc5c2409f9466310a04eca331889023e5198c36810f28cc59d405994662a52029ca331791011e5198c1680731b6c4fa8470802b036c615400d80be45b410f83410822104c001c2b90065000638180010006198c337800d090212d43968411085200c40158270801b1c3c381875f0ed600041928003002a1cb40b186252ade38848f18073001a03a427b8f9e802b55bc33786630e5a104c0508429013a38847cf807309ee0be417a81ce801b1cb4381870f0c4a0d9c27f8072800b126c006400394660004029870d1f96526c69a400180a61c3c386809b1246028c0bc92a71f960cbc4fa86db09d60bf40b9931f067a072c0dc80050caa52bc8d081cd079e06647198f05065e3a640008015000609fc73390c4802b3fd400a81650f761f0c01c8f932872410a01cc3871f0500567ac823f1ea5000e00a80030f06027a00ac03722763b1a001cf59070e3d12000ce991c663c147e5833f263e0cbc0008015000600e402c91b725821ecc2d08cc1010e011c08c40879e82485202cc0371d520e1c7524039849a090c7a6400381fe05943de87b11002000c0fc85a10bce09341218ff50f263fca00ac3e507ce3eea001c7bf0f7a1a2c00180150f0609347e64003806e3ab41c38ebe80033a647198f05263e0cbc043808f00021684660800302ca01643df40039c5e3b8476e8edf04ee00e2000c5e7258221c401b800100061ee40b48e96811f0f9c1f28f22810f09341218f0280b33a647de8977192602cc04780fd008f10d4a4140059f9613ac2ba87e7017a066425894831f7a021c74c8e330816011c02c818301fa) (ReplayFast.packedGroup 6 0x3df206ac379000e1c343878f9307ce0d22031c0db019202d401a833917fe0de40038ee91d5e00447c8870f0002012407d834901be12640fd876b23b237fc17c842f1aed003e06d80c917fe02d401a833905ca066c1bc80071dd23abc008870d0e1e000407d8f9306920f9c0a780d51f2212641b4812b107a37fc2a98063001d053e3868f93064644fc121937d1ef903565ff80d50223070c6f340d59dd20124008874b1d5d032619c803501b602d406a86e506460de40038d1b0e06032206ac15501aa00fc1bc81111bee3dd4a0a827d003e0d841ac808d2a5a059206ac25b01a904461bc8df71dd23dd47be827d05de007a084c03f003e0d1422540b58222042406d803506f237dc003803f0672053c37b8153064604d40dd80b51c9a05ec0df858706be0d6c22541bf84fa44420bdce4d06de0a7c1a2858682a7044409ec16f0135044606d803506f2346c6fb8007007e0ce479d83310dee1c0c2ce81111eea09f40b29273067a085c19d815305620c9c13281f902c6193400f41118336053c98c40db86f600d2031c42f05f100d619c8035013605bc0bd9523033500d603180db204a00d400383390e1e409c2ad811100c605348144111aa3e12ca06dc063000e0ce400082210ed60be47c04063870e00d619c8d2100c637ec7c3827b01b600fc7d886f70e1a1c3c3818faf1f5209341df8111047e0af4191813d1dda1ac4a8f8165037e381c01a8eb129263dda0dfc03f00b2134c05b82b2806b036c13d8035037d04f615e80db04f600d4031813d049600543c08f770f9e21ca125c063057a0b4418f8eb0847f3ec438186f704f6348401f809b064e4de47de8f77058e03247584217a3521ac208dc211023507b676982cc831b1dac834800707123f240f581ed038233520bfc7110075031e3918531018e271a006c179001905d62f494c8823b449c0bf4103a8461bc437f40e38ed61b9411940d38d8e17d40e940bf8186497a035c62b0135010617c80e2807f010405f803f047e01ac08e863f00de040c39786a306464a7467980d3263e051c073811323c210e2069c72f0d4605d40c7818d03fa034c8f59512823b00fc11f806b008202fc31f806f2b661884136826f0496547c19b811d04c61a047108216823b18fc03782ab023a1f9c33f870d108d047631f810305561cbc124829703c602ec08e825f026a0df2035c06b007e0d4c8d482d3003e0d7c1b08a2a85a700fc11f82ab00d6010405f83532b660994136826f003e57c4125806715320b4c59c88ab1152457c3f782e114e6288453c84a904460b74af642e1914e1dcc45487ef1156457c05f835322f22a9c512919b04460b76346805a85a706b45588abb14fa28ac1e08aa126a2238a11fc03f235201ac02080bf06a20d4c5208a3914762afc8788a3480d726e401f4041807e010403541bf8efe00543e4887280d701ac01f81e50ed6098a035c03f06a20d4c8d48a41003201aa0a1c5f7074e0e7a05fc143017e00fc1a8835310de29020a1c0bf007e069c0bc81730a4e03440928353062a55ac0a18ab1152e2a8435d84cf22fa2a2a05fc03f034e05e40b984f70a4e03440928353017e49cc26b956b06ae1b4494d87451066229c3b992590c8a06fc4858a7509521aec92491c2837f069c0bc81730a4e49cc1ab84f709ae1b443a288a70ee608fc455927b04ca48c451186510e4e29fa05fc03f02f203441a88353234a01ae5188a3514364234516403f868e0d4c1a681bf25ae00fc05b8a62807f0d34035834706a629ac01f8a590d7602fc52d403f868e0d4c1a681bf25ae0b4c5319577068e0d4c0358a6b007e14b41c790f085a70d1c1a681bf016e4b5a0dfc34706a601ac53581bf14c61aec00c8a592afa296a0dfc06b068e0d4c53586d50d7614c468481bf06f6470c943839b0c1e26a2035c06b06a60d1c16981db2a6a298c01f8a5b0ebe062414589a90c8a465c52f42d385c201ac1a382d316462f5a169c2e1068e0b9c16e809b0d921b7c3af8b230e260a2c1698bcc85cf2c8c5dc42e1aba20d1c04d82dd00d60a7c17092d7053e14a49a0915b10361ae41738bbd0dbe1d7c67e42e78a52100c22c8653194a0b9c22842e18d921d7c94788cb05162d845dd83c51b3a2f3a16ec34700d60b74170875f03120a2c5dd8be110422f3a170c4cd297a1d7ca2f81890516149c5de89b1176d0b7659184cd17ae517c0c4852717722e745ec406b868e01ac3b181da80d70d4c1a3806b05ba2982035c76100d50b761a383530a86297c16e853514b50b76932834c8597066c219819e855f17ac9209246847f1a2430042399b024afa119c6c700320a7430789770bea33f41f9871506ca494c16541fba9863aba0e3c69f049e1c4c36d89f50ba6071c0f5811b033d07d64bd91a305ed076e11f835314b1074e38c80010e2506b655583530775068e36385f518f9054e8b6833d0676188413782b905623c4a09dc13b03da449a09dc1e50275050ea8383c2827705fc65a8153032a23340c982e9027600740a181b303460fb421b92fb24d2281437a8c7b035a36441c1838c835b0dac1a982ae828704ec0a9801d196a0fec0ca82e9030e4a9c285814283471c3c0e4417fa5f60a5a09dd2fb027505f654c834f156904ee14b81b928be054c0ca813b0372050e25282e903921c3c0a1413ba896185c30f8e131969))) (q (q (ReplayFast.packedGroup 6 0x3e72011d45f038a072c0ea875f023a1b2415e81110a4e1b7c5338b230102232c389807d00f2033c04a8135082e11ac05d81fd18c2008c0778025022e569c3d387912836172a09ac1ff0dd247f40d0411d94ce517c591825f0135044e5b292fb224e0a5c34141119372299c25940db81fe07543af86570e56036c0cd819f059602ec0fa842c81b718fc36f875f0cae047c0888fa103fa036a088c11f0d921b7c3af8a6701de0204083c11d040a0722077c72b0dbe110431f875f14ce2c8c235912702260b5441d40db802219ea06ac08d051e0f5a04bc03f093e0d3c0e1406583c600540324045804e047402240278ed6009a022d1a91372129412f872f008a025c04185fb24d20fb41fb86f50e0228149538fcb072608dc18586b3119e000c383816f067a06d4286819710a9025e02284a504be32d4383406583820c0a022c70f02ba04d2013c15302de00640f2802706da45a48b586e5056245b430c9367062242740328211008a308c088406582b200ec9c192e6804f079406a815302de1cbc013853d08de1b6c07780db296a025c083806505ed03be0ce80ef2a91025e0f2858f0e5e036c886402781aa079400c815302de04840cf80bd004e025c19f86a7296a071a10fc5fb09ca056210cc1832a56077a10bc3430765085623b852d0541082e22b83c707a214d40d641db810e0d3c02c418982460e3a08dd2c71ed9029e36480a681ff046c01f83c301fe574425440ff807e046c1e180ff1372076a07fc03f02360f0c3af803f05ea046c1e18b2304fe11e4392820b2a7209c41ac86dd28be062407f82e30ef60894033821b062e0a1c122420b807e046c53383c2837f0a94153415380de054a091c36302a9046e01f821f0246046c1ee820b04e206fc42c85270a5a08ac13f41bf9156457c171820b04e21b5c93c8229043606fa105c20b048a0d3c10f420b843e1904091411b843e046c091c34503b5046e08d91a904e1046e17286d706c2048c254958d04fe082c0f282f50a72046cace420b8c9e0bd2091c02104fe14dc0f282e506c21b5c17a864f2b3a046c25488a7231a570417a411b91521fbc455881f04e20d8436b84dd02360914179812305ea10142a282732666130a08dc8a705ea4634202811b03b60d1410f41bf80ce08920a6c03f037e05320ffc23b05f107ee364820d288d07e638b832d0e3107a62fa821883ab195c3af86df0e9d05169658fca826b49a4274412d86960dd41ca410fa51a0c8c3648c7d034657ba07dd2f106190386af78fca80cb1a6c2218592804315040f28020805b503c1239334804356340108145005200b42d795a480430084016c5150ed6163a010c51501c20084014802d0b0605442d78135021e05c4a2c80fb0a16440418392d50c5207fc12e8064804303842c680290b5e03ec0de851101c200b48808761005207540968021213a082c08641d586ea052c0a280290a2a05e4aaa8020839f011c26784208387016426781ce837f0d3c0ef40b383b602cc1ce8052837717b403395430d0506e636485d6809720bc24540498096012478441ab811a05a402c81df11b6087a0bec423068a060a0bdc21b00cd05ae134863321e905861b3831b0891055601f814e822325ec13c9499068205440884153ab66098c0f181f4829f07e40a7951f06da0fe41b883d706ae053c1558153084a05bcad9931f2be2019c21f848900de1b5425388a9239e171c2ef82f70ed60f6c29891230825054e18e814e80070adc001414f869e10c20a6c2d706cd05060c1834f083d042e0c3810a81f7079407d409387ee024a054c3230151043e08781ee826f1044182405b86c6016a021c6ab008504ae378911282371b8c26b814708e6428a07dc54101f5037e06f8d8282230ae409a410185022d3a027c18f009d03ee0b881d481eb1b5422340ed8296066a06fd2fb046d01162b685af03a900f622f81ad040e011423b8101007a1af45d18b0f261a31d206dc69f0d4e167c12740d993521cca06ac1e502350326227808d07fa0ed41e183c7102e02b205ac42507a202d41d982ab088e1b5c32882cf1156457c0b7931f039e57c493c806707a902d61a781ce814f1b1c1034037a0d6096200ac1e5006e0ba400a870f006e0fdc07a806d042a1bf43848017053a0a14053847d294e0aea053c161013502261e483e307ae029c1e6405789460a7c1b183cc806f1c44387868301e64abc06c4035842a026a00ac70f002a00d401b832306e900de0dc945e806b56cc7108284802b1c3c00a815b006a48940034035a352026a00ac1e302b606e40d880150276026c1b6837104560504a0a817d1db63cdc80d8fed04ee05aa00ac1b90362056c37e870903561c4424a8077045e096c04d872f06e208ac04882c30d66005426585bb0069005603481b500ae001c76d90df1d2600540d8806d0282018a00ac24d006e03d407681b1219e389c79b83e5011209ec09b801480c73b6c79b8fed058e569a01ac485007e118c10340118d92020438a83f70429003e19c803501b602d406480d500c60de47748eaf0022066c088800f01be07a2007c0350672036c00740df806a0ce406d80b50192018c1bc80070e1e0d247748eaf01f6012400880d517fe0af40cd81a5022205344708485099e4762031c339006a036c06a8063001f003c1bc80070e1a3e4c89f824321da) (ReplayFast.packedGroup 6 0x6c29780848087036c002800f150e0484054809a803b007402140d5803a0352093c01d0415029e00e80a68243007409640b5803a02d2064c01d0191047600e8138822f00740d6410b803a042a089c01d0741044600e8206820f00745934101803a128207dc01d060103e600e8de881ef00741a540e7803a1292066c01d110902e600e8492815b007422f4093803a114a048c01d089d023600e844c811300742a84085803a2e4203bc01d015901b600e83e280d700741eb4069803a0f42032c01d0799018e00e83c880af00741e34041803a023201ec01d077500de00e83b4806b0074599400f803a00dc0078045094a00d4080400f803a001401e82630d9200dc00882f90c7e1b8c01a829d01b60dd41a5936700820fd415680572852003c257816d010a10bc927400f803a001401e8263006a0dd436484e309c21b8c20793b3001d015e26582ed03ad010625595512b0211ac911842719861a0a01ec03700220be431f86e3006a001404d816f263e4d9c073803d0d3a1acc048403d807a04c4a14909d033602e421a8308807b074417684ca806f05c401b825702e6026a01bd53302e20014893802516ca03ec0e0815102ae46ccad24035800a004437280352a6605c411e81ef007a28f401b802501f607040a895a5062603340149290806f45bc8b282b509c200da01ec07d224e45bc8b282b5006f03e4a398066806b00d40889126806b001401a84e109c608bc03681c1060647cc129914a806b001400880350322551c0a88106806b01143728011006a0fdcade806d085e0814307815102ae475404d4035808a004401a82f90dca0a74a638683084e10ec661806a806b070497882f909d218fc1f9843c800b00440ca81e103c6070401b801525d6062c002803505ee0cf404d4037803a001401a80db0aaa00440c581e103c6070417b833d007e015a01ac00503c2078c0e081130022062c01b80690e360cec01a847107d6448401e848f013500f60f081e30382044c008818b006e001438d8069067600d417c8335051a11c41f59121140a0c64080801d007e1174044403588ca00d201bc00503c2078c0e080110316065400a806525d60cec04d400583c2078c0e08011032a00149448037002a01949759607013500de008800503c2078c0e092890226062c19a868300d21c6cb0382f90442026a002c011031606540028173006e4a7404d4037803a0014008818b02e60dd2002c01d06ae07840f181c10022076406d8005006e05540a989511c42550c4bb830300ce581c0fa803d08aa194408e92ac806f00741ba8005836207840f181c100221b9417c800504120c9412983030625001600e801103c2078c0e082f90c7e1b940da81b10226065c97881bb087a402426584a51ffe3cdc86b90bf219e0014749401780ee1a5c465897080230074020953301ee00dc00881e102ba054427184a5008a314c00e83752b01004602080f7012607f413a80170d064a242358011013605bc1bb8065067d005e07b80db00c6005400b873880c7007402080f7012618fc9b38037225613a424a827503fa54cc38a83030d921b1c88e803d022e06a404d816f25fa0cec07381b10bf24fb40c98063023b036c296814c822f04f41bb4037808203dc04980db022e1ce4235806d023a19dc181803709d241248f94037803a1b9406d81170e72047433281dd008203dc049846b00da19dc18189e305ca54cc0a8815709c60c4c2529153006d047602080f70126036c08b873908d601b48a54117808203dc0498cb5022346a4067809a81ef010406d8bdb03c207f438d8e210082036c5ed81e103c601a40fe871b0d060a14110830b013501a634f86a70439010600e80db022201a408b91fd08e2078c07b8bdb16ca048402080cf06ea003a08bc01d0bf60fac1fb92a522420eba034c01d0222036c39c81e103c607240e08113022e436c38d84a500d21b8c095808113e9045e00e80db0e7207840f181c102260724088829d00ca005408b86e3045e23a41298729049247cc01e90db0a5a14cc23183531505045e00e83ae82274b5400a92a48223036c0b88167228a142c34e86a50c2e187c0888ed10e7248ec97882610351044606d8b65024e2f6a086c01d06e9040600e829481df11cc42092310bbe22745a0933481b700fc06d40df804a1c5206dc01d07fa0f6c1b182b307be037c203919d1156457c0b4927901b5037e00e83fd00ce086c0b482290dae036e20586410909016e11182a304d6467445588a922be1fbc02d40cf8266278c2fa9062812b17a44d1924128a100763af828b0039015631a86bd250d01261c48d90808705940d5835d0119009638780238e22008c34180250422449c8f140258e22008c34192f1004a07c407f92c30ea1008e012829d0e121bf40ae80150e220fdc102801709d2001c2a9810d064a0ca412a825b21ba42847e486b10b3e012476083e11d46547200ec0230039009637e815d07e613a400c82332951002e2a9802500161c3c04991e6804b069c022400b8aa6026c67992fb0016451c16c82ad00aa00940ad81a5017207a40804025a5f613a410483f303e1002e97d863f023e23340fe84e9041252ec8ca843925e20e9436780430c4e1bd4005402386e6517c08e81cb039a0714011875f28be299c5918287224e037c06d841703fe044c0e08711298e)) (q (ReplayFast.packedGroup 6 0x1204241925301861464058819c804f00144bb820f0bea07ec307863b00021cb437286a30346120424183f329a203c40618cb50a3202c401386ce806b18fc39680010a32103416f92ff004b49dc04c40178332451a00ac017112e43ac9ea811304ce18d439080f92af20d5401a4005807e0012003c011082a125c0124005802a0194003800501b60214371804100c201a400880db009e021c02380a1013e499c327831b0536355436088a925e61fa4164820300b101a60088367077a058422492670dae0a6c45487ef05e2086c033841513f21112027c011042a101420f921d07dd01068d48023009e01041a18086809f0d0c1b34041802201d4017c343083d008e0088423083600bc0294015800a12540424007800a001c00a82630022036c039834d0bfe01d4427803908450056003826306ae003c067848e800f001c364800503c6078404286e3043a005438a400783c607840e04005800a149c06d80110a9601040a7815306c64a5c454882f000e18ec30785f5009e0e6c01180b5055e4aa424d80ff001335ac8e186c3083d001e06d80110082053c1b180050a4e4a5c454882f1156218c0a9854b02e2002401192a901fe469402e8a0500ce0edc10d800680bb004405a849b23fe35ac08c4023a54a008c96a400982e21cb400885df0bf617b402b805d01fe18fc28c840d220e017c2148989001252ea02ec0110eba011c04786e701390106020809a809f1b9436385f501be21d2020c041009e4a3c086404f800a01040e5854b0046449c02786e513c617d40e0811f23a9013e0868041802200142a5828708ce05c406d84eb091e003c2568f5f115a1de402084cd004644bc82e83850a4e158c7d88455036e06cc06b8e71027e416c78c4041800a152c247800f02e23d7c15e84eb0082036c03e807b00f2078c7d8805d01d608248fe90832592013c8578ecc808300142a580db091e003c008907d039e0a1c36480810d4a4aa407f8459080241e4238888907e255d48388041016635ac23f40658312004201ec03d0021015e05180e921e6046201ec35d084500c60188037807e0042018c0370ed6036c38685fd0bea1c2c33a8673006200fc0ef8345083633e44fe949f031e061c11c40318bea00c4af7803d0bda1dac06d803f006e1c3416d82a900ae007c0b286450c0e016202bc345078a014c36983a9084500c601b870d055a0b6c01e803f006e17d4769803106ae16b4007403183ee00dc1568031007a1dac06d803f0e1a17ec2fe85f50ce6199c2ff884f00ae1a6c31383b100c6185421c8199169d018e06d852d01fe00741a2892f00a5015e3b580db007a17b42fa86ab065a0ffc10a804180a6027402c816b013d00f601b876b01b61bcc38685fd0bea0aac26b82db08e657bca4f815f26f100de3b580db0e1a17b42fa85df029a14b401f846d006e1b4c8de88ab238a172401e809b069e00fc10d849d05620db4973403d864e03f43198189086243dc202841e806f00fc17e803f069e058a012c215013900460128010804f0824217811f03390096013897700820094036816f00d60354876826700ce018c93c864d0fba00dc8b881470239009e0458041004e0c6401e806f13fa05bcad9931f2596038201ec34500c9009e0458091008218cc04a806900ee1afc1a280651a76009c09280d101b603fc5e38056804f009403282ab00d211d40368093011a02b401e804502de56cc013931f00d6040413780db2be200cc26780670716018c3ed8223203a10240df8f4e812b1b8c0458041068a0a24032408b806e0d3c020408581120012012c077010a009401080da804b022c0348057004a03fc042872d178e024431d881900c61bbc67185e90d3a555ca2894230b723fbc9be408b804a02141f4958d019218ec2a58133056a040c11685e902ea532a012c0850dca006406d9577255254cc034869d08e61acc02b8527099e022c5028063216a0c3c2ef821b03a600946c7408ba552103428c863f154502160458085068600da042c08500d2025407f805185520c8c8f98133016e418c060832119e6094430781a30756083442f8051030206a4502816d019603340e84095882e0cbc0428069016e01ac135801d010a01a420b803d016e036c31c80952846281403180dd00ad0256154832323e645d430781ec811746a40324085810a036c24a81270ed600f400c80e30dca029c07f85b30121021601e8085099e125435b86bf01221b9402b80950156018a042c03d0a52133c2a98495010a009489392fb0dca029c02b8405015612340318115140a025487f91d50221021601e8529099e021407f9229242649240484085807a14a42678553092a021404490d0810b00f48d481070a52133c191863f252a04540cc848d021e02a4a8981a307fe00c4ad440838dae03d2021c05b0eea05ec20a4039868a00fc10c834c802f1af406c4011807e02e2007c45b01f60192003c0ff01b6032400385330281001e32893d51156457c40f879726aa060a002c01101b600140078a870086005c099812f0106400c09886e302420cbc0b7815502a60214a0a80390ba64894a918067082e4a9426082351bce046c1c880070116506c8c38ec4810b1c6c11885fd0bda082444782f881071b8c03e808324660baa021c04302a6036c007808501ce025c86b40858456010a00dc35d06b2) (q (ReplayFast.packedGroup 6 0x21142ef8002801700040ac800b08de0702005c3810001001600084e7000207ac03f876b016e0dfc01d8159001a008433b823b000a002a006c00106fe00ec0ac86770319002e0938c5280130004237807b02fe1dac00c85f5000a063415f80fe800f006400040058002087c0f382408007023c0748ca90831000601f8001000a1b8c01b91a90512055400383b9064e1b5c0018228800f036c01b8001000a001c00486e3051246a41a781df003e182c0ed4007800200140bc854b02e5001601f809b00021b8c160809b006e036c003800d01fe007400283bd007a236c0234005800a00c404d9513099a036c005871f0099003602880008017000404d803701b6014c141835d0bfe213c0288062800f00dc23080db001e008c00580a10826016c3ba817b000d002e06d800f006e008c0059267114e4634230952b0892010c222400b806e036c1de80470bfe213c1a28218801300fc03240038436088c03382fc800300fc00180ff000200dc06d80090832023c0c488da8013000c07f8001006e036c00580090505002e01b800101b6000c07f8d6b077a00dc06d8009831246ea001c003006e0e3c01f80010006036c01180e7006e121c3a388a7231a00e2001c00101120014022803100060aaca89806f2b663f2c1488249052e03cc05d816f01da0742001c003007e00dc243800101ce011406d81890e8e229c8c6821900121114a9583d8801300040738037000a1d1c45491cf1156457c044803101b61e5c10d806708ce001c93c8009083253a42104009899e448c86a85a50025000e01f81da800300fc0018005000200dc004800b0c82547c4fe810500ce126a005c00300b20d14029400983b6000e0b88003002e469404d4003802e026c00186b302f252fc0bc8003001213dc06280030d6605e419f400982aa00140008003090200240198179001603fc00b80db0a16149c0168027140a0052005c1790e5a146420693ed03e2017c17f400980061a94002800101b600ac06985190015000e004800d000618ec00b803701b64aa415780ff00362ce44538773246200bc6b582170839002600680030c1e0e6c00b803701b6498407f9423140a2e340aa95591152229c41787732462002405a400d802e00dc091809a80071cb400280250bda17ec34d802901ee0d5c396817924c202bc006934309f20cb41378003079e04da014c0050e5a009434d8299006e17b45c685df002e036c014817924c202bc07f852700aa2ce445588630eba03f405180c701d100a601b80250bda2e3400b92a901fe00d400d8055005d009600b8037004a4aa407f8029006a00bc918889721d60a4c7d280da805f00bc211403581b635ac93388ab114e20543b98513246203a2014c03701b6003c35d92310c6a227c45088150ef212445f7945706662f42012c005000200dc06d817924c203fc01280af056e541429392fb02aa45643288067214a22a4453882f0ee648c402e4027806e036c05a8d6b0281009693080ff02f200dc06d81730676149c1ab8155252e22a4453882f239e1dcc918805d010602d48928a04802f0014000872d004e005c01282ab2b6627f434d806f0289009606d8037004a11741a3955a804b1cb400b86a30d920094370806707ea00d491b40258e5a005c3518027004a03fc36480370e462e3402486bf0c620e74014820100960fd414c804f03a61334020869508ea0e8a027c0db004e009407f839d0bbe32c49ad817c80970014000918a8053366c2d5800f10fa12b200bc017004e009407f80290a4e13dc0d3804b0093012406d404b805213dc0d38017004e00949ff80ff000a000435f839d01de003c086906c8053005c013802527fe03fc0028001045600a40278a050096006c35f839d01de003c837404f89020014000802c8097036c502801b0093012426780e9068e2f42024c03702921b5c020803f0231010616280da805308ac0868017800a1a9401a86b308e6036c013802501fe1b24000872d006e005c16d839704023b4c10981f700ce16b40fc8357099a01c401481f31ad603a2014c11900c230b200bc0050002036c0148017251a02a435286c90e5a3b4c0fb80e50b5a07e40d880a518bd005e0148017000a1a9400080411da603942d681b1037a0682020d127000a1c2c00b86a5006a00949ff86b301fe00043e887eb02760a5c274867107ee01241c64029800a0004014928c806b17f497d8e10805357bc10992fb2669005e00286a50d660094000872d0c36030400b8ed30b5a0c4c0d88029039604a2014c6a50d66036c01480bd224e363c62f4025800a0004396863f0a32103406880350d46120417d8033004a030201ad2a90a32034400280010d66120417d810d006600d40a58171032637ca019ccc329724cd2015c5f50c1e1204a689334804f009c002860f073617d40fd8001006e036c01586a70d4a01046799147006604540bb81850a4e00fc084804f10b2133c02588a8803700dc06d85330a6211745db8c1d0036018635d90e0808325dc107863b028606a406d802b0d4a001430786e108221bd4013839b000200dc02081150216143c293803f009e133c2458f47105a0d5c8758b38809f02d423d4041805600143538001228d00ae01385f503f6183c06981b9224e0fcc4668995196a01040d7804f005643bc05e8227292d013e05f94d08083) (ReplayFast.packedGroup 2 0x10042000405b800100060a0c08b80050ed6006414e800b01fe1334022821101360624841810d13c61a8c07185df038217b423984d50012015a001c001000a00fc008876b000e03fc00580450422026c0c49083021a049c24389e301c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32103 : (runProg 6 (evenMask 217) (s32103,get4 s32103 0) p32103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h86 h87 h96 h103 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7587 u64 64),(R u1 Z4 1)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨(R u53 Z1874 53),Z5678,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),(R Z6792 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3823,(R Z7792 u46 46),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z5139 u86 86) u103 103),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2909 120),(R Z7023 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4216 u87 87) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5283 u87 87),Z1375,Z1375⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨(R u124 Z3090 124),Z7212,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4473 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1614 32),(R Z5467 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2496,Z6498,Z2496,Z2496⟩,⟨Z3352,Z7418,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,Z7641,(R u65 Z25 65)⟩,⟨Z928,(R (R Z5061 u86 86) u87 87),Z928,Z928⟩,⟨Z1940,(R Z5724 u103 103),Z1940,Z1940⟩,⟨(R u117 Z2745 117),(R Z6873 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R (R Z7814 u46 46) u64 64),(R u65 Z218 65)⟩,⟨(R u57 Z1245 57),(R Z5164 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2208,(R Z6028 u64 64),Z2208,Z2208⟩,⟨(R u121 Z2935 121),Z7051,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4275 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,Z5334,Z1423,Z1423⟩,⟨(R u78 Z2390 78),Z6316,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7275,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4528 u103 103),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨Z2560,Z6606,Z2560,Z2560⟩,⟨Z3412,(R Z7443 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,Z7675,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5087 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R Z5773 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6915,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4133 u86 86),(R Z7833 u46 46),(R Z302 u15 15)⟩,⟨(R u30 Z1299 30),(R Z5194 u87 87),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2236,(R Z6100 u64 64),Z2236,Z2236⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z5383,Z1499,Z1499⟩,⟨(R u79 Z2431 79),Z6378,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3232 u64 64),Z7300,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4581 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R Z5540 u103 103),Z1789,Z1789⟩,⟨Z2623,Z6662,Z2623,Z2623⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,Z7715,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z5107 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u56 56),Z5822,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2893 120),Z6968,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4167 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),(R Z5229 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u124 Z2276 124),Z6174,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7176,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4376,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),Z5424,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6438,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u124 Z3296 124),Z7375,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4632,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u4 Z1834 4),Z5566,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,(R Z6710 u64 64),Z2669,Z2669⟩,⟨Z3543,(R Z7535 u46 46),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7611 u64 64),(R u1 Z12 1)⟩,⟨Z888,Z4701,Z888,Z888⟩,⟨(R u53 Z1891 53),Z5696,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),(R Z6805 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,Z7797,(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5146 u86 86) u103 103),Z1151,Z1151⟩,⟨(R Z2157 u46 46),Z5982,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),Z7029,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4236 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z5297 u87 87),Z1386,Z1386⟩,⟨Z2344,Z6266,Z2344,Z2344⟩,⟨(R u124 Z3094 124),(R Z7226 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4489,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),Z5473,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2500,Z6522,Z2500,Z2500⟩,⟨Z3359,Z7426,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7656 u46 46),(R u65 Z29 65)⟩,⟨Z941,(R (R Z5071 u86 86) u87 87),Z941,Z941⟩,⟨Z1952,(R Z5736 u103 103),Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z6884,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z238,Z3883,Z7820,Z238⟩,⟨(R u121 Z1265 121),(R Z5170 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6046,Z2217,Z2217⟩,⟨(R u121 Z2939 121),Z7056,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,Z4290,Z517,Z517⟩,⟨(R u124 Z1435 124),Z5356,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2402,Z6330,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4545 u103 103),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1744,(R Z5521 u103 103),Z1744,Z1744⟩,⟨Z2584,Z6622,Z2584,Z2584⟩,⟨Z3418,Z7456,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,Z7679,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5092 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1985,(R Z5788 u106 106),Z1985,Z1985⟩,⟨(R u53 Z2817 53),(R Z6931 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4142 u86 86),(R Z7837 u46 46),(R Z307 u15 15)⟩,⟨Z1312,(R (R Z5211 u87 87) u103 103),Z1312,Z1312⟩,⟨Z2240,Z6122,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7117 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4336,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1505 30),Z5395,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2439,Z6394,Z2439,Z2439⟩,⟨Z3237,Z7308,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z749 79),(R Z4588 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1813 u103 103),(R Z5549 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,(R Z6672 u64 64),Z2635,Z2635⟩,⟨Z3489,(R (R Z7485 u46 46) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R (R Z7729 u46 46) u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z5113 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2071,Z5841,Z2071,Z2071⟩,⟨(R u120 Z2897 120),(R Z6978 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4181 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5247 u87 87) u103 103),Z1346,Z1346⟩,⟨(R Z2290 u106 106),Z6186,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3037 121),Z7190,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4388,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1568,Z5430,Z1568,Z1568⟩,⟨Z2483,Z6450,Z2483,Z2483⟩,⟨(R u120 Z3304 120),(R Z7387 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1848 68),Z5572,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),Z6725,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3566,(R Z7561 u46 46),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,Z7620,(R u1 Z16 1)⟩,⟨(R Z911 u86 86),Z4708,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1914 117),(R (R Z5710 u103 103) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z6823,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3861,Z7803,(R u1 Z187 1)⟩,⟨(R u32 Z1187 32),(R (R Z5150 u86 86) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2161 u46 46),Z6000,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),Z7034,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4250 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z5305 u87 87),Z1390,Z1390⟩,⟨Z2376,Z6282,Z2376,Z2376⟩,⟨(R u124 Z3098 124),Z7243,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4496,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z5480,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2505,Z6570,Z2505,Z2505⟩,⟨Z3376,Z7431,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7666 u64 64),(R u65 Z33 65)⟩,⟨(R Z964 u87 87),(R Z5076 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1963,(R Z5745 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6902,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,(R Z3902 u86 86),Z7824,Z251⟩,⟨(R u121 Z1274 121),(R Z5177 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨(R u121 Z2943 121),Z7073,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4296,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u30 Z1450 30),(R Z5371 u103 103),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2407,(R Z6346 u64 64),Z2407,Z2407⟩,⟨Z3158,(R Z7288 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z737 79),(R Z4553 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1762 u106 106),Z5530,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6634,Z2602,Z2602⟩,⟨Z3425,(R Z7460 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R Z7683 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z5096 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,Z5800,Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4148 u86 86) u103 103),(R Z7843 u46 46),(R u4 Z335 4)⟩,⟨Z1328,(R Z5220 u87 87),Z1328,Z1328⟩,⟨Z2247,Z6140,Z2247,Z2247⟩,⟨Z2999,Z7155,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),Z4361,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5402,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2448 u103 103),Z6406,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3259,Z7329,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z753 79),Z4604,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u103 103),Z5553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2658,(R Z6686 u64 64),Z2658,Z2658⟩,⟨Z3498,(R Z7500 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3793,(R Z7775 u64 64),(R u68 Z164 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5129 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2078 u103 103),Z5852,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2901 120),(R Z7008 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4186 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R (R Z5260 u87 87) u103 103),Z1363,Z1363⟩,⟨(R Z2319 u46 46),Z6210,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3041 121),Z7197,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4402,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1595 79),Z5449,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2488,Z6474,Z2488,Z2488⟩,⟨Z3323,(R (R Z7394 u46 46) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2699 120),Z6761,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3577,Z7567,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7629 u46 46) u64 64),(R u65 Z21 65)⟩,⟨(R Z916 u86 86),Z4732,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1925,(R Z5717 u103 103),Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R Z6835 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R Z7808 u46 46),(R u65 Z208 65)⟩,⟨Z1235,(R Z5157 u86 86),Z1235,Z1235⟩,⟨Z2196,(R Z6014 u46 46),Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z7038,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4258,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z6302,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3102 124),(R Z7264 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4512,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7437,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,Z7671,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u87 87),(R Z5080 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1971,(R Z5761 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2763 53),Z6911,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3938,(R Z7828 u46 46),(R u78 Z263 78)⟩,⟨(R u121 Z1280 121),(R Z5185 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z6086 u46 46),Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7079,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4309,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),(R Z5376 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2415,Z6358,Z2415,Z2415⟩,⟨(R Z3207 u94 94),Z7293,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4565 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1770,(R Z5534 u103 103),Z1770,Z1770⟩,⟨Z2609,(R Z6650 u64 64),Z2609,Z2609⟩,⟨Z3441,(R Z7475 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3762,(R Z7687 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R Z5103 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R u117 Z2843 117),(R Z6945 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4156 u86 86),(R Z7849 u46 46),(R u4 Z345 4)⟩,⟨(R Z1335 u94 94),(R (R Z5225 u87 87) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2267 u60 60),Z6158,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3013 57),(R (R Z7169 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4368,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),Z5417,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2463,Z6422,Z2463,Z2463⟩,⟨(R u124 Z3291 124),Z7341,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R u4 Z1827 4),Z5560,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R (R Z6698 u46 46) u64 64),Z2662,Z2662⟩,⟨Z3505,(R Z7508 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7786 u64 64),(R u68 Z168 68)⟩,⟨Z1088,(R Z5133 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2905 120),(R Z7015 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z387,(R Z4196 u87 87),Z387,Z387⟩,⟨Z1370,(R (R Z5270 u87 87) u106 106),Z1370,Z1370⟩,⟨Z2323,Z6224,Z2323,Z2323⟩,⟨(R u124 Z3086 124),(R Z7201 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4416,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5458 u103 103),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2492,(R Z6489 u64 64),Z2492,Z2492⟩,⟨Z3337,(R Z7407 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z5665 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2707 124),Z6782,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3591,Z7575,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7601 u46 46),(R u1 Z5 1)⟩,⟨Z882,Z4689,Z882,Z882⟩,⟨(R u53 Z1879 53),Z5685,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6797,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R (R Z7793 u46 46) u64 64),(R u68 Z173 68)⟩,⟨Z1137,(R (R Z5140 u86 86) u103 103),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z5970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2910 120),Z7025,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4220 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R Z5284 u87 87),Z1377,Z1377⟩,⟨Z2334,Z6246,Z2334,Z2334⟩,⟨(R u124 Z3091 124),Z7215,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4476 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5468 u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2497,Z6502,Z2497,Z2497⟩,⟨Z3353,Z7421,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7642 u64 64),(R u65 Z26 65)⟩,⟨Z935,(R (R (R Z5063 u86 86) u87 87) u106 106),Z935,Z935⟩,⟨(R Z1945 u46 46),(R Z5725 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6877 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R Z7816 u64 64),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R Z5165 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z7052 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,Z4280,Z493,Z493⟩,⟨(R u124 Z1424 124),Z5335,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u78 Z2394 78),Z6318,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7278,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4529 u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨Z2576,Z6610,Z2576,Z2576⟩,⟨Z3413,Z7453,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,Z7676,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z5088 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R Z5777 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4134 u86 86),Z7834,(R Z303 u15 15)⟩,⟨(R u30 Z1300 30),(R Z5206 u87 87),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨(R u57 Z2956 57),Z7104,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4316,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5388,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,⟨(R Z3233 u64 64),Z7302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4582 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1790,(R Z5543 u106 106),Z1790,Z1790⟩,⟨Z2632,Z6666,Z2632,Z2632⟩,⟨Z3470,(R Z7482 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R Z7719 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z5108 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2067,Z5826,Z2067,Z2067⟩,⟨(R u120 Z2894 120),(R Z6970 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4168 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u94 94),(R Z5230 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u124 Z2278 124),Z6178,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7180,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4380 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1562 32),Z5425,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2479 u64 64),Z6442,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u120 Z3298 120),(R Z7379 u46 46),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4641,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u4 Z1836 4),Z5567,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u56 56),(R Z6712 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3547,(R Z7538 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7614 u46 46),(R u1 Z13 1)⟩,⟨Z892,Z4702,Z892,Z892⟩,⟨(R u117 Z1903 117),Z5700,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),Z6815,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R Z7799 u46 46),(R u1 Z180 1)⟩,⟨Z1155,(R (R Z5147 u86 86) u103 103),Z1155,Z1155⟩,⟨(R Z2158 u46 46),Z5986,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7030 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4245 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z5298 u87 87),Z1387,Z1387⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨(R u124 Z3095 124),(R Z7234 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4491,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨Z2502,Z6526,Z2502,Z2502⟩,⟨Z3372,Z7428,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7659 u64 64),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5072 u86 86) u87 87),Z942,Z942⟩,⟨Z1954,(R Z5737 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6898,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z244,Z3884,Z7821,Z244⟩,⟨(R u121 Z1268 121),(R Z5171 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z7066,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4291,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u124 Z1436 124),Z5361,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2403,(R Z6334 u46 46),Z2403,Z2403⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7285,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4546 u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1750,(R Z5522 u106 106),Z1750,Z1750⟩,⟨Z2585,(R Z6626 u64 64),Z2585,Z2585⟩,⟨Z3420,(R Z7457 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7680,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z5093 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1986,Z5789,Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6933,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4143 u86 86),(R (R Z7839 u46 46) u64 64),(R u79 Z309 79)⟩,⟨Z1316,(R (R Z5212 u87 87) u106 106),Z1316,Z1316⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨(R u121 Z2977 121),(R Z7141 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4340,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1507 30),Z5396,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u79 Z2440 79),(R Z6398 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3247,Z7315,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z750 79),Z4592,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1814 u103 103),(R Z5550 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,(R Z6674 u46 46),Z2639,Z2639⟩,⟨Z3491,(R Z7487 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R Z7731 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5114 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2072 120),Z5842,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2898 120),(R Z6981 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4182 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5256 u87 87),Z1347,Z1347⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z7191,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4392,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1571,Z5445,Z1571,Z1571⟩,⟨Z2484,Z6462,Z2484,Z2484⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7390,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4651,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1851 68),Z5575,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2694 124),(R Z6730 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3568,(R (R Z7563 u46 46) u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R Z7622 u64 64),(R u1 Z17 1)⟩,⟨(R Z913 u86 86),Z4729,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),(R (R Z5711 u103 103) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R Z6825 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,Z7805,(R u65 Z202 65)⟩,⟨(R u32 Z1190 32),(R (R Z5151 u86 86) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2162 u46 46),Z6002,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2926 57),(R Z7035 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,(R Z4252 u87 87),Z436,Z436⟩,⟨Z1391,(R Z5312 u87 87),Z1391,Z1391⟩,⟨Z2377,(R Z6290 u64 64),Z2377,Z2377⟩,⟨(R u124 Z3099 124),Z7245,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4505,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2506,Z6578,Z2506,Z2506⟩,⟨Z3378,Z7432,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7668,(R u65 Z34 65)⟩,⟨(R Z966 u87 87),(R (R Z5077 u86 86) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1965,(R Z5752 u103 103),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6903,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3910,Z7825,(R Z253 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5178 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7076,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4305,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u30 Z1453 30),(R Z5372 u103 103),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2409,(R Z6348 u64 64),Z2409,Z2409⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4556 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1763 u106 106),Z5531,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2606,(R Z6638 u46 46),Z2606,Z2606⟩,⟨Z3427,(R Z7464 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5097 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2001,Z5801,Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6941,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4149 u86 86) u106 106),(R (R Z7845 u46 46) u64 64),(R u4 Z339 4)⟩,⟨Z1329,(R Z5221 u87 87),Z1329,Z1329⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R u57 Z3010 57),Z7160,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4362,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5406,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3260,Z7330,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z754 79),Z4613,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨Z2659,(R Z6688 u64 64),Z2659,Z2659⟩,⟨Z3500,Z7503,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3795,(R Z7778 u46 46),(R u68 Z165 68)⟩,⟨Z1077,(R Z5130 u86 86),Z1077,Z1077⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u120 Z2902 120),Z7009,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4188 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1364,(R (R Z5263 u87 87) u103 103),Z1364,Z1364⟩,⟨(R Z2320 u46 46),Z6214,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3083 124),(R Z7198 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u79 Z1598 79),Z5452,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2489,(R Z6478 u46 46),Z2489,Z2489⟩,⟨Z3331,(R Z7396 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z817 1),Z4668,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),Z5586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2700 124),(R Z6763 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3579,Z7571,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7631 u64 64),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5057 u86 86) u87 87),Z917,Z917⟩,⟨Z1928,(R Z5718 u103 103),Z1928,Z1928⟩,⟨(R u117 Z2742 117),(R Z6852 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,Z7810,(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5158 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z7039,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,Z4260,Z464,Z464⟩,⟨(R u32 Z1395 32),(R Z5329 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2384 78),Z6304,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3103 124),Z7269,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4516 u103 103) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,Z7439,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R Z7672 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z5081 u86 86),Z970,Z970⟩,⟨Z1972,(R Z5766 u106 106),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6912,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3966,(R (R Z7829 u46 46) u64 64),(R u78 Z269 78)⟩,⟨Z1282,(R Z5186 u86 86),Z1282,Z1282⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨(R u57 Z2952 57),Z7080,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),(R Z5380 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,Z6370,Z2418,Z2418⟩,⟨(R Z3208 u94 94),Z7295,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4567 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R Z5535 u103 103),Z1782,Z1782⟩,⟨Z2610,(R Z6652 u64 64),Z2610,Z2610⟩,⟨Z3443,Z7477,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,Z7700,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z5104 u86 86) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,Z5810,Z2039,Z2039⟩,⟨(R u120 Z2890 120),Z6946,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4157 u86 86),(R (R Z7850 u46 46) u64 64),(R u4 Z346 4)⟩,⟨(R Z1336 u94 94),(R Z5226 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2268 u60 60),Z6162,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3014 57),(R Z7171 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4373,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1555 32),(R Z5420 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨(R u120 Z3292 120),(R Z7342 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u32 Z777 32),Z4624,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1828 4),Z5561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,(R (R Z6700 u46 46) u64 64),Z2663,Z2663⟩,⟨Z3538,Z7509,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7787 u46 46),(R u68 Z169 68)⟩,⟨(R u30 Z1090 30),(R Z5136 u86 86),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2121 121),Z5954,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2906 120),(R Z7018 u46 46),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4198 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5275 u87 87) u106 106),Z1372,Z1372⟩,⟨Z2325,Z6226,Z2325,Z2325⟩,⟨(R u124 Z3087 124),Z7207,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4418,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5462 u103 103),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2493,(R Z6490 u64 64),Z2493,Z2493⟩,⟨Z3339,Z7409,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R Z5670 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6784,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3595,Z7576,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7604 u64 64),(R u1 Z9 1)⟩,⟨Z885,Z4690,Z885,Z885⟩,⟨(R u53 Z1885 53),Z5687,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6798,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3833,(R Z7795 u64 64),(R u68 Z174 68)⟩,⟨Z1143,(R (R Z5141 u86 86) u103 103),Z1143,Z1143⟩,⟨(R Z2131 u106 106),Z5974,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u120 Z2911 120),(R Z7026 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4228 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5290 u87 87),Z1381,Z1381⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨(R u124 Z3092 124),Z7220,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z645,Z4480,Z645,Z645⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5471 u106 106),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2498,Z6510,Z2498,Z2498⟩,⟨Z3355,Z7423,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z7654,(R u65 Z27 65)⟩,⟨Z938,(R (R Z5065 u86 86) u87 87),Z938,Z938⟩,⟨(R Z1948 u46 46),(R Z5730 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z3881,Z7818,Z225⟩,⟨(R u57 Z1250 57),(R Z5166 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z7053,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4284,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u124 Z1429 124),Z5338,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2395 u106 106),Z6322,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7280,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4532 u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1739,Z5501,Z1739,Z1739⟩,⟨Z2581,(R Z6614 u46 46),Z2581,Z2581⟩,⟨Z3415,Z7454,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z7677 u64 64),Z88⟩,⟨(R u4 Z982 4),(R Z5090 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1982,(R Z5781 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z6920,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z304,(R Z4136 u86 86),Z7835,Z304⟩,⟨Z1302,(R Z5208 u87 87),Z1302,Z1302⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7106 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4328 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5389,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u79 Z2434 79),(R Z6386 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3234 u64 64),Z7305,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4584 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R Z5544 u106 106),Z1799,Z1799⟩,⟨Z2633,(R Z6669 u64 64),Z2633,Z2633⟩,⟨Z3471,(R Z7483 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R Z7723 u46 46),(R u4 Z158 4)⟩,⟨Z1023,(R Z5109 u86 86),Z1023,Z1023⟩,⟨(R u120 Z2068 120),Z5830,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2895 120),Z6976,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4169 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,(R Z5233 u87 87),Z1341,Z1341⟩,⟨(R u124 Z2285 124),Z6182,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7186,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4382 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1564,Z5426,Z1564,Z1564⟩,⟨Z2481,(R Z6446 u64 64),Z2481,Z2481⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7384 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4642,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u4 Z1837 4),Z5570,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6716,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3550,(R Z7551 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7615,(R u1 Z14 1)⟩,⟨Z899,Z4704,Z899,Z899⟩,⟨(R u117 Z1905 117),Z5707,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6818,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3840,Z7800,(R u1 Z181 1)⟩,⟨Z1182,(R (R Z5148 u86 86) u106 106),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z5994,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7031 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4246 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5301 u87 87),Z1388,Z1388⟩,⟨Z2346,Z6274,Z2346,Z2346⟩,⟨(R u124 Z3096 124),Z7235,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4492,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,(R Z6530 u64 64),Z2503,Z2503⟩,⟨Z3373,Z7429,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7662,(R u65 Z31 65)⟩,⟨Z952,(R Z5073 u86 86),Z952,Z952⟩,⟨Z1959,(R Z5738 u103 103),Z1959,Z1959⟩,⟨Z2753,(R Z6900 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z3885,(R Z7822 u64 64),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5172 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6054,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z7068,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4292,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1441 u96 96),Z5362,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2404,Z6338,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7286 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4548 u103 103),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1760 u106 106),Z5524,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,(R Z6628 u64 64),Z2600,Z2600⟩,⟨Z3422,Z7458,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z5094 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1990,Z5794,Z1990,Z1990⟩,⟨(R u53 Z2819 53),Z6934,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4145 u86 86) u103 103),Z7840,(R (R Z330 u87 87) u103 103)⟩,⟨Z1317,(R Z5214 u87 87),Z1317,Z1317⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R u121 Z2979 121),(R Z7144 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4344,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1509 30),Z5397,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u79 Z2443 79),(R Z6400 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3256,Z7320,Z3256,Z3256⟩⟩,⟨⟨(R u79 Z751 79),Z4596,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨Z2647,Z6678,Z2647,Z2647⟩,⟨Z3493,Z7489,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R Z7772 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z5127 u86 86) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2073 120),Z5845,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2899 120),(R Z6991 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4183 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1349,Z1349⟩,⟨(R Z2316 u46 46),Z6202,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),Z7193,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4396,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u79 Z1591 79),Z5446,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2485,Z6466,Z2485,Z2485⟩,⟨Z3318,(R Z7391 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6733,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3574,(R Z7565 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7625,(R u1 Z18 1)⟩,⟨Z914,Z4730,Z914,Z914⟩,⟨(R Z1919 u103 103),(R (R Z5712 u103 103) u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2739 117),Z6826,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,Z7806,(R u65 Z206 65)⟩,⟨(R Z1205 u56 56),(R (R Z5155 u86 86) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R Z7036 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,Z4254,Z440,Z440⟩,⟨Z1392,Z5322,Z1392,Z1392⟩,⟨(R u78 Z2378 78),Z6294,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3100 124),(R Z7261 u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4506,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6582,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7433 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7669 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R Z5078 u86 86) u106 106),Z967,Z967⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6909,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3914,(R Z7826 u64 64),(R Z254 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5181 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z7077,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z543,Z4306,Z543,Z543⟩,⟨Z1473,(R Z5374 u106 106),Z1473,Z1473⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3205,Z7290,Z3205,Z3205⟩⟩,⟨⟨(R u79 Z739 79),(R Z4560 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1764 u106 106),(R (R Z5532 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2607,Z6642,Z2607,Z2607⟩,⟨Z3428,(R Z7470 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,Z7685,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5100 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6942 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4150 u86 86) u106 106),Z7846,(R u4 Z340 4)⟩,⟨Z1330,(R Z5223 u87 87),Z1330,Z1330⟩,⟨Z2264,Z6150,Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z7162 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4364,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1518 30),Z5407,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2459,Z6416,Z2459,Z2459⟩,⟨Z3261,Z7335,Z3261,Z3261⟩⟩,⟨⟨(R u79 Z755 79),Z4614,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,(R Z6690 u46 46),Z2660,Z2660⟩,⟨Z3501,Z7504,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R Z7781 u64 64),(R u68 Z166 68)⟩,⟨Z1082,(R Z5131 u86 86),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z5856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2903 120),Z7010,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4190 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1368,(R (R Z5266 u87 87) u103 103),Z1368,Z1368⟩,⟨Z2321,(R Z6218 u46 46),Z2321,Z2321⟩,⟨(R u124 Z3084 124),Z7199,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4413,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5454 u103 103) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2490,Z6482,Z2490,Z2490⟩,⟨Z3333,Z7399,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),Z4669,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R Z5661 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6779,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3581,Z7573,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7634,(R u65 Z23 65)⟩,⟨Z922,(R (R Z5058 u86 86) u87 87),Z922,Z922⟩,⟨Z1936,(R Z5720 u103 103),Z1936,Z1936⟩,⟨(R u117 Z2743 117),(R Z6855 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R Z7812 u46 46),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5159 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6022,Z2202,Z2202⟩,⟨(R u121 Z2933 121),Z7045,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4268,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1396,Z5332,Z1396,Z1396⟩,⟨Z2388,Z6306,Z2388,Z2388⟩,⟨(R u124 Z3104 124),Z7270,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4520 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1729,Z5493,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7440 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,Z7673,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z5082 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R Z5769 u106 106),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6913 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4124 u86 86) u87 87),Z7830,(R Z277 u86 86)⟩,⟨Z1288,(R Z5192 u86 86),Z1288,Z1288⟩,⟨Z2234,Z6094,Z2234,Z2234⟩,⟨(R u57 Z2953 57),(R Z7081 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4311,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),(R Z5381 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2428,Z6372,Z2428,Z2428⟩,⟨(R Z3209 u94 94),Z7298,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4568 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R Z5536 u103 103),Z1787,Z1787⟩,⟨Z2611,Z6654,Z2611,Z2611⟩,⟨Z3445,(R Z7478 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R Z7704 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z5105 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u56 56),Z5816,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2891 120),(R Z6958 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4158 u86 86),(R (R Z7851 u46 46) u64 64),(R u4 Z347 4)⟩,⟨(R Z1337 u94 94),(R Z5227 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u124 Z2274 124),(R Z6166 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3015 57),Z7174,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4374,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1557 32),Z5422,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6430,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3293,(R Z7366 u46 46),Z3293,Z3293⟩⟩,⟨⟨(R u32 Z778 32),Z4626,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6702,Z2665,Z2665⟩,⟨Z3539,Z7510,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R Z7790 u64 64),(R u68 Z170 68)⟩,⟨(R u30 Z1093 30),(R Z5137 u86 86),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2907 120),Z7019,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4200 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5276 u87 87) u106 106),Z1373,Z1373⟩,⟨Z2326,(R Z6232 u64 64),Z2326,Z2326⟩,⟨(R u124 Z3088 124),Z7209,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4420,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1611 32),(R Z5465 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2494,(R Z6491 u64 64),Z2494,Z2494⟩,⟨Z3341,Z7411,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4685,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1865,(R Z5671 u106 106),Z1865,Z1865⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6787,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3596,(R Z7577 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7605,(R u1 Z11 1)⟩,⟨Z887,Z4692,Z887,Z887⟩,⟨(R u53 Z1888 53),Z5691,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z6803,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3835,(R Z7796 u64 64),Z175⟩,⟨Z1146,(R (R Z5142 u86 86) u103 103),Z1146,Z1146⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z7028,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4232 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5296 u87 87),Z1384,Z1384⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨(R u124 Z3093 124),Z7224,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4488,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5472 u106 106),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2499,(R Z6518 u46 46),Z2499,Z2499⟩,⟨Z3357,Z7425,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7655,(R u65 Z28 65)⟩,⟨Z940,(R (R Z5067 u86 86) u87 87),Z940,Z940⟩,⟨(R Z1949 u46 46),(R Z5731 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R Z6882 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z3882,(R Z7819 u46 46),Z228⟩,⟨(R u57 Z1251 57),(R Z5167 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2215,Z6042,Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z7054,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4288,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u124 Z1430 124),Z5339,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7281,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4536 u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1741,Z5508,Z1741,Z1741⟩,⟨Z2582,Z6618,Z2582,Z2582⟩,⟨Z3417,Z7455,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R Z7678 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5091 u86 86) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z5782 u106 106),Z1984,Z1984⟩,⟨Z2806,Z6930,Z2806,Z2806⟩⟩,⟨⟨(R Z306 u15 15),(R Z4141 u86 86),(R Z7836 u64 64),(R Z306 u15 15)⟩,⟨(R u30 Z1305 30),(R Z5210 u87 87),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7116,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4332 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5390,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u79 Z2437 79),Z6390,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3235 u64 64),(R Z7306 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4585 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1805,(R Z5546 u106 106),Z1805,Z1805⟩,⟨Z2634,(R Z6670 u64 64),Z2634,Z2634⟩,⟨Z3472,(R Z7484 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3784,(R Z7727 u46 46),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R Z5110 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2070 120),Z5837,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2896 120),Z6977,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4172 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1343,(R Z5234 u87 87),Z1343,Z1343⟩,⟨(R u124 Z2287 124),Z6185,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3036 121),Z7188,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4384 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1566,Z5429,Z1566,Z1566⟩,⟨Z2482,(R Z6448 u64 64),Z2482,Z2482⟩,⟨(R u124 Z3302 124),Z7386,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z791 79),Z4644,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1838 4),Z5571,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6719,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3563,(R Z7556 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7617 u64 64),(R u1 Z15 1)⟩,⟨Z905,Z4706,Z905,Z905⟩,⟨(R u117 Z1907 117),(R (R Z5709 u103 103) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6820,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R Z7802 u64 64),(R u1 Z186 1)⟩,⟨(R u32 Z1184 32),(R (R Z5149 u86 86) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2160,Z5998,Z2160,Z2160⟩,⟨(R u57 Z2920 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4248 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5302 u87 87),Z1389,Z1389⟩,⟨Z2347,(R Z6278 u46 46),Z2347,Z2347⟩,⟨(R u124 Z3097 124),(R Z7237 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4494,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z5479,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2504,(R Z6532 u64 64),Z2504,Z2504⟩,⟨Z3375,(R Z7430 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7663 u46 46),(R u65 Z32 65)⟩,⟨Z958,(R Z5074 u86 86),Z958,Z958⟩,⟨Z1961,(R Z5741 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,(R Z7823 u46 46),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5176 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6066,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7070,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4294,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1447,(R Z5368 u103 103),Z1447,Z1447⟩,⟨Z2406,Z6342,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7287 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4552 u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨Z2601,Z6630,Z2601,Z2601⟩,⟨Z3424,Z7459,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R Z7682 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z5095 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,Z5795,Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6937,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R (R Z4146 u86 86) u103 103),(R Z7841 u64 64),Z334⟩,⟨Z1322,(R Z5215 u87 87),Z1322,Z1322⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R u121 Z2981 121),(R Z7148 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4352,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5401,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u79 Z2446 79),Z6402,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3258,Z7327,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z752 79),Z4600,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1816 u103 103),Z5552,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3792,Z7773,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z5128 u86 86) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2076 120),Z5846,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2900 120),(R Z7005 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4184 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R (R Z5259 u87 87) u103 103),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6206,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3040 121),Z7194,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4400,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1592,Z5448,Z1592,Z1592⟩,⟨Z2487,Z6470,Z2487,Z2487⟩,⟨Z3319,(R Z7392 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z811,Z4656,Z811,Z811⟩,⟨(R u68 Z1854 68),Z5579,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2698 120),Z6742,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3575,(R Z7566 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7627 u46 46),(R u65 Z20 65)⟩,⟨(R Z915 u86 86),Z4731,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R (R Z5715 u103 103) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R Z7807 u64 64),(R u65 Z207 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5156 u86 86) u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R u121 Z2930 121),Z7037,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4256,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1393,Z5325,Z1393,Z1393⟩,⟨Z2382,Z6298,Z2382,Z2382⟩,⟨(R u124 Z3101 124),Z7262,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4508,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6590,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,Z7435,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,Z7670,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u87 87),(R Z5079 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1970,(R Z5759 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2762 53),Z6910,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z3935 u106 106),(R Z7827 u46 46),(R u78 Z256 78)⟩,⟨(R u121 Z1279 121),(R Z5182 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6082,Z2228,Z2228⟩,⟨Z2946,(R Z7078 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4308,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,(R Z5375 u106 106),Z1487,Z1487⟩,⟨Z2413,Z6354,Z2413,Z2413⟩,⟨(R Z3206 u94 94),(R Z7291 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4564 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1765,(R Z5533 u103 103),Z1765,Z1765⟩,⟨Z2608,Z6646,Z2608,Z2608⟩,⟨Z3430,Z7474,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3761,(R Z7686 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R Z5101 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2031,Z5805,Z2031,Z2031⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6944,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4152 u86 86) u106 106),(R Z7847 u64 64),(R u4 Z341 4)⟩,⟨Z1334,(R (R Z5224 u87 87) u103 103),Z1334,Z1334⟩,⟨(R Z2266 u60 60),(R Z6154 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3012 57),(R Z7166 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4366,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨Z3263,Z7338,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z756 79),Z4616,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1825 4),Z5559,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R Z6694 u46 46),Z2661,Z2661⟩,⟨Z3503,Z7507,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R Z7783 u46 46),(R u68 Z167 68)⟩,⟨(R u30 Z1087 30),(R Z5132 u86 86),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2904 120),Z7013,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4194 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1369,(R (R Z5269 u87 87) u106 106),Z1369,Z1369⟩,⟨Z2322,Z6222,Z2322,Z2322⟩,⟨(R u124 Z3085 124),Z7200,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4414,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5456 u103 103),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2491,Z6486,Z2491,Z2491⟩,⟨Z3335,Z7402,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),Z4672,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),(R Z5664 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2706 124),Z6781,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3585,(R Z7574 u46 46),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7640,(R u65 Z24 65)⟩,⟨Z926,(R (R Z5059 u86 86) u87 87),Z926,Z926⟩,⟨Z1937,(R Z5723 u103 103),Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6868 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R Z7813 u46 46),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),(R Z5163 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z6026 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7048,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4272 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1418 u60 60),Z5333,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2389 78),Z6314,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3105,(R Z7274 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4524 u103 103),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6602,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,Z7441,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R Z7674 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z5086 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R Z5772 u106 106),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6914,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z281,(R Z4126 u86 86),(R Z7831 u64 64),Z281⟩,⟨Z1296,(R Z5193 u87 87),Z1296,Z1296⟩,⟨Z2235,(R Z6098 u64 64),Z2235,Z2235⟩,⟨(R u57 Z2954 57),Z7083,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),Z5382,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,⟨Z3211,Z7299,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),(R Z4572 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R Z5537 u103 103),Z1788,Z1788⟩,⟨Z2613,(R Z6658 u46 46),Z2613,Z2613⟩,⟨Z3446,(R Z7479 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R Z7708 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z5106 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u56 56),Z5821,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2892 120),(R Z6967 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4160 u86 86),(R Z7852 u64 64),(R u4 Z351 4)⟩,⟨Z1338,(R Z5228 u87 87),Z1338,Z1338⟩,⟨Z2275,(R Z6168 u64 64),Z2275,Z2275⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7175,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z599,Z4375,Z599,Z599⟩,⟨(R u32 Z1558 32),Z5423,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6434 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7369 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4628,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R Z6708 u64 64),Z2666,Z2666⟩,⟨Z3540,(R Z7511 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3808,(R Z7791 u46 46),(R u68 Z171 68)⟩,⟨Z1134,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2908 120),(R Z7021 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4212 u87 87) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R Z5277 u87 87),Z1374,Z1374⟩,⟨Z2328,Z6234,Z2328,Z2328⟩,⟨(R u124 Z3089 124),Z7210,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4472 u103 103),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1612 32),(R Z5466 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2495,(R Z6492 u64 64),Z2495,Z2495⟩,⟨Z3351,Z7414,Z3351,Z3351⟩⟩,⟨⟨Z859,Z4686,Z859,Z859⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R Z6789 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,Z7586,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32103 ok32103)
