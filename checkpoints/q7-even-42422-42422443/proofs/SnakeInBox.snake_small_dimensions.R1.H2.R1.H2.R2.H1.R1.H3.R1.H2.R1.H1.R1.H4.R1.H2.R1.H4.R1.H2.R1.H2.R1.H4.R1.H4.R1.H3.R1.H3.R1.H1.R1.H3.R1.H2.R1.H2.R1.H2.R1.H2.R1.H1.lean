import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s33811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 113261241024556) (lf 7046766631) (lf 7046766631)) (node (lf 14161584323) (lf 1022420478901846028) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 127553281785876) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 16912449620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663171) (lf 15235022880) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 8191201130125690634266) (lf 1859755) (lf 1859755))) (node (node (lf 3422740499) (lf 15301927012) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 8412643134799017001006) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206733) (lf 15235514460) (lf 15101206733) (lf 15101206733)) (node (lf 7852564533) (lf 96768163708966) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079639) (lf 1008918475777507404) (lf 4228079639) (lf 4228079639)) (node (lf 102816351084699) (lf 1035940071327039564) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 6936714440123032567822) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544365527102) (lf 118760007204926) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 125356003328046) (lf 15637881001) (lf 15637881001)) (node (lf 1026930679425286276) (lf 1022439170734014478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 7969714098252183502870) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458746023) (lf 139653278580836) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 1044959919260631078) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 91270202834976) (lf 1958119) (lf 1958119))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308723) (lf 9298276001523035996206) (lf 12819308723) (lf 12819308723)) (node (lf 102762974726248130400632900) (lf 7010609501709550452748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 108863462883376) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805772432) (lf 123154228576340) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 113255469711438) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376054863) (lf 104463134605326) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 8191291226307494019142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1022420479572934678) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 103364159832086) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 11543814188) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702701) (lf 8265060173910305767468) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 15235219512) (lf 114912858300615) (lf 114912858300615)) (node (lf 130857454665904) (lf 8191210140623480274976) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 3825410069) (lf 1008901982968873006) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270038) (lf 9371981916323250487348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106603545) (lf 8117234003248553295886) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238745) (lf 108863999754296) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528357404707) (lf 126452763508822) (lf 55528357404707) (lf 55528357404707)) (node (lf 1040447) (lf 126450683002964) (lf 1040447) (lf 1040447)) (node (lf 53332555735073) (lf 127552879132686) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277077) (lf 127558247841886) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1022439171539320858) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 6493974574551758274586) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219409) (lf 13691314252) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 9371972904725949218860) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297806) (lf 1022431477910601798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 6789194542823244169252) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1135009369000951866) (lf 16711622809) (lf 16711622809)) (node (lf 14967087315) (lf 6789095451536813932558) (lf 14967087315) (lf 14967087315)) (node (lf 14020088513050675347516) (lf 7969885255928744820796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113757855876) (lf 1117018059967332359) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094107697) (lf 1144050653250650198) (lf 4094107697) (lf 4094107697)) (node (lf 1013431976714764496) (lf 7969822183543728963604) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3473723) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 125355869110316) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 1022439170599796748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 6936669408524805292054) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 97318524510375) (lf 15435874390) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458688581) (lf 1022421580024102948) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 104463939911706) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 1008901980485763118) (lf 134702859493557) (lf 134702859493557)) (node (lf 8265082710607389065360) (lf 7674485122781442850828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712114357) (lf 104464745218086) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375858203) (lf 1117004866700378188) (lf 6375858203) (lf 6375858203)) (node (lf 846779546229620890) (lf 1008918473160179788) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980386013) (lf 91268994875406) (lf 16980386013) (lf 16980386013)) (node (lf 140204243271870) (lf 127556100358206) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 56630151012419) (lf 1022407285298987028) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 8117315072439892623382) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 1022424879364341808) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 8191147090228696973344) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 1026915281966759980) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819308695) (lf 8412553066105004310580) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400518164) (lf 7305793435686459179020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089207) (lf 114361021104176) (lf 2089207) (lf 2089207))) (node (node (lf 123156108083344) (lf 126452763508820) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 1008919572671807566) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114603743) (lf 107761669537806) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 8191345269503022563398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 123157785346106) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 1022438071759241238) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757233557544) (lf 104463671476246) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 927837190414786694) (lf 11677319175) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686289) (lf 927836087010312236) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 1022435875286089788) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 8191246169420499304480) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 1135002772535476270) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 5903633721598635327502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 120958627840056) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 138547391594582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 1035951066443415636) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517664) (lf 82473304375316) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211543))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 846773498580123812) (lf 13825130574) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15638143177) (lf 1022408385615937568) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 7969714100451206758426) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 688133) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 1044959921408114758) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 96768029491236) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 1144013270459334708) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 14832787611) (lf 8191048001141289992206) (lf 14832787611) (lf 14832787611)) (node (lf 14020088509751603462204) (lf 114361826410556) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10846892702916925472774) (lf 1144039658738401380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11806195463340117327904) (lf 9372063005305799114848) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1013431976446263456) (lf 7969840197942238478356) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 1022401787338113038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004452) (lf 8117261029244364079126) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 125359358771296) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 1022438072698765348) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 8191345245313766752282) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 16912449541) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 8412724199592309817390) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (node (lf 1135043461982748852) (lf 118758396592166) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6375858191) (lf 113258758062158) (lf 6375858191) (lf 6375858191)) (node (lf 4094124077) (lf 1144026463994560588) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 6936804512115580141582) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8191291225207982391364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 12080283700) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1022431474555158548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 96767089967126) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 9297942734051098345516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1022439173015715888) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 101165807632416) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 1144008872278605868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405079) (lf 9371873829932193398836) (lf 16577405079) (lf 16577405079)) (node (lf 48934106488855) (lf 108861046964236) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 122057602613296) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422871587) (lf 136348502523988) (lf 3422871587) (lf 3422871587)) (node (lf 138551150198956) (lf 8412724217184495861838) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 7969930266636251168782) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 118761215164496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3227993) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 138550948364346) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 1022405086678351898) (lf 5973352521) (lf 5973352521)) (node (lf 15638257865) (lf 8191291199919214952470) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731791) (lf 12080021511) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 1144008871808499756) (lf 3959840803) (lf 3959840803)) (node (lf 113813078204559) (lf 1022424880303865918) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 114359947362336) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 918833288956182580) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119897) (lf 8412643141396086767674) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930377) (lf 7010438366023221690382) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121530463204868280) (lf 7674701321951836094524) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325167) (lf 1144052852273938516) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 6936696429023057936404) (lf 123710025212065) (lf 123710025212065)) (lf 3162395))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 846773498580074636) (lf 136353267253326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5167996939) (lf 1022421579755667488) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 6936714446720102334490) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 704517) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 8264979110216524578862) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396644407632368042000) (lf 1022439175163199568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389599349) (lf 104464611000356) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375612443) (lf 1026922978548154426) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124558541550600218) (lf 9372080998813587701818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122060556353738) (lf 6936696425724523053070) (lf 122060556353738) (lf 122060556353738)) (node (lf 139104597278908) (lf 120958896275516) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15503532199) (lf 1144040758250029158) (lf 15503532199) (lf 15503532199)) (node (lf 1441185969377509408) (lf 9372081032898448162936) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 843875) (lf 104463537258516) (lf 843875) (lf 843875)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 113261375242286) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 1022421578547707918) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127207) (lf 6789122477532624715798) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 139653010145376) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301387) (lf 1022418281623388198) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 6936714450018637217824) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 17046683653) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 8486529190285791756334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076869) (lf 90169349013516) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 8117423173124600873008) (lf 8121147479) (lf 8121147479))) (node (node (lf 270361) (lf 1117005966212005966) (lf 270361) (lf 270361)) (node (lf 68723570860077) (lf 9298194953222417596492) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701903) (lf 103363622961166) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 8191345268403510935620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3260753) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 126455917625396) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 15234924564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 7305757412386998288406) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301723147) (lf 98965106622469) (lf 5301723147) (lf 5301723147)) (node (lf 3288702993) (lf 9371756731943835041836) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 1022420481854636088) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040730801) (lf 8191201133424225517600) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214797335) (lf 918829990421299246) (lf 2214797335) (lf 2214797335)) (node (lf 16577454231) (lf 8412724202890844700724) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038389123694614) (lf 8191345237617185357836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496542763149099064) (lf 104465953177656) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013838499) (lf 139647037456468) (lf 12013838499) (lf 12013838499)) (node (lf 516155) (lf 9371981930616901648462) (lf 516155) (lf 516155)) (node (lf 53332690018337) (lf 118756785979406) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 8191345279398627213400) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3318163) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 13690912844) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 1022420479841370138) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 118757322850326) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473613) (lf 12482723847) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1144008871808516140) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491791) (lf 15235268670) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023669) (lf 8191345248612301635616) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1008905281503756340) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 1144016568389894202) (lf 12416622761) (lf 12416622761)) (node (lf 136354476007576) (lf 8191029986742780477454) (lf 136354476007576) (lf 136354476007576)) (node (lf 2072701) (lf 104466221613116) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 1144037459715145824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228358177) (lf 1144037459110920278) (lf 4228358177) (lf 4228358177)) (node (lf 123709890961617) (lf 7969732111551181389844) (lf 123709890961617) (lf 123709890961617)) (lf 3195173))) (node (node (node (lf 1384601) (lf 3391851) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 15033172052) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 1022435873407041568) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 8117360110635189665818) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 15033475168) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 8265060175009817395246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206735) (lf 1022439175700070488) (lf 15101206735) (lf 15101206735)) (node (lf 8389566565) (lf 120957285662756) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228128783) (lf 1144016568994218042) (lf 4228128783) (lf 4228128783)) (node (lf 103916399583387) (lf 9371873843126332932172) (lf 103916399583387) (lf 103916399583387)) (node (lf 122059885199514) (lf 7969714093854136991758) (lf 122059885199514) (lf 122059885199514)) (node (lf 69826975227999) (lf 8191246185913173721150) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 5570650179) (lf 1022405085738827788) (lf 5570650179) (lf 5570650179)) (node (lf 1859747) (lf 8191291198819703324692) (lf 1859747) (lf 1859747)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 11543412780) (lf 3288670245) (lf 3288670245)) (node (lf 13624729795) (lf 1022421578413490188) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 5903651740395191353366) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 17046683732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 1022408385884373028) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 103364428267546) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 9298086850338686091310) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 15235530846) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 101166210285606) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375563287) (lf 1026932874152804428) (lf 6375563287) (lf 6375563287)) (node (lf 855787295844221098) (lf 1117004865827668044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725718556749) (lf 90169483231246) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457101795695841518534718) (lf 8191345265104976052286) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 126455514972206) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 1044959917650018318) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 8117288050842128351254) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 136354877866086) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 15235072038) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 7674638256163890004000) (lf 2089199) (lf 2089199))) (node (node (lf 83572884127876) (lf 837764097616855084) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416606375) (lf 9372062977818008420398) (lf 12416606375) (lf 12416606375)) (node (lf 102762974726248130400632852) (lf 8191201122429109239820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 7969930285327948841008) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108083344) (lf 123154362794068) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 1008919572671791182) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604055) (lf 7305793436785970806798) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 8117540278809540624454) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3473749) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 113262180548666) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 1022425977131155478) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 7969849206241004863510) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 783705509597364358) (lf 11543830572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702697) (lf 8486421102795223040044) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1022424880169648188) (lf 114912858300559) (lf 114912858300559)) (node (lf 15973613744) (lf 104464342564896) (lf 15973613744) (lf 15973613744))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 5972893717) (lf 5972893717)) (node (lf 1107986675349635222) (lf 9372080995515052818484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 8191020979543525720078) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 114361557975096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894308389) (lf 126452897726550) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 136347495612500) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 5903633724897170210836) (lf 53332287299617) (lf 53332287299617)) (lf 3293461))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 1044959918455324698) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 6789122479731647971354) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 13825064965) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 9298194935630231552044) (lf 1466515) (lf 1466515)) (node (lf 8781650092566125265038) (lf 1022435875957178438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023635) (lf 6936768495413189017636) (lf 2023635) (lf 2023635))) (node (node (lf 1270046982567772170) (lf 1116991671687872519) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614280873) (lf 1144016568389910586) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967087307) (lf 7010456380421731205134) (lf 14967087307) (lf 14967087307)) (node (lf 14020088513050675216444) (lf 8117459208518689669180) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 1135032459349426276) (lf 1368103) (lf 1368103)) (node (lf 4094107681) (lf 1144052852273938518) (lf 4094107681) (lf 4094107681)) (node (lf 8302034753247350751392) (lf 8117396136133673811988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3506491) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 126455380754476) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 7010456384819777716246) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 16643981398) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 1022424878559035428) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 107762474844186) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1026916379263680558) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 8191246172719034187814) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228046863) (lf 1117004866834595916) (lf 4228046863) (lf 4228046863)) (node (lf 855786745484361882) (lf 1035940071327055948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980353229) (lf 8117360104038119899150) (lf 16980353229) (lf 16980353229)) (node (lf 140204243140798) (lf 7674737355146901635140) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 102266661453876) (lf 3959775243) (lf 3959775243)) (node (lf 56630687948871) (lf 1022413882368851988) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 139654620758136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990906280989769868) (lf 1022425978875985968) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911055) (lf 96767761055776) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1035922481221517356) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 9371783757939645825076) (lf 16577454265) (lf 16577454265)) (node (lf 52232775721043) (lf 8191237151226128269324) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023655) (lf 8117540266714912718896) (lf 2023655) (lf 2023655))) (node (node (lf 123156108083344) (lf 126452897726548) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 1035941170838683726) (lf 103916332548268) (lf 103916332548268)) (node (lf 140202833862863) (lf 8117459183229922230286) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 120959567364166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3473751) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 125356808634426) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1022439171270885398) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 107762206408726) (lf 15638257893) (lf 15638257893))) (node (node (lf 927837190347636870) (lf 11678048302) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 8265069181109560524844) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945487) (lf 1022439173821022268) (lf 122609573945487) (lf 122609573945487)) (node (lf 958515) (lf 108862389141536) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 9298077849736501100602) (lf 3825639465) (lf 3825639465)) (node (lf 103972048106303450790821912) (lf 6493929531958414721038) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521933496) (lf 122058139484216) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044026257412) (lf 139647037456470) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1117015860944044116) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738332016672) (lf 84672327663636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227927))) (node (node (node (lf 1187973) (lf 3506533) (lf 1187973) (lf 1187973)) (node (lf 792728653582860428) (lf 123159127523406) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 1022413883174158368) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 8117288053041151606810) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 8264952088618760306734) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 15235334214) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 101166076067876) (lf 1728691) (lf 1728691))) (node (node (lf 2214813719) (lf 918836587491065914) (lf 2214813719) (lf 2214813719)) (node (lf 34638576115755) (lf 9371954898024021098554) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832722075) (lf 84671925010446) (lf 14832722075) (lf 14832722075)) (node (lf 139104664395965) (lf 8117540273311982485564) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811084653856798556166) (lf 1117019160351539302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969646010416) (lf 9372081019704308629600) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1013430876934635680) (lf 8117414150532183326740) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 1022405085873045518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 8191048005539336503318) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 126458870415456) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132458639373) (lf 1044959919126413348) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 120956614574106) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 9150593962542034059310) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 7674566187574735667212) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 101166881374256) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844508686) (lf 1008919575289135182) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8389107771) (lf 9150593979034708475980) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 101164599672846) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 114362363281476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 106501) (lf 3457359) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 12080300084) (lf 11611234443) (lf 11611234443)) (node (lf 127007486189767) (lf 1022435872601735188) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 8191183113528157863958) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9371729710346070769708) (lf 1450033) (lf 1450033)) (node (lf 52232238784583) (lf 1044959919931719728) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 7010609512704666730528) (lf 16040714415) (lf 16040714415))) (node (node (lf 83573018345606) (lf 1144008872412823596) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819259543) (lf 98961818550324) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 8191291194421656813580) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 127555160834096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422904355) (lf 138547391594580) (lf 3422904355) (lf 3422904355)) (node (lf 138551150149804) (lf 9150593980134220103758) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690051161) (lf 114358739402766) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326221) (lf 8191345275000580702288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335879) (lf 3277145) (lf 335879) (lf 335879)) (node (lf 90673421238057828838834188) (lf 139650460008506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 1022407285701640218) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 114359276273686) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 12080701492) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 1008900880974135340) (lf 3959840787) (lf 3959840787)) (node (lf 122609439694991) (lf 1022431477373730878) (lf 122609439694991) (lf 122609439694991)) (node (lf 811059) (lf 8117540257918819696672) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 927840488210939956) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 9371873833230728282170) (lf 8120639529) (lf 8120639529)) (node (lf 136904298930329) (lf 7305586271203111387150) (lf 136904298930329) (lf 136904298930329)) (node (lf 1024123) (lf 7969849227131725791292) (lf 1024123) (lf 1024123))) (node (node (lf 125906229436579) (lf 1117015861816655968) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1026943867054456918) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025179345) (lf 7969714097152671875092) (lf 123710025179345) (lf 123710025179345)) (lf 3359007))) (node (node (node (lf 1253521) (lf 3228009) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 138552290541646) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 1022424878290599968) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 90170288537626) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 1089622) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 8412553062806469427246) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573325) (lf 1044959922079203408) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214780943) (lf 1116994971095728186) (lf 2214780943) (lf 2214780943)) (node (lf 105016045559979) (lf 8486430127586663841868) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060556353690) (lf 7010483402019495477262) (lf 122060556353690) (lf 122060556353690)) (node (lf 16980345020) (lf 122058407919676) (lf 16980345020) (lf 16980345020))) (node (node (lf 11745419427) (lf 1135043454465704056) (lf 11745419427) (lf 11745419427)) (node (lf 1441184869865881632) (lf 1022395190134030348) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876195) (lf 107762072190996) (lf 1876195) (lf 1876195)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3457347) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 11677630510) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 1022425976594284558) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 6936696430122569564182) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 126459138850916) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1022425978204897318) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 90170691190816) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 17046741118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 9371972905825460846638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076821) (lf 8191147079233580695564) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 104465416306736) (lf 8523800679) (lf 8523800679))) (node (node (lf 270353) (lf 1144027564110495822) (lf 270353) (lf 270353)) (node (lf 4094074925) (lf 9371981929517390020684) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 7969849201842958352398) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 120959433146436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3342673) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 136351522422836) (lf 12550758563) (lf 12550758563)) (node (lf 1035937878814244998) (lf 1022401787874983958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 7969840199041750106134) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5301985295) (lf 98964972404743) (lf 5301985295) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 8264979109117012951084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644900102929465414) (lf 1022435875017654328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638077617) (lf 103364830920736) (lf 15638077617) (lf 15638077617))) (node (node (lf 3825410071) (lf 927837189676056622) (lf 3825410071) (lf 3825410071)) (node (lf 16577257623) (lf 9298167918430513791028) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 120955675049996) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 7969876246530466807864) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476983971) (lf 123154362794070) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 9372062995410194464846) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 8191345238716696985614) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 120960775323736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3375457) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 123158993305676) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 1022421579353014298) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 8191345243114743496726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957261) (lf 12483354682) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9150593961442522431532) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 1022425980218163268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 120957017227296) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 1008908577555529786) (lf 12416622745) (lf 12416622745)) (node (lf 136354006106264) (lf 82472901722126) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727329235005) (lf 7969876248729490063420) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8412490009117514285188) (lf 1035953267547095140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228325425) (lf 1035953265466703958) (lf 4228325425) (lf 4228325425)) (node (lf 123709890961569) (lf 90169885884436) (lf 123709890961569) (lf 123709890961569)) (lf 3227941))) (node (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 25841409253391) (lf 15301640276) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198019) (lf 1022438072430329888) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 96767358402586) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 8412634127599762243630) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448465) (lf 1044959922616074328) (lf 14027448465) (lf 14027448465)) (node (lf 8389566549) (lf 122056797306916) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375612431) (lf 112159112200268) (lf 6375612431) (lf 6375612431)) (node (lf 105015911276715) (lf 112155958083660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 8117288046444081840142) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 108864402407486) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782949) (lf 98967589650476) (lf 2751782949) (lf 2751782949)) (node (lf 97322144410151951708749891) (lf 1022407284762116108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (lf 3391797))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 11543429164) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 1022425976460066828) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 6493947550754970746902) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 15033172054) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 1022418281489170468) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 7969849208440028119066) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 15436128358) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1135002771931168814) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 15571116136) (lf 15101206729) (lf 15101206729)) (node (lf 16980582645) (lf 103365233573926) (lf 16980582645) (lf 16980582645))) (node (node (lf 4228079631) (lf 1035940073407561804) (lf 4228079631) (lf 4228079631)) (node (lf 855787295844221082) (lf 1135019264605585484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567305453124878412) (lf 8117315068041846112270) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 140204310257855) (lf 120959030493246) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 136351119769646) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878649892996) (lf 15234875406) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777063) (lf 8191075027137100775446) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 138553901154406) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 1022418282294476848) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 7969786161343779700768) (lf 1958095) (lf 1958095))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 9372080992216517935150) (lf 12416606359) (lf 12416606359)) (node (lf 102762974708232082422267924) (lf 103363488743436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040055) (lf 8117504237917893689392) (lf 2040055) (lf 2040055))) (node (node (lf 15033704600) (lf 125353251864660) (lf 15033704600) (lf 15033704600)) (node (lf 139100906021045) (lf 1117005965339295822) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523604047) (lf 7674728318260832927758) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 8191327255104513048646) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 12482936890) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 1022431474689376278) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 8117423158830949711894) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 11677319173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879702673) (lf 9150503889449974857772) (lf 11879702673) (lf 11879702673)) (node (lf 122609573945543) (lf 1022425979681292348) (lf 122609573945543) (lf 122609573945543)) (node (lf 15570960560) (lf 107762877497376) (lf 15570960560) (lf 15570960560))) (node (node (lf 3825475609) (lf 1035923580733145134) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287171734) (lf 918836584202731578) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769429) (lf 81373390077966) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 8117540271112959230008) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894341157) (lf 136348368306262) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 138546787303508) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517712) (lf 6789077440436839301140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326229))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 139651667968076) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 15234973722) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 7010483408616565243930) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 13825515598) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 1022438074980466758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 7010555471708161441828) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 1135006071070359604) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280857) (lf 8486511182484352008250) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967087259) (lf 7305604285601620901902) (lf 14967087259) (lf 14967087259)) (node (lf 14020088513050138345532) (lf 8191246184813662093372) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 56628003282983) (lf 1135032459483644004) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094042145) (lf 9371972933313251541088) (lf 4094042145) (lf 4094042145)) (node (lf 1013431976714764448) (lf 101165002326036) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 136350985551916) (lf 7046897705) (lf 7046897705)) (node (lf 55531042054213) (lf 15234859020) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 7305604289999667413014) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 16912449622) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 1022431475628900388) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 114359544709146) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 16643981319) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1116988373153267758) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 7969930279830390702118) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375530511) (lf 1135019265344110668) (lf 6375530511) (lf 6375530511)) (node (lf 1548349) (lf 1117004865827684428) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 8191147080333092323342) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148553160883421374) (lf 8117459212916736180292) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 112162266251316) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1022418280415428628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8117360108436166410262) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 139654889193596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990904631520952460) (lf 1022431476434206768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 6936804522011184791584) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 1116987274514333740) (lf 5838675991) (lf 5838675991)) (node (lf 12416508055) (lf 8265060178308352278580) (lf 12416508055) (lf 12416508055)) (node (lf 52232775721031) (lf 107761535320076) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 118759067680816) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 136348368306260) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 1117005965339312206) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114587343) (lf 8191246159524894654478) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 122059079008326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3178841) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 126456320278586) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286981) (lf 1044959918186889238) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 8117459187627968741398) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9298086849239174463532) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 1044959920737026108) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1144009971924451374) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 9371864826031473524794) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584074776) (lf 6789077437138304417806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 127555697705016) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414894044227608580) (lf 1026943869269082208) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 1144037459110920276) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212121) (lf 6051252713483388846100) (lf 123710025212121) (lf 123710025212121)) (lf 3277079))) (node (node (node (lf 1253509) (lf 3359079) (lf 1253509) (lf 1253509)) (node (lf 846773498580123788) (lf 125358150811726) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302231115) (lf 1022418281220735008) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 8191075029336124031002) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 688135) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 9371756733043346669614) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553310987325458780586000) (lf 1022435876628267088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1108019663920054450) (lf 8191201135623248773156) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214813711) (lf 927843786745823290) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550665770) (lf 9371972912422530613306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967005339) (lf 6493974567954688507918) (lf 14967005339) (lf 14967005339)) (node (lf 16980541660) (lf 8191327249606954909756) (lf 16980541660) (lf 16980541660))) (node (node (lf 10847144904496058220550) (lf 1135033558861054054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441185969646010400) (lf 9372081021903331885156) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859683) (lf 8191201126827155750932) (lf 1859683) (lf 1859683)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 102266258800686) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 1022413881966198798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 84672461881366) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 136354475212896) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 15235055652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 122056126218266) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 87970325725196) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 8191201142220318539824) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613441822734) (lf 1026933973664432206) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 33539064504365) (lf 9298167931624653324364) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 7010609502809062080526) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 8191327254005001420868) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 123157382692916) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 1022438071625023508) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 101165136543766) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 6862999537914772619308) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 11811971120) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 7969840204539308245024) (lf 16040927441) (lf 16040927441))) (node (node (lf 1253401) (lf 810743599364210734) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 1008905279020646452) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215151174) (lf 114358605185036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 8191201146618365050936) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 138547525812308) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9371954909019137376334) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 8117540248023215046670) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162383) (lf 120960238452816) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3342681) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 113263388508236) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 1022408385213284378) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 8117540252421261557782) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957263) (lf 12482723845) (lf 5435957263) (lf 5435957263)) (node (lf 11289668610479358230546) (lf 1116987273641639980) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 122609439662223) (lf 1022439173955239998) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 8191327234213792120864) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 98964972666932) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 102260353433658) (lf 8120639513) (lf 8120639513)) (node (lf 136354476007624) (lf 7969669057857863204878) (lf 136354476007624) (lf 136354476007624)) (node (lf 1040507) (lf 8117423179721670639676) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 1117015861950873696) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358201) (lf 1035951066443415638) (lf 4228358201) (lf 4228358201)) (node (lf 123710025179297) (lf 87970862596116) (lf 123710025179297) (lf 123710025179297)) (lf 3490079))) (node (node (node (lf 1384593) (lf 3309929) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 139651802185806) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980291) (lf 1022425977802244128) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 8117315074638915878938) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 704519) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 9371783754641110941742) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 15235416144) (lf 14027448525) (lf 14027448525)) (node (lf 8121131093) (lf 8117459195324550135844) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128791) (lf 1135009369605242938) (lf 4228128791) (lf 4228128791)) (node (lf 105016045559963) (lf 9150512914241415659596) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060556288154) (lf 7305631307199385174030) (lf 122060556288154) (lf 122060556288154)) (node (lf 139104597278908) (lf 127555966140476) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15503581351) (lf 1144052852743716988) (lf 15503581351) (lf 15503581351)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 8117459186528457113620) (lf 1892579) (lf 1892579)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 11677646894) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 1022431474152505358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 7010483406417541988374) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 136354743648356) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 1022435873809694758) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7674593220167616217120) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 9298194936729743179822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 96766418878476) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 107763951239216) (lf 8523800663) (lf 8523800663))) (node (node (lf 794657) (lf 8926183508) (lf 794657) (lf 794657)) (node (lf 8389107765) (lf 9372062994310682837068) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 8117423154432903200782) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 122058944790596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 1035941177416278150) (lf 1022405086409916438) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 8117414151631694954518) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723237347941498886) (lf 8926183431) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 9371783753541599313964) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465358) (lf 1044959920468590648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973810384) (lf 7969849211738563002400) (lf 15973810384) (lf 15973810384))) (node (node (lf 5972893719) (lf 95666437783598) (lf 5972893719) (lf 5972893719)) (node (lf 855785096216887446) (lf 9371954894725486215220) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348821) (lf 122055186694156) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 8117450199120411656248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8338730055520019054755) (lf 125353251864662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516143) (lf 9372081009808703979598) (lf 516143) (lf 516143)) (node (lf 53332555800657) (lf 120955809267726) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 122060286967896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3408225) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 125358016593996) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 1022425977399590938) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 120956346138646) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288604689) (lf 13690830853) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 8191291231262545068174) (lf 1022435875822960708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007251) (lf 122056528871456) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1026919677798285319) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 1026922976333447226) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 5903651735997144842254) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68726792364093) (lf 8117450201319434911804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526037914533249156) (lf 1035953267681312868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325409) (lf 1135033558256894038) (lf 4228325409) (lf 4228325409)) (node (lf 123709890896033) (lf 96766955749396) (lf 123709890896033) (lf 123709890896033)) (lf 3260709))) (node (node (node (lf 1646761) (lf 3285391) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 15435874388) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695947) (lf 1022439171941974048) (lf 1695947) (lf 1695947)) (node (lf 1958059) (lf 101165404979226) (lf 1958059) (lf 1958059))) (node (node (lf 5570207763) (lf 15301640197) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 9298077843139431333934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 15235481688) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 127554355527716) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375858209) (lf 112159246417996) (lf 6375858209) (lf 6375858209)) (node (lf 105015911276699) (lf 1008918473160163404) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 8191075022739054264334) (lf 53332555767885) (lf 53332555767885)) (node (lf 14093884496544902529086) (lf 8191291221909447508030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 1022408384273760268) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 120956211920916) (lf 59930430971941) (lf 59930430971941)) (lf 3424565))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 123156845821996) (lf 7046766629) (lf 7046766629)) (node (lf 14161633475) (lf 1022431474018287628) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 6789095455934860443670) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5033287691) (lf 3539315) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943849737030778894) (lf 15301640278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388921925) (lf 1022420480512458788) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 8191210137324945391642) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1144009971320127534) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206673) (lf 5903597691702104670220) (lf 15101206673) (lf 15101206673)) (node (lf 16712114405) (lf 8117423167627042734118) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375563279) (lf 1035940073541779532) (lf 6375563279) (lf 6375563279)) (node (lf 855787295844155546) (lf 1144026463994544204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 8191102044336818536462) (lf 15101305037) (lf 15101305037)) (node (lf 140204243271902) (lf 122058542137406) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 1022405086275698708) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 87970996813846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 139653412798566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769924) (lf 1022420481317765168) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958063) (lf 8117360113933724549152) (lf 1958063) (lf 1958063))) (node (node (lf 98966046916740) (lf 94566926155820) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819308711) (lf 8264979113515059462196) (lf 12819308711) (lf 12819308711)) (node (lf 102762974726246480931749908) (lf 104463000387596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 8191291214212866113584) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033704592) (lf 125353386082388) (lf 15033704592) (lf 15033704592)) (node (lf 139100906021037) (lf 1135020364117213262) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321423) (lf 8191237152325639897102) (lf 15101321423) (lf 15101321423)) (node (lf 3326217) (lf 118760544075846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 12482953274) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1022435872735952918) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757367775272) (lf 8191210135125922136086) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7600842263877932630150) (lf 11678031918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 1022431477239513148) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 7674737335355692335136) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 1116988374025961518) (lf 5972959257) (lf 5972959257)) (node (lf 1107989973884518550) (lf 918836584336949306) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865689) (lf 5682272792713718054926) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 118759604551736) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88253503491431971867082756) (lf 138546787303429) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 139646433149012) (lf 8523341883) (lf 8523341883)) (node (lf 106389051217826615441096736) (lf 7969669061156398088212) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162391))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 13825114190) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 1022407286104293408) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 7305631313796454940698) (lf 1007725) (lf 1007725))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1022439174492110918) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191147092427720228900) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1144013270325116980) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 9150593969139103825978) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832787659) (lf 8117261024846317568014) (lf 14832787659) (lf 14832787659)) (node (lf 114852565098911132447113276) (lf 108864268189756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628003266595) (lf 1144039658604183652) (lf 56628003266595) (lf 56628003266595)) (node (lf 3825606689) (lf 9150621011627589025888) (lf 3825606689) (lf 3825606689)) (node (lf 1013431976714698912) (lf 7231970434992514236436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 1022399588314824718) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004484) (lf 7969687076654419230742) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 17046683734) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 1022435873675477028) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 118757591285786) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 1135002771931185198) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933443) (lf 82472767504396) (lf 5704933443) (lf 5704933443)) (node (lf 16443547829) (lf 8191291208715307974694) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375858199) (lf 1144026464464650316) (lf 6375858199) (lf 6375858199)) (node (lf 4094124085) (lf 1135019264605601868) (lf 4094124085) (lf 4094124085)) (node (lf 138553499295948) (lf 96766553096206) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 8191246189211708604484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 113261777895476) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1022420479438716948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 8191147084731138834454) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 8264925065921484406828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989720716) (lf 1022435874480783408) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718415) (lf 7010591498306157215776) (lf 17114718415) (lf 17114718415))) (node (node (lf 5838659603) (lf 1135001673023848492) (lf 5838659603) (lf 5838659603)) (node (lf 16577405095) (lf 9371864822732938641460) (lf 16577405095) (lf 16577405095)) (node (lf 52232775720983) (lf 8117459182130410602508) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 120958090969136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 136347495596039) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 1135020364117229646) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010940110) (lf 108861181181966) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260685) (lf 8191327260602071187536) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3211609) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 136351925076026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 15234940950) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 8191246163922941165590) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140973581) (lf 12080685108) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9371873825534146887724) (lf 3959857203) (lf 3959857203)) (node (lf 122609439695047) (lf 15235252284) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 8191291205416773091360) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 837768495663366196) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 8265069188806141919290) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 6936651389728249266190) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531562716496056) (lf 7231979464182001549372) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 99517413499043) (lf 1026943869403299936) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 1144050653250650196) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212113) (lf 6789122476433113088020) (lf 123710025212113) (lf 123710025212113)) (lf 3326231))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 846771849111306380) (lf 126457662455886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996995) (lf 1022420480244023328) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 87971265249306) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 1106004) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 837765193974366254) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644407632502259728) (lf 1022438075651555408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 103365099356196) (lf 2007157) (lf 2007157))) (node (node (lf 4228128795) (lf 102263507550266) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665754) (lf 9372062984415078187066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14966939803) (lf 6789122473134578204686) (lf 14966939803) (lf 14966939803)) (node (lf 16980541628) (lf 118759872987196) (lf 16980541628) (lf 16980541628))) (node (node (lf 10847144907794660253702) (lf 1144040758115811430) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441185969645944864) (lf 9372081023002843512934) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 827491) (lf 103364025614356) (lf 827491) (lf 827491)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 112161863598126) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943860034904068) (lf 1022420479036063758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 138553498501216) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 1022413883576811558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 6789140497428692369440) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9371954891426951331886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 8191093036038052151308) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 103365904662576) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1035941172919189582) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 9371954907919625748556) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338135) (lf 8191201123528620867598) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 118760409858116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3244369) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 125356405981236) (lf 12550791339) (lf 12550791339)) (node (lf 927851487757353094) (lf 1044959918052671508) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 7010609507207108591638) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5301739535) (lf 1105925) (lf 5301739535) (lf 5301739535)) (node (lf 3288719401) (lf 8264952087519248678956) (lf 3288719401) (lf 3288719401)) (node (lf 52232238784527) (lf 15235153968) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040927409) (lf 8117414157129253093408) (lf 16040927409) (lf 16040927409))) (node (node (lf 1677910037) (lf 837765197128482862) (lf 1677910037) (lf 1677910037)) (node (lf 16577454247) (lf 1144013269855027252) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151126) (lf 118756651761676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543862660726840) (lf 103366441533496) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476967587) (lf 139646903238740) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 9298194954321929224270) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 8191327224318187470862) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 122059750096976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3342685) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 13690896460) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 1022413882771505178) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 8191327228716233981974) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731789) (lf 12483338298) (lf 2214731789) (lf 2214731789)) (node (lf 1482931) (lf 1135001672419557420) (lf 1482931) (lf 1482931)) (node (lf 131405532684431) (lf 1044959920871243838) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 118757993938976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 98961684070407) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 1116994970223018042) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866572952) (lf 8117243010447808053262) (lf 123159866572952) (lf 123159866572952)) (node (lf 1007675) (lf 8191210156016643063868) (lf 1007675) (lf 1007675))) (node (node (lf 125906229502117) (lf 1144037459580928096) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228358193) (lf 1135030259721961558) (lf 4228358193) (lf 4228358193)) (node (lf 123710025113761) (lf 7231862348601457147924) (lf 123710025113761) (lf 123710025113761)) (lf 3178789))) (node (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 704596) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679563) (lf 1022431475360464928) (lf 1679563) (lf 1679563)) (node (lf 109412288176133264657432618) (lf 91269800181786) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 1106006) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 918829987267182638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 1022438076188426328) (lf 14027448521) (lf 14027448521)) (node (lf 8121131061) (lf 118758262374436) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612439) (lf 1144016568860000314) (lf 6375612439) (lf 6375612439)) (node (lf 103916399648923) (lf 9298086866831360507980) (lf 103916399648923) (lf 103916399648923)) (node (lf 120960373571738) (lf 7674566188674247294990) (lf 120960373571738) (lf 120960373571738)) (node (lf 2089087) (lf 107764890763326) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1144052852877934716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033746499) (lf 1022401787203895308) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 8191246162823429537812) (lf 1859779) (lf 1859779)) (lf 3309875)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 123156980039726) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 1022435872199081998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 7305631311597431685142) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 138553766936676) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1022438072832983078) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 7969741125347505913888) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645284720644) (lf 783720902088310828) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 9371981913024715604014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 101164465455116) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 8191246178216592326704) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830161) (lf 9060401236) (lf 6509830161) (lf 6509830161)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 69825364418639) (lf 8191210130727875624974) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 8117504250012521594950) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 139650057355316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035941177349128326) (lf 1022413882503069718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 8191201127926667378710) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198713999) (lf 11543085061) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526737) (lf 7600977387255553949740) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644899552838074382) (lf 12348842040) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973810352) (lf 8117423164328507850784) (lf 15973810352) (lf 15973810352))) (node (node (lf 2214797333) (lf 95666437799982) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270054) (lf 9298185932829023305780) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882133) (lf 6936642382528994508814) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 107764488110136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 125353386082390) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 125351037157460) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800609) (lf 122055320911886) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 122060555403356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 126457528238156) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 1022431474957811738) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 122055857782806) (lf 16712016041) (lf 16712016041))) (node (node (lf 5436088337) (lf 13691297868) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 8781587041621250719886) (lf 15235317828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 127554087092256) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1035926879268028468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 1116994970223034426) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 6493947546356924235790) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020088513050675347548) (lf 107764756545596) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 1117018060839911524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228259873) (lf 1144040757645852758) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 7231952420594004721684) (lf 123709622460577) (lf 123709622460577)) (lf 3309861))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91276186993368266130636814) (lf 16643981396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893197963) (lf 1044959918857977888) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 7010609509406131847194) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 15301910628) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 9371864819434403758126) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 1044959922884509788) (lf 14027432137) (lf 14027432137)) (node (lf 7852564565) (lf 8117360117232259432486) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127759) (lf 112159246434380) (lf 1812127759) (lf 1812127759)) (node (lf 105015911211163) (lf 1026932871938080844) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 87970459942926) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902398014) (lf 114361960628286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541159) (lf 112161729380396) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 1022413881831981068) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 122055723565076) (lf 57731139018789) (lf 57731139018789)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p33811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e036806b03414566353823707960ac28abc06b00de0b2a8aac6a30f11454e01d803f22a31afc33e826aa29f1a84317514d9e9a3bac2ff8f3ea297404c4085149844a0a02437c5f3229120c643788911061452638386550c1d451e0ce8edca28b21fc43451438d2a18723d0c8890f42017a887c4ef221e017a3ecc05f0fb2071a8a0c6f90d0e17bc18d8319037e0e343018761227f219c44888a0a27b053c03f513b851e07da89cc84d0f8f225c3e351378aa601fa88cc1592231220e44f88830dad44d61b0807ea26744bc08d9131909e1ef644c87bca25f11342a7512d80be0284895c7ab0f3d44a621d84e4a24f154c892c50700fd448e026804f068d221644888850dad1fee44f87fa8f6b225c3da51218e3e14d4425861c8f5722643d5511f83c644761e9833ea237056c88cc0f100fd445e026804f068544562328748a22703cc03f5111920201fa594c39d07262ca23ecc7d90f3d1e8e2a7805f0f46214a887d10f0f412146428910f911220da886c2c900fd1f6e44487daa217279c4f4807ea21303a403f51079fa20faa882c15d00fd440e13283b0a2030b0487fc6a7055943f61a3833f0216053c09950fb8406071a87cc6e30ae143de86c85770d0a144c2888233045e00ba87ac68f073e1d9284cc6b1213143ce39386a90f1121264488848a1e3057410e90ef81ea01fa876c819101921c643f8870a0d319dc8348808a1d71a7c05d90e9856a0a0a873c8a910061df63aa877d0da20db2872d0131135438e8438684a1c3227c42e506f8be241ba86fc71b0d2a1dea86ec1f50555436e07380c4a1b319fc3738576a1af10ac30e50d5843a0d9a869c4f509bd43461cf90cf856a0fba866c473094d432e231807ea11f0b7c1c44fcd90f20e247e682e505ce423a3e8c8970fa13f263d1805e90f31a0c11d823d1f9120be43c889f105d432631386608f371e6c3f450c790f619da862c6a30f0d430e23e90a4a1831b742b850bf8ea61c743bf508b8dd60b94173908b0af142f62b986eb07151e563ca889ca177140425550b9846e1a127e3c16709063f1c85b47818eaa1e0285bc23d02ce0e2285ac07700f6068a859c69b0f0142c60ce90af834a3b72856c7530d1e0e7c15a876507de42ae44e889f1025217e35290448f2f1e5c42f45598a7a14da2aac55500f61562854d0630fdd429e10f82caa14b1a9434250a388fe11ec01750a18eaa1d7c84fd075213b1d5438d86950ef918862f88620a13711cc82247698d1a1bec3b45099879e1e2284bc3d10f11425610a820f0c21424e2fa85f903ed21de3cd88770ced424633b889b115621da823d04704d20b040fb508f8906422a846c09b02ca422e240802e88f311e423a802ea11341cc45750878bee17e4017508585be0e2a841c71d0b3e1dea840c8a3105721fc415507f8b1a1dca83ec7550ef941ee2f9870b0c2141e611b82aca0ef17cc8225075a0c622a2836c75520d941ce448886ea0e308a4140506f88561882425c87110fe212a836c225077e0ad4835c78320ba0a02834c87f10f5419e28685348ef71d543bd506582ba0d9a831c8ab113541863aa878320ba0a123f9c87f0fe5417e3aa8229078a0a1c3c1905d8fe621fc458505b81960324011807302651e8e43e87a28c4b0b8c376810f06810a4e0278625052607da18fc03f041e06d40ee4315862a1b7c18f40ad8076099405641078212041c376505985b20e0a82bc6a7015a024411c8684a0ab0b5c1a05053807a1c2409441a78e56069a828c5d70d85413e01e815500fd18a62fa86290d0941360da81daa097086c330440380a2100c2398436a093013c116822f03ed411e108820f04d1133e2678403086d3f167e29047087a10ec26283fd094d411e22b8459094d3f162678fc4a08b08c434240018016000428f8410a087013c109807e82430414090504182d20dfc81fc56f0d0940f60828155024140ee116903988ee1a1281bc159034140d6028845d00fd40ce1339028a06304141858120a05f09a4814502d86ea05a2815c0eb034140a601d80ac8fb322643ec502782b206a2412c89710494096385876ea047119c03f5021a03a1d9c80fc89b0f36200c440836d0ce61b5a80ec6650cd61b5c1b688851122201a80dc103024d3ff62d38ffca03301cc2ab50178a1a14f429a50158d661392809c8ab10053f1e37585789e9f3f1c2bc4d219e9e34842478f50a0231d541e2869d04521e047f983709fcf17bc380868b1fcd403e16c831ca01b14f42e2500b8be6183a804c4770aed401e23b8775200b1b742bb4817916a0fbc3ccc799102d400e2308748a0030b7c3764fff9f9e216a7fec47d0ae13fee23e85789ff31bf434783a10ec13fde16f83829feb1d547fa4fef8eaa3fbc3cd889b1fbe20143ca88ad1feb1dfc3c086c70cc61d827efc36f0d963f7a7f9c8ad1fe3227c4024fef8eaa200c454836f0da21dfa7f6c2cf06d93fae16f8fe9846e0e0a7f3c1c50c093f960ce834d07d93f8e2078f5c9fc313a42e24fdf86e219ac3b04fdd8eaa1a74112877d1fb719dc456889f10f13f66378868d0ec13f5e37b834d0e693f561fe84570e0e10827e9c2b50d3a0efc1f5877d1fa320447e7c8ab11513f362bb86eb07113f2e2be85209f9315dc7e3c5110a2600ba0d3c5f50d5a07d431941a5834a01cc0d34fc5880610fa7e1c7290f19) (ReplayFast.packedGroup 6 0xd846fc460f8e0e400c3074751804e11fc894474f8e9e1b643a85137a1c217aa873c15b035543862a89136a13305440a7874c9efb1a9423984e09bf30d7c03f4df78e4a197c1af874a9a8737e46a184b51bed3de66cf8f7d096a3de2831ce6b1c4605fc6bd4e71833a2a5a668c6a509ea1b0a644c6a509f61b0a627cfcf10c527be37c822912b30f144ac489da1c222724acc69d10071d4c831479b8f36200a4a0c6f90d0e1d863a98760923f17d483448a98e42455217dc91f008221bc17d916312b50bee48982fb22de250462787530d0e1be43b0889b1156458c454891313de0bec8b78941189e247c4a783ad07763d64392895893df0bec48f916313dd313e1cf8393124527be35389670e42425a4a0d1630e4a244c17d891f128227bc11b917f0ea60104437895b0df21a1c3b0889b115622a48b7895905be45ca4acc3b5213a257c2fa895893df458c4b349418e42426248fc2e905f645bc489839d123e25041d68cce923f244c17482fb22de25041d6839d22de1a9c020886f0e4a425c48f89ef13ce25c41dd8f5893df0e7401f89ef1dde3d640e283bb12451ffe3ff87ed90fe1fb248fc39d0dfa45bc020886f076a256448f839d0dfa00fc34389ef213e3bbc0e2892a93df00fc7388930923f279c48f892892b31a9c327862f051e26da4a2ceef1bde0bcc79b494185f608dc174916f22e9122601d80410a0212ba17dc913008221bc17d8c4f09121b842fa806d00d6458c4ad8935129e439c34386f9076e259c86289590b5206a2244c9130dfa313c17d86e10bea0104437806d00d60e742448943128a1a1c8c1894b218a16a40d48941100b0674640448992260e7462782fb0dc217d4020886f007e20148aa918913de25dc1db8c8919a2279c2ff8488a3130efc66c480585f61a0401f803b189e0ba4489839d23120eb413582b30dfa1d4c020886f007a0ed461c8c9505e60fac409889f113a20143b08fed0d0e25c28c4c6790d0201ac01e803b007e01040378cc3185e09bc8c482cb0d7e329c3a382b5199214744934c4f85f61b8434085f51226313c8c7517f807600fc1c6839f22fe46328c7c04110de00ec01f91630c8e256c49a895f12ce1a1c37c83bf213e0e341cf918d84de24828c5c5d50351462601e803f185e321c1798cb8989f244c1ce86fd05f61b842fa804110de191c48d8c4f077e250c4a291878d0e45aa627c03f192a00f461c82f319820e74667806b0026018466c83750652030c6328c4f02fe3092750c42b19cd0bee17d8ea0a1cf46043a9895b126a253c34386f90d3a0e4c87351858d4a1afa8bfc03d007e1c248074ea1a2c6233a4acc94f0726004c0358061018624d43a9801700de07dc2d48959033a1d846bf889d113e204c750827707dd45ee35284f909c5456e7e883ec8ec71d4c3b14fed84523fb2834c64f0e46453a700c2570d090bee8ad804110de0bec47f491f8d1e427c4ed486983c60acc14042fb8e4a244c37e82e900d601bc34382fb059626dc43483ad1c021a1c2f7803f123e0e84738c1c51ddd247e00b8013047e1d4c4988923123e24ac351839304520b3c1db86990d0a0db4235906890d301ac03782cb0d0e1bf432388691c0338041d081c51ce13e2635284f90d8539c601f8e9b1dd20ad41ef909f1289380637e891f12560e741df909e936f193c439c6a10d7d21a6035806f059600fc4a58931056a07147744647879a455217dc9130e5a38047c482fb2302090434385ef0dfa1d4c01e803b006200fc020839d23063a6c7798ddb1a321d8409f80d71146227443f889f10d2204c3018635089e454c15983eb0696191c4398875111221643d687a50142000c02f42fb922638047c48725136e45544a58977073a0edc17d49b7876a244c7008f890e4a0ba403580150026018401f839d05f6431435180c320820ebc7388e9902da360217dc6870bde1bf43a9894b12ee08a4167836d100622ac43187f91136181417d87670a3e26da7c4c725007600fc118826f1f12461401f8ef1077e231a7c4c06b002601841ba80c3007e3a6c6c1816d1ce538064898e0122fe3e22873c22920c71d8483190e69f131c948bd8041230a0f047c485ff1eed46168aa891a906721fc419517f873a1c948aa86fd22fd460e84f9181877e0eec49b517f8d0e246c8b5c3c1213d3806700916b22f7193c482516b9c0218d41da89130d0e1c9437e82e9073a427c8bd8489218a0ebc1ce916b22fb067475d516b8b5223e2244c6870bde1bf43a9803b008225dc8b5894b04520b3c1b6846b100622ac431889b0c021d9c2bd8489095a263a8bdc3cd12353806489917d0bfe454c15983b50d0e00f41ce86fd0ea645ec700517da2a60acc1da8687007a01041ce86fd0ea637cc8bdc76105e645e6453879907d5427e3a9909f0ec144ce28e9132a2d725dc4a58229059e0db434c906890f707148b544878d121c042f7875704520b3c1b68803101222ac43f886310f6180433b848b090e301a8bbc2cf05ed45d616f83cb22e70ecc1c1517187620c728b7c03b007e45b6160822d04d545ae38085ef0d160ad4112839b0c06093c3f5c86711221faa8b4c96522c71c248b15149856a45228b3c67d0d8545961d7826ea2c700f401f82d722c51fbe45587eea2c70d7418d516183f63282895d12b00bd457e02f912b014d457635284f90d79)) (q (ReplayFast.packedGroup 6 0xe8c136522d85b20c6272bce5702e636da8ecc50d23b148ae3de879ca453075c30a52278722089c1b852258d661a12911c50d0a41488638e853d243f1dfc7ff85c8870708c41c1521d85b21bb290dc6fb0a7a48663b1889d913a1722175c83b1082221429182eb0e69485e1e0877ea42b1a1c37c875ea4270254065521184624162907c08f205148360ac807ea32711dc8c9520b8df61c7429e9209a3fa1722903c4010839481639386a90f0d480e347839f0ec1480683a877aa3ff150c2e450fb9142109c87d51fd90ba216c3ca8fcf23f71d7c331877aa3f306947614843881e1a2437f850d0a42210c41e9145108e180429a91f78c6a109c3164f419e8214c471a51f5a0ea1d828f9c1b903b147c642288a4a3df03a415651ed87fa10da8cfc581235a13a48cf88a4a3d705ac29b51e98ec243941b751e78d1214f437f850d0afa103c29084951056210a8f2c0bb1b25478e2c6876ca3c305ac72451df8fc2104a8eec51d1bfd476e208882300bd476629f8534a3af1c2c3b651d588b611743a451d38de6180232dc8571115183e32d860ea3a30d2418b51cf8126030a8e6c70522be11a43a651cb8f2a22328e4c15d0ab5471e0ae855ea38b1bcc31b8732a387055409251c18126032a8dfc63722771a2489d50d783ae0c5a7e0d0d71f813f2e207853d0a1a1bfc7e551bd8e120c628ddc19d0b9146e6385900aa36f024c86d51b5812603128d9c4f308e6136a8d8c7210f0d46be3008521108a21aa8d6c58123571a343af51a98b161db28d3c47d0b1215c28d2c0e90191468607981a2a33f1e5c2e2500d8afe40328c9c5870ae146466bf81751ab545ce10b81e0a2bf1c143a551438dea151439851418d1a1604850513b881e1802893c6870ecd44862a18730a2331c8487ec6af0f0d43ee4248534a1eb039c0644fa7844a215226ec67b09b93c46788861b1f4d435e7a5872f1f79431e1fe843a825f18dc398412d825a04bc3c78792a0db14fc398506b80924682830c03322bd417e3a99140a0b71d5483550218ea6408282bc04b233d411e2f991728ea3006c3a850318be2448280ec505224d3fb689190fc9fbf013c8234fd38d3a41827e2c03b20ad199e333901c91571d4c7ef489f8eaa3f4a307c5f30c1d226638f90d6912f1a7483648918d3a417a447c0511f8922262f89192910f1d5c7f648818be2450a43fc04f227521f610e911890eb00dc87d486d8ea643d2433c04d20b521960aa903090c3023481643718eae0dc2300c5ef0c01046601a81188c3b17c430e41cb806e072a0e4c0370391071e01b81c6882700e420944118072104220ac0390829029601980a4814300cc05040a38066028a053c033014d04c60228130823b00d408e40bd808602f20f5c04703d507b602381ec83d3011c0f4411f806a047a20bc039082d073601b81cc83df011c0f7411b806a046a217c049085d10c60248430885b0124216477f8eaa1dfa30fc5f10c3d20fe44f883e90b3227c43247a591561e9242bc8ab10d9211e45588468fa722ac3e9482190fa20823eec87d0fb91ebe43e87ae907321f441c481f9112207a3f2c8890fc91f2e44487ca8f7f22243df484590c22112416c86110591f5643087d490ab21fc86343fb90fe0fea420c891111d1ff644887fc9077224442048299122219a407c80f10ad208e4078822903b203c42a481b901e20ea40cc80f10510b5642c82d48fef216443a47f590b21fd23f3c8590fcd1f7e42c87de8f2322643c847e1913220723c7c8970f1d1e9e44b87e08daf221c36b47a591021b5a1fdc81b07f50b563fb82d480bf1e9c02f479f8f4a017a3cec79f00bd1e4e3ce805e80231e4c00847918f220042406c80d103222d43c150b38eaa42ca1b6c75706d90dbe3ab836e8ebf1d4c3af47678ea61d9a3b2c7530ec93f663a98fd88f071d543c146038bde180a302c5ef0c094636025918ca1b7012c86d514f8bea453a7bec4f51ef9440611691008527084414940ad81da02b284ac5f32129420e34d9082899f0144267504d841e413281ec03d2079048601e812083ef013c0fb443b80a210ea21fc051087d10e60288438886f014421b443d80a210f20edc03f03b5401e2c59006815f00ec05741bd8bf206f2204c5f70811049e01e8126824700f409140c78096031a065c04b019518ce2fa8632a03700f480d4133809a04ca064c04b0191030e02580c2818b012c06240b1807602c2059c03b0165049601e8124825300f409446118be61842318c5f50c6118be2fa862e8c5b17d431641d9807e07620f0c03f03c1077601f81dc83bf00fc0ef441f8082107a20ec0410839108e0208422884301042104425808210927fcc7531ff1184e2f986128c2b17cc30a5093809646427eac04f212520be0208fd48cef20bc33b51a38492091468c478f8f1e00428d0c445221d467e0618095233b025c342519b80be04643de879e880b10ec2fb84050dd9465e3768115232d466675d8f690b863dba8cbc681232d44ce0a180392265465e33f809d210d465675d8f3707ce3c5a8c9c6950c3d464607484c32319463e36d86e10e91463604b80c4a31308dc1e582aca307012c02782aaa0d317d40fa9068a2ff1c1c32a8748a2eb1a2c0e2824ea2e717e434081dd04d5455623684e9097932261648c88a2533d2c1f38edc9e13368413b8f089bf3) (ReplayFast.packedGroup 6 0x224c44691450ff6180c30282fd0c6a18dc28f8a231df241348a753aba4f21ccc8e286351446453c35081f10d7e1af49d4c0f505954e8e9ce82cf2746201c45793a514520eec9d3d07d0ce20db29d2c5a921894e8e1678757069a4e742f792790a2f1ff4420888505f2145c39a5177869a45da9d0c64b0d421af29cfc72921894e7638c8a1ca7374b0c83e45ab8b56481288cc5ab223120b63008495105a21aa801c42508c6400a9ccc5a90f0d4e5e10d81e0a72b118c2125393a3861d329c3c72522bd49e69c38a2724f2287c37793898b121db29c2c3bb044e4bc29c0c42b2106167c4588833097549e69c486ef270228943b6876f24f227e41d49384a4f349e450a83a527094e362159030a4f3089c1b48241071a15ec9c68a290d961bbc1d592790a761c8445490c5076a16441b6880b2533067494c514ba2960faa9c8c72926254e369c68a210dfe286a9c6d38d270b4e14509538da70e289c9c8938d13f20ea48125391a70e289c36386ef0ede0e9450a83bb0efe4e3e2ca8a1ca71b22b47f89387144e1b2c377876f071a0e9450a83bb2717089c1b65389944e4e1e37d8a1aa70b1c0c50d5383844e27e29c0c6f514354dfe39586eca19b13cc866537d916222bc8a288410c061ccc8e8c1bf23a14dee3728316a6f30b64807831702aa048a9bbc1d704d14b8697088aea6eb180c399885990b222329b9c15b23414dc67e7907ca6df04ac82a536d8e4a0d7482a536b8dfa0e5c3b0536982ae155a9b3c57f0df61d7a9b0d36126cb054409953638cbe0bec03f5361821a043c9ae535f81e6177c0d1535d8e821cec376535b820e4d2a9acc43b086e100c9515357821e043437653558116038c81480af25f2030c23986b324b94d4e07281a0a6a303e408e534f8cf612a29a6c2e504760e229a5c153024507ae30d81eaa6931e9c0f4827301854d1e01980db0f254d163ce87bd02354d0e0ac80e521954d0635a8684814b1eac3f080a5082e09042fd81e0a67f0c2c092533d8bb21b0a3e7c70f0c29138e40c87ce89bb1374271533b8092011472747f58d521e3215dc79f0fea0aea99cc5c31f794cde208882390461eca99ac45d08794cce33d84aaa663208c3e2532f8b620692996d013265720441f653298206048a993c2d725d14c96394878aa6471cac35681f50c5d4c863868774a63f126c3424345840a00dc022813b1f910cf61a286e506794c760a180f90a6204c298dc83726331f2c098531782221bb298ac0f902354c4e16b86ec837306e40ee53118c120772987c05b00b201740e387df0f861ec4986c119000e0282198c10502450c9619883250dd94c2e947811aa613182c210530781f6046a982c4c5086d4c0e04680aea6031e9c3eb52ff8fbe1f0a97ec3fd218e1934210425d8d0a097430852fb87fa10723e8c2e3005d02f604080bc8f531f443d452f98116038c062477d9f9e404c3be52f7902620447f88fcf0ef94bd637486e106854bce3ab86cd10aa2024458877c8d9b1b3436992f1a0fa4bbe7f9836ca5db023c07780aea5d7085c0ee52e98e4a0cfa973c6fb0afe1d8a972c0f1204d185e0d781c903da17ec30b8660a197010486552e38c161092970c8410e654b7e55d839f16d14b76331907ca5b744fc30052d98da20db296bc32b064e453a96ac155060e0d9a969c72b0c654b4634e8229100532766718c9d0c3633ea967c51b02354b36073829520ad19263cf87f70c914b2e14a80c2a5931a3c37d87609d4f3a9c79585c31e49220638d909d21122202141c22905054b1e04580c2a18f115c86352c58e3642748e292c3908222ba960c2c107a54afe0d781c6a57b098c0ed52bb986e0bd464952b9871e0e6c4fe52b7988231bc0b58c58a56b0a5407382ca956b0e7c1c9839d15694ace020803b09514abe39292aea5631a3c3b252af85b21c241c486810dd94ab60ab8128a5170b7c94552ab878242ca954c3e11d614a9e07580b2a54b039406452a38d561a12950c0e301654a7e34e8782a53b05fc6b9527b8e1a49ea94dc3bd017635ca875c3bd21d54a663cb85c890b714f442d8558a52f1bc43b1529585be0f341c252938a7a1722948c68924b14a3e3d787c0a51b0b3c1c7836ea5170f2c11b838aa27344e42a552898e2a1dfa943c3a70edd49863929260a50b1a343b25283821604ca42dc5c9108e216a940c3bd215949fe1de8225247546f61ae91bca4fb1ca41e6878891570e4c455527b874a1dba930c70924c149e63929260a4ef1c54928505b8d3a416a93ac2d9022e0d2418c5273838a1c04301527187921dfa935c3c924d549be3688782a4db0e5c443526b8d3a1e028dec2d7237949a637d8762a4cf1c343b752658c6a180a84bc7290d62425a931c2e103ed49861ae874ca4bf08b413642ad845a0ab292ec22d0d09496e21584bea4b3103c302525783ae0c7292ac3770dd9494e05d8d7ea147428c34250d78e1e435a928c75f20ea1dfa927c83f11594936387900aa47f1bf4347923ea4971c843c55249811600ba923c68f0ebd491629f8536a48714fc29052418e1e075c308523f87421d9a91ec2d907093e9e34f8fa6a47702ec34f82829c8705ac0b78e42a4731e9444d523780f2157a91ac0bb0d3e45522acc50d0ab146b637891aca1c7059c0b2837f21c548ce0ad855f00ee06a2918c2b507d53ea62988fa8a45f))) (q (q (ReplayFast.packedGroup 6 0x170c64053f580ea01e4163822103564f829f9c6790be617dc35e86bf1a0a098464a85ff19be127c22f841ea7e30b1c11086bea7df1b6c3b651178dc21ba488b5139807a44e261bcc93186e0bcc65e53ed80d601b40d553eb833a31fa9d1c15502510af654a82bd27454fa665e83e719654f962f985f727bf11842104d03a7be056403581aa857b4f9415e8d02a7c7057403f821d27d5340e1dd8cd88ea31b8436d93df21ce1d3215ec3a90d0217cc2fc87511a060af40ee82c104d51d463bb83a707a6099433c868123061d441d481a527d24f8215ec68127c60af49f5c21904d54756193874a9a071ddc1d383d293a303bc28449938dc21ba42fa85f900f205740fb83428ea30ea403e85f30bf207747508d0300ee1d4436d876d0eee0e9c33c867f0d02264c26f83d3052a03042c580af04d5264e3bb85ae8ea319e433f89930ea2340c75084db13a1445632e86bc9d431b8436d84672229340e37086db23a9274668189bb8b4616945d449938cf219fc2fa804b00a2274427289bb1d42264a3a8c6db0eda1ddc1d383a90cf21a042f985f50bf20f4c9f493e303ba0b04361826b094603bc28480af01161d429f4c5f30bf20c9c1af81dd27d20afc47c8df8a7d319e4340826b055600ec0718df8a7cf08640ee53e38db61b843a693e322bd4f961d38a48a7c701d410f90e727c3320466083e7196d33e66738cf90a62312a9efd0c9204d4f7616086bea7472a5454c86790dc21e1c2f98a910bea2a4c2fb86db276e16b452d9003150a10fc5358a79081e10ac66d5139820a023484350c980ea03c407590469d43167c75049e18e161dd24d7c3670e5a44e40984313808a0c4c6ad495d85e6181e0928d448627011c6c480491b5e4e8c1968d930c0e1c2438789571b72257422e84571b820c4c6d4495d8e1e1c240238d89009236bc9ed8da921923704189c72f13c226bc6c1851d062635124abc1510c1b116c2ad4607808e36241968d93274601246d7901b1a8a181c6dc815108b6156c41787070e8236a418f895d1b81181e80d8d45008e36241968d93274601246d7860d0a3a36a422b86068c1b011c6c4895705e6360c18f86090e0e370439789ae8c0f406c6a293a3009236bc41783fd27b6181c3068dc0a193085486449e18e5e17fc4f053db87fa10824b1c82110a518369d180471b120cb46c9872f135e258c28e82f31b52360c306842092bb360c17985ff12b94f6623e84e0a7474e8c6bf814d008e3624612833506760cb43128132a747011c6c48335065a36841ee8d928c57189c3158748a16335141798d929e2b06d40ec4d2381da40a2511cd231dda091c78a48c981da03d425448c581ca473a1eac6b90d0902e650e80b9278228a42d183d5144e0bf48588a1e87ab49e49e08a290782287438e85a30efe22b43ca920313f222d43cc88af109222c44388833119223149d186630cd21a1c3468a21142e17cc23b90450d421a945118a1907aa4e0421593c50c4212fc229820101aa286c28685350a7215040b982bb07e14f5e23b85870ae9422e375908aa7ab1a0c11d823d1e9d4f4e44d93d19f9e4aae2d292aaa79f16943bd40b981722872900c69b24014f3648f89b727964ea610893a8a50f1c1494353cb8d42193c35e5265837e49929e4c88b278f3f3c910c3c1251141de1f1873491331c941a043fba3ea1dea0d8d2e7143502e691080b90b52169c514869b143102e691080b90b4e2862096c5010d7902e691082fd144e1d4c2c89279119223142d48a290e3a1dec45888af115a20cc43888490f2a480c4fc93a30cca19a4343868d1442285c23b85870a0241dc2538a1b0d42102c2868a23110a10ac44c93810c4212fc29c83fb08a608040d880b7017204b29d1c8ad0f2a49e49d153c58be22262910d3c10b5e11f43528a29143e164446388cb14360f040ce81a51d86320491090e30d0a15ec43c53c38afa286a9e0c6a324f94efe0a68132a77b1bac2b0856d10f20e2a9ddd1cb0e614ee68439000a76f1c148d4508b8af2120c84553b3839e4de29d8c72520014eb644d8fcf078241f29d1c75f0ec222b41ce93a314254e1e39a888b1f9e485a8eecf9d23ba3ef28b5cfcf21bd0f561a4871b0d2a49e41ea866b0d0e1a3c51089f922d628941a68a1305ae1c3c0eb8611062e286c31a838d074628541dd877d11161cc429f8a1ca2d745ac31a938714421c1c1a493b0a2d70d2438d869524f24ecc32a8a210d0e4eb48a2860322d606fc177838d0726284c50a870905b20c5a9dac1f7067d4ece1a483d50d0e288438393b18e4a1d2a9c3c6350c6e28949c38a270d0e0f529c3c349270d0f5638d869524f245ac1c983d5073a285483e90a114264e8c456516ba4f245aa9d7c47d09b54eb645188b112820f5483e53758d160d340e29374a757085c16553a38f2a4e8c93c920313f2287438e82d9216e232c463857b1f9a05948438a1d115e21044588871143615fc2c18a1f142e11dc822869327564de40eb81cf144200bc28891930b4e286437687250e56289451185f10c6e22629d5d2790e121c3c5128a210a7e1cc431b86a114454e8e93c83a3273b480c4fc4ef985fa289a3fdc8590e61196e398865b0c390bf617e85890ee50bf69c48705144a4e743b5838d0e1628843868a1314361b641a693a3142a0e9c51089f9038a1a2c93c88c72756) (ReplayFast.packedGroup 6 0x3e966db8faf096a3e92a56c6a10c5952ae7e79082a06310ac31b9030a62b04dc98a54a99f92214c2a6440389ba431ca3e84030d561382a53c41d28fa0ffc26d531782264c5aa52c4912947020406780a2a94306bc0f4549fa63e02baa4ec45b00fd068e2eb81a2a93711642648436a263135497c454b823644c42a554998ba206929ffc0ef27fd525e22d949582b617542ab512b8106036c8959478a927176c0d1549189920312a47c4692915138e09884e3086152360159308a917056ca1f537f805207dc171937ea913182c330496392c61522a43c15d28c552162318420a907117421d548182ba1d1c234855aa8ff03ac057547d87fa115c20e547b88c2155aa3cc0db091e028aa3bc083014551d6110807ea8e703940d454718caa1afaa37d35702650cce19983390dd951b625884eca8d7116c21b54698116038c057546786560c843765465843640d2a31c22106cd518624984110016028aa2fc08d205d50960829424a8bb005400e807ea8b7004c00d807ea0a7414c091430d820e048a17fc30d05fe1bb2986c7ab2619516624980a2a8af01cc03b855ea8ab0ffc20f5453906e20d43df87ab0232001c0515451824a414e8298106a89f01241fa91da861f08843304301824a0c0418786eca89b0c1c8e1544b827e4c1a81ec3072079024604780910d094c6607c9318a89311940a88556a88f182c20f530988c64c2278ac20f1e294d1601a9344a88b00d40a18451268910be1fa861b085d510e0a89282a883038c814543f807603ac03f44c389861334342543d8d5e1e32443c38f076e221aa1dc6f10ec150e61dd82270ef950de1d49320a86b1004211429989a2135c342428d851a0a64342543381f60bcc08c54318ba2068a304c609063d50be3f381eca85b00b40ee542b8286146ca14c11b22621522a13c10f026550960ab8122a847135421b501980ee40620e4c1fb035e0722a10c4ad0a11507e22b84d523d9408e07a9022a83b00e42268fc8a8370c3c9d1541984d209bc07680aea82714c46264cb986ba4e8a642c093210d30b63409412985330a46428cb905ea30b2a0bc0d1183950567e7877ea82709bc975826ca8230d7491b540f984e050c63c516185e2050408c4c8399064584649540d85ea4afaa05c147027e30ca963c0e3258d502601f803b04dd501e04180a0a80b501465c83e5194950161f183e7194d4bae2f985f925d54ca607080d31839052e0a59328a807054c0d54c29a80630bc1778c28a8070bc41798c86a80331b463783e118d503f636d80fd0edd4ffe25180aea7fb0e241e94c83840e080464147d9835e1f629fdc15506614fe606b80df180d4fd63d0879d0f5a4c363de930ca7e7297c31b8a5ca7db008c09153eb864e0ab29f3c30b246d4f8e04580c6a5c303ec89951af80ea01cc1b34b8380f601f41b340fd81fa1b6c9c44b81829a0682094c15302512dfe5c18b810c6e2dfa093c105024d264e22f83f88f2317cc2fa82210cc201ec1b340fd8f2203f48d78992a46f17cc2fc93e6a35f17cc2fa90c9952618dc5484993932634123fcd0130ff1264e3c880fd0e5a0ea433c867f0be617d49fa866100f6119c23183670d86099425490c913262cb2864ccf519be123c6064cdd869a4b8484e4bc1804602ba3c8c0fd0e5a17cc2fa87911782119466e92370cc1340e2ff8c7299bb1e445e0846501fa1cb41d485f30bf2157c956807902ba07749f785f3198230e464a93f305e628da647c049008a310a5e0c79101fa1cb41d48bc100f601f4233836722212f0607e8bc10a8a33f25e0c3a901fa2f049fa8679058e1afa5e0c5f70be6108439685f50bf207743308bc119ba323c67d85ff14f52f062fa85f30e5a19842a18d05177f17cc2fa8bc10c6e2efa3c8c0fd0e5a0ea42f985f50f22340c9f690c921ce06ac03d80790cc244466828cfd0e5e33024c9c34d19811e4607e872d27ee19e42f985f50d7a1b0c16384690cc11d462f985f90436077230cc689081e46ba2feccdf0a3a33f22f6cc730a3a31e2243c4cb25f10af616486c281fb4fe49f782bd074e0ea407e43f98be617dc21043e98bea17dc21d419f81de1b0a07ec38d01fa197432f85ed0bfa0acc13282c905821aec1fc85f90bea07dc37086db033e1d442438905120e18641f447518dc21b6c46788d30c32079a0cfc6e10db6231c465819f0c3337e484c89930e99121e167863504520edc34c836d090e404c408861925ea18ee1a483ea8c331b8433f86db009a4264865807f0952237a1fcc5f90bea07dc37086db11b6235c1fc807e8bfb17cc2fc865f03ba197433c86810d8609ac01d84a301de02bc3a8801b0bf917b632f865d0cf217cc47f89010bda1b0c82380ef0ea217f66fc93e08bdb17cc48085f511fe1b842fc86db05920b0403f81f707f342641b092f481fb0e3437086790d0217b42f985f50db61d2c3a486bd0d7e0d2468193f102ba1194159826505920b040cf81e707d20fe49f580fd11fe44421fcc8db11ae4f8a07ec3b701f90fa6482890700fd079e46788d300fd067e46388cb00fd03f638082cf0c7618e43ab82290d32221c404880720261fcc3fe881105020a0c17c82f707d2011c0f38619006a04fc2fe819f110a21543ce80fd07f2021c3c853f9a7de0af42f98a9d0be617d49f993f50cc201dc03d846908ce06ac9fbccfd19ea)) (q (ReplayFast.packedGroup 6 0x56be07d8118ab0317c4ac0552785c2549aad6c47d0b4e15d2ad5c239046a00baad4d31702d1564623b9590ab4f0edc1148370ab4b21c49e255a38d161802ad0c5f10d2e2152836c6f520d9567e1da9532aaa71bd4aa952438a1a490aacec6b308fa1a12acdc7190e6556660fa833eab2f4c8c55355958e5607d41a155938816045c293559189e6169cac7c6b309b541b638c906cab1b1fb412855818e3e2212a8ec1e306920cfa6f1c2db2a39145e37a85169bc3118420e4ddf9bc2377c6f1551d845e5472a86c68304dd0ffe11683ff045a17cc91481d72a190ffe2f9922907fe5602ac5c5a92b0d562601f803b04e1561e35883d11f8555fe3e7957f0c2156161c88a0eab07009c0158168a48b1c6492244fd89fa1082ac0d229248255fe231841caafb11cc25552578e1e495aabdc3a31fd555e68d79036aaef01e403982caaaeb11b424b55738d222152ab8c21d05953cee710818d1af1386e6b88e1b031a3ae26f0cde30a36147c79d4d979b2e38fc0bd8d4e9b2f05dc0b98d969bbf377c28c8de0aadf08c416c83a3071148461d19210aadb05ec6a5508ba7aa422c1c4556b8dc615e2ab4c091015d5066a0c808d04dd559e3d2886287ff0ffc342556581da02caab1c67b094d55861ff8422aabf1c8c317555d83a600ba7f5c3cb1fd5556e51f839b14215566235868480bf017c40d84ecaaaf01dcaaac07b0341554e38c853f0e6955460ab8124aa9f084c0fb554d81de52c27a2c14b06353cf607881a09bc73d146f1851d1e7942f685e86830ae9552e37583770aed552615490db0561551e01380c4aa8b07cc15555438ab605440ae833ca12b42540fb55419fee19f47e1553fa7aa422c1c5553d85be4a2c0b385111fda07cc017553b8782168c85f55398d4a11cc7be84db28824f6c254553788e63df4a2084aa90d31a843608869229d4dee36c937aaa2707d4a898347067e00aca9ac14f026554ce0fa872b26460cfca98c63506921ccaa97c23720b154b66c983291ab554ae31a81bf2a4954a623b90e2aa4f08d40f981bca3d3250444d90131f9e1be434391e906e21b44338907caa4b1a1c37c8602aa4711dc2ba52dd88fa438a13fc7150de2204c40887951f9e4b743b041ed850609fc34c81ecaa4314442408570aa3f11dc822551d839e06f24d5c5f51356421aa8dc6a50b4e13828bbc23104d11fe61c781c5072a1fe48bb551987360ad41129174aa2f0e6c5015507913619c4a83551584623fdaa89c1a72646117421b485f88fa217aa5dc69d0b4a02eca5d8782a95f1d3c2ef86c4a3eb47d483e51258a0a44929c5d36b21ca49b21cac2cf072a4e2a30bc1fb0c2d4c6609b9318a6c719749b14fdb8eaa3f6a4b1c44d12c5152e0a1854aa89f110ca27430182aa0c029bac70126e909762f9825ca43715fc90d440580a210128a5c38f2295029e22580a6a4471bec9115439872250e29bfcfd526fd4e0638a94ae8d9b1a6c9c0466d8cda1b32a76c45529d9408e22f9022a22701348895433828250ca217c44f085d52de24094b6a81b07eca065511827e046a9afc15326bd4d0e110934283d708040f552fd88c64bf28e2c717238948d62cd92349047086c411550f89964692a78c21b29e1131e22e84c6a6430e94990531184364c42a24c5d328914afe0fd92bea67f055499f532786ba4c9a9e2c69727894c1622c9304817b033c05e52bd842e4af28d3c5a7234d222638d888890ff084443f4865807a219250ac0b9142953de07194f6a883022ca2054e182a60cc2189c04306254f6e22b93daa7c7038c9f147f58e4e1fd2914c70f245147b622b91eca09b00fc8264fdb8be23f6c84e42dd85ba53828bbc6f722ed543692e849d04d550a60a19428a2970edc8a58886aa17078c19f525f8582497aa84c7212189541e809836caa0b0f3445447898e521e22a81c6630cd64bc2a80c4a30d8553fe05d869f079216943c188b10fe620cc1438675097d53f6234855ea20b087488240b1883e009c058541b82aa506aa6bc5bd29ad53ee3088420a9f303bc059548988b2131421e482388c65222053c0db091e105c41180a6a837506c18654f781164be435980c2a9eb46d435991cea49b076492681daa33b1c1c30842a384720a8c8ce54f381d2132c8da52e388c64b8aa78c60b03b94b3e07d8143259d53be0a487a0a9db0524397854e800b00e440f87a1000a1042a75c0ed296153a607391cea9cf1eaca51544781de128c981530d8042108202dc21b0c16016c120844183b600b4984405b8f56086c305805b00b2110498680a705d212140ee802d288d539633e8268a9c70ffc20e5023808203bc250807f0042107a311c21f2045026e04d80990d09131e31184c70871538616d802ea9bf132c0748508a9bb1a942398684a9b73d3ca6cc165005d444e0a69112a9af112c28c848d12c7258c20854d588e63df4a69c28d29a3039c82b52238b06488aa67c46d0929533638291e2a9971b74371874ca993116421c42af82a60682153c2af0cfa0a9aa63c8b50f0153162d785749bb3168405d8d591b6e14c46d64dd79bb214646eb54c39146451430254bba976064aa60c0e5236952fe0a694bda84e4a0c2bb54bb8faa22caa5cc15302460cc40848576a96f009c015851102d215daa5ac6df068152ce07594b1811a40a2a57c6f107f53ebe53c858314b5) (q (ReplayFast.packedGroup 6 0x2d6a57cc72d15f22c462aa961515a52be67be8af92bd61a8c3c74af98e5a1554b0a8b0895d716b4a1e41ed95f207b41dc961683db2be40f692df0dea1cb45b28b111676160c8d588a11136229c42090130f322c9cb0585552b6a2adc59a8ba915d614fc85681711ed92cee5b48add162a57ac59d4b6595f24b7c1e98f5896230b5c96f872d16ca15545888b5bac2a2d6a588c72d0aaa3df45888ad30a7e163c7b54b1197521cb42aa86f516225854b1a4b11844e1d5c45188a11136229c42090130f321b4c913836d02c21b54588955307d60ad45844b1190761fb434883491ea63e9c36e870f0af22c44235847d17613e9e37a8317063206fc08b824f0a460ad4b094ba98e5a155437a85ad1ede14fc5d48bd69ea70d2420786f5105220ec92c913b037e1cbc18a81170a512ec67d38bb097532b4c1138ba896cb4b7c39685830aaa58545eb4af983da1bd457c8f530b0646ac450884116ca0ee4aff4b6596ca0ee45b5536f8e5a1554b0a8bd896cb0b5c1da87292b0e16442d6951307722d945ad87170a1a4dba7a9c3b916d12be60f692df15f2160c7be8b978b1e3dc257cc72d17d60f442aa95fd17ad07b696f8f7d0dea2d245cb8b951582089c90188a31136229c3f990130f323d4c57c83b72b1a0ad4ad390d106da020c1f580d705a20d4c05187ad02da1f940f64f539efa1cb41e88555171214fc1dc8f52ac5f0efcaf851d1856a227c8e8824e9fb71a547ed527fac5e281a59cc2b524fd1e3e81296390ede3d7c386840f1671071e16982d10f1e1f5c0e355c18722089c34e889f056a50e41a487e92b820c5aaf5c34d2bd558e69ca84252c6f117c35e561b8a7e3eea6fecdfd1f7614747cd52dfac364b7ab02d605152d58be1cf8a968daf1d5436b562b8e2a28d41a6962aac23109c0d35415a82a222a441c7571fe2220aaf8c69d20f956ae86c95ab0aed42a6395914e9efb3df4b178a850e2a0f042d195f10efd02ae27a80ab2bf13df6b088f7d078258ba7bed0a90e5a15547be96372c720694542853f1dae39c4a9d95f1915e2104af89552ac731cb42aa8bd917d62cf429f834d073a3e047a38f6f235e409c19483751cb33b5c72c816b1d1d58de7be872d0aaa58bc0d28a850a7e3b5c738953b0a7e1bd445788ad10821e54aa9920307c6281c1d18f6ea9ab16bc4dd8fbc9efb42a439685552c5e3df41e996071f013df685496372c724a242c886b329aa3df466c5639a15258dc4568795115e210435986f509ea334435e82c10c6a41b4b1a56378e5a15542d789bb2c0e3ef2b1acbd724062b4ab19c2df079642e48919086ac630e4c8f4562fa1522a62b16c6a7207558ae05c8a072c530e6c44f451787761c543aa85168ce7201c33946d78cda1b5c44290ed0ce722bc9d34517869a0b3c1c796290a2e19b6339866cac530e3c1a683bb100e2054457928d07da05c494456279b3205ec75d50b98d4e42e2b12cf6f1ebe14746f756238d1e0e7c8fa525d8d4e4972b10cedb1e920f9c797561f87760edc58b561d84220b2aa6ad4d519a13df666882951ef9586e1c9839115b91ac635890b8ac33059c0b29086964f2c9c55d5617877a2bc2b0ac53f1edd43f62d690fcac2714fc58456118e1a46a2b07c4ff084158361c78a34ac17569c9468aeaac1342ac1f650a98e5a1a8c2aa8a850a7e33f481c90970e5243142d68a1f14d602ec9098db897532b4c5d490a92405581e29f8a84ac0b0e7451a56039ee636640c68e40815313d405455d1aba20e2ab00c6f5146a2a141a6850d0e32554cb00888ca1d7143438c936e97532ea456990eb16110de61bc8684aa6f13d4a9b56019fe21d5c1c782cf0772220e3698882ab6f192c36055b5869a49b4aa98b08956f2b4cadb8ab6964f2bc459382b52b6957fe5ad95b7164d57f629f8f52a6df2104424853f26dd57ee1dc8370ab57144428995ab0d0950860388041007601aca1092b2a6df4dbcaa955f989ea55f29b7c34926de14da75fcd9d1c8a05cc75f55f789ea11cc25455f3825657caafac45f08493c8e2e08f22abe70d2482a55df8a7e577aaf8c34d146957be16f83cd074e0e0aaf6c391140d57ae15a914aabd30f3c7f455e781fa4972af2c46108494cb61db838f069a4cb4443557f91261cc2aaec041007e18528e3d55d2afd2e0e5c191c6abbf10ac29a52458a1a4912156c22d055a552497c95deabc755240f9908cabc308dc35382c1230645bc1e5928b0552059c0b281f3210e423492e55df836a09aaaeec5010b0e576e23b84aaabb3160c532558d8d1e480c15a82252b1a228aaebc7310a321802aeac64b2645571e29f906d2b8e1482ac9c1d70f9e564c92b40a988e61a9426d8f7d27b602a425440aba882137a054c0a90156030aae9c7bf106d402ea3e900a89fb12ac27e84aca64f0f2c993928aaba308c41d9462d8d5618b2ae7c2dd0dd91b4e33986d306d9573623e8574ab9704ac0f18346a64f05940b3872505be448c8b1870906ba4db499390872002052c288831b036a00ba1c3c38b070e0b641d953b982ca15b49dc55c9881e533aae3c6350816402aae2c7230c590a1602380430509570e2368854ab8306fc12755bf8c6a4c8aadec161244d56ee02780510c6556e603e81f6ab6f0d34aa955b5869a56d291dc3bd247556d61de83eaab6706d40fb55b18b0629020cac1610329) (ReplayFast.packedGroup 6 0x41d4b1756979f9e58bab4ac3c114a51f660fd87d8ad270994a7554d181ce534435280c8ad231c143b6568f9e5a377428e8f1c8243054c0904f3987be3ce2b46c7c102395826b048940ad1711cc27a84a6ad13008c0398124ad0f13d435286bca44b08dc9125685aa4a44fc90a558d8d4e08b4160958d05555a0e07c9344a0170b1c805558587265612a8dc4f92a3558d638e9634a8431224a1052918dfe4a42310c71b0c412f5637d8bd4a2771bfc89d52738d1649ca9a1c04b268526be09e89aea6fb1bcc9be42eb8dee0baa42cc85923895a0609f9344acff16a42c4876d21821b6433d9398a1f343e49cc43ff8d4e0b041ff42ad85820ab2b3ec67b0ae159ee36c90c4a70708a49c156798a0212ac257933308ea5214096567788ee162c86056758a021b0ab39ca2d0b0628f2b38ca8d0b062962b37c5a9232559b6332936aacd71c348f153cf907621049e75661acc24852a67c40f299d59a62cd8a74accf192c3094df38a3237cab32c0730a11598631b9660a99f13a4a6756638bde08a434f8689246a19de2368676acc3472c8a1565f833a3b5ab2ec22906d9596e1c98aacacb30e3c17b5657871e28f220fc3fd083d59567a48f430b823ac29eec6a727b9594e35284deaca3139c360503b8bea1ab481d564f8c6e590aadbc6a12b6d5936346868714b9592e8fe85c4a1471a9485155c38d1a570ab23c5ef0d12591ab24c47d0b4e15e2b23c7570d3a08a442a55c7ab8e201ab22c8410ce518c63508630ac871bcc3448602a3f339c48fc5641845a1a9c16082a89fc316647f0563f86d20eaab1ec5732c771b743b656358d36167c3c156178d3a585ab15c22d055558a633d86beac37095434256178d362c0ab0ac5010d89582e23c960b005d584e05d85a51b3d582e20c84a6a79f1bd49e756078b161dcab00c23105952b763878adcabff540c8fa55fd822e0c52ab3d13b0a1a559aaf7c2292bd557b635995e6a18343043b654e5803a5392ab5c5ad08fa55ac87e49d188ce2742af5c36d21ca1d9a8e8c6a123a1571e3fe82f6ab831a847aa5421808200ecafb9420a9cb019409253f1843a413a40cc2d9063a04149bc46318c9618c2008c8190021402e10c94e527e118c68058630ab6b46ac83a9082ab1b51a413555738452471aaa0c47d24b954e61169376a9ab089c1cc8f5321ca0db2a3fc757044e11b4ab951bf8dea46faa1ec4f52a7118b6395862ca79f1434ae353a7811a51fa9bac3c707294dbe350872b1ea947ae2d191eaa5e342541a15295878a1a7411492f0a4eb026c0b452598db20d0a91ccf571d6605ec6ca51f7a9a2137a8e8c64b0d7d471e34f846d10ed43ae33e826ca15b3f3c80993a69f5f07ccaa44fa78d364f3a7bec6371111188634a862092b30e64113868f12b13d5638c853f0a1a2124420853523ee41b21e1c3c30176366a7a9c3992591313e167923926d52ec61e1938a9713039406241ed9ea62e245d881ed074e08c47be86f505be3fac1c49419037e2a1438c902514b62a6450f8a912c5e313c9484f5383da2ec4af78b88976329245d8960097ab160c8d547d185c21f425cbcb9714912f4e1dd8fee976307b45c48ba98e1a0ea43b74b899efa2e225cbc393152d1cbe7b78f750e5e3cda5b2c0e9239d2c9e3448f528c8f1a0c2408483281200ba0f6ca070c8e1cb42aa81ed164e0eac54c8a852c562d9429f82370be65674a6a46478e5207b4593864707552d9638a962b146a2a449ba86370c6a2d925cad4f92aca1b0a593cf7d03da2c9c1d28b898e5a15542c78a97150a3ebcb0d4b65a6462a4a593cb271492281c39685550eee0f040d28a8516ca14fc67e8f811dae53541e9959d053a05b46dc4b5b96b6296a5b2d22721da22d454285a325112d6e2078a90964f2a6439681ed076215545ad96070e5233f4593856121892d6e0f683b1166b1c343b64b2d8a7e168c7de4b11869a1c54b144b098d222cea57cc041007a377a56ed55d238d2b4e41d88a123552ade22f84da8f1f3ebc54b41ed83da1e3c55b8a071fd61bd41cd8a85146a287c47c88fb0a1a14fc38c870d15822a643b8869d077e15ec83e88af1076210429192752aa52b0616f90b7252a0f3439493b92a812ade50381ed27822a641e081ed05be1e3c9e08a990e2a3fac55b86912c561c3450f8a850b4608948e8877f1f9e1fa255bc72d0aaa3df4b0a8b888f1f2adc93f878e956f07b47f58f7d0dea2b0456e8aaf0b0646ac44d8fcf156e2b7c38a962e956f1bd47be8ac115ba160c8d588a1108207b41e687292a822b4c55b859121d51e3e0f68feb0dea1cb43c787150aaa3dbc29f8bd716120efc34e96228f1f3df40f6936f1fd60f343c783bd143d1e3e0d2858f1eaa3acc7d78e7083db2924af6872d162207b428b872d0aaa1e3cb0a8b348f1f1e3c0f68af9165a1a4438a870d05ae570450f478f83da2be459685171efa1e3a5a4c03f007a0c72596c5171efa499c596478f8d4e1e3a59dc69b08da4bca593c70d26252be696f8af91efa2d245b48583172d2be60f68f7d0dea2be45608add0b0646ac44d8fcf2a762b4a57cc1ed25be1ddc1dd8f5907a61bd47be83bb0e5a2be434885551ede14fc5eb9635213e228c5ea91452646575431a913b17a52be65ca920311363f3ca9d8b8883db07b454c8af92bda292257ccf7d212e296c3968af90aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x19c496c40a9ad760e4c05486630d0e1c2437786dd0db62c4c4ab8be917960eec84f91e917ce058499186351fde2e4c23b962d201215e456d857b0b225354368925092af5aec1c986630d0e1c2437786df0dba2d7c1dd909f23d225040b088a31136229c4158fcf0f322d9c5ba85790ae615ec5ab82b307de0fac0cb83491546069c99195950d76255c2f44b578d4e2d5c53f4b758b22169c85f90b317592d9e7e786dd16320e4c1dd86db16ce1b7458c86ef04461a0c40185790d36169c5ba4b67ab3a5a945ba4b5f8e1202a45554b138152198cb5d86870e121bbc5898b5f076e0eec5914b5f96be1c245124b5fad76198c1c989411136404c05486870ea617bc38486ef0dba08a496895a702c22c645ce91c72c922eea589c39317d2587c9688b128a73572c29c40a991561c2454a8709015229fa5abc46b0d0e103c7f7849515ab18d4b2840a981525aec1c986631282067445287970afe4a4c4eac70915151ac605d8d788153198cb5d86870e121ac44ea80a916ae15fc9b388a50f2e2b52054c8ab0cc65aec343870f0e121c3436e86d916be2bacb5585ad079e02a25afcba50afe4d9c0ce88a50f2e4a4c5d649d591561a8c384870d0dba1b644ea89d317662d9c57596ab0b5a11f4b6085788d6322ac38486b115292c36ab783a328311ac6acf86632d761c242bf9215114a1e5c3588ad5833a4a4c5af46b18cc65aec343857f242a228c41594cf114a1e5c44d87d30e121ac42bf859b033a4a4c1de80bb16ba064c0b0956f15a91ac6b5d86630afe485445287970e121ac40ce929317191ac6b5d86630afe485445287970e12067494986db08ee1ac458640a98152163a1e1c3c3254a3af2054c0a92879202e3cb880aad93198436256c78a1a5b1a3efc8b124d5185e3f387df0c2d5b1e29e8520a4df1d5434d846d10aa2024458926f06d95afe3848aa2ad771c243868aa8abd31c24538559f8e1229fa940c58314c141de2c796aa9fdf160c89d913f0ecd2d760ce92808cc71c3c331870915392d461c995a721ca50ea580c1612011198e387866314f522764508841114621c438b86ef0dbe1b6430f951d0e65216e35390388cc75afc580885b03da22749b3866325ce167438a85450dde48243bd88af108241da44ec6ef16021c54b5f885b03da151445088410e6a226c7e7859d0e2a48241ee877e90b7216c44d8fcf16a22c0438a870f2c5e288242dc85b0e1e5afc3778fee90b75afc5ea870f14ba227442d86db0d42547a44ec70f2d7e2c045a88bd514ba1b748c985a71496161c804859108ee52dc27e808d02d2042c5ea87150dbe1b645108a6d150e0f2405d889d1122554c0f196ba96a35afc42d870f0d5a2d445ae8bd50dde1b6c7f7951f14b93fbe9018a08913b1b744458fcf0efe29742c8919286130f2c7f5830911392d765a88b010e2a216c37786df114221041e5953296a3216c58087150dde1b7cb63859116a2228444d88411f9e567c3bf4b5196025b1c42d86ad0e1e1b647f785a716ba57a45a84fefad7e2c045ea96c70b221c3c37786dd07760e4c3b18fef0af605848048a5cad8f1b74387885b2d8e464cb5f8bd50e1e2972b63d3230c6a2284420906d150d57a6841859f1eaa22baaefc4770af148660ce839324315666254858e9fd30dfc8719419039e423244ec6df0db2566242dc85b2d7e1c3c36e889d03da2c0438a962f115e22b4424879517aa3fa454d4b018e1e2c04550489d96022272a85c049008e188294cc2b320e13fa638b8a5d23262a1c2c885a70a1a14fc29a842b14d93d4e8e58bd4960322ac0f687090aaa06740f6854515f7069476b48ab8db24e9242dc85b0e1e288242dd0972bd2216c0f68afb16025afc38786dd07960ed45258a9b213a22b47f8879517aa22ac52e81611633161c8044b0b84fe0fb2580cafb2d7e1c3c36f83c11616292c9088fe9071a2c6444d8fcf16012c669648a0896175afc3878b01115a1e547a98bd50db62974b168a089603427454d4afb8e1e216c0f68b190e1e5afc57d853f16152bee36e92990b22464c57d8bd51142210445188710b061bbc34690a1076a1c5436f86d90e6a0d242d28b0109f211f435284db084e542c31052998e2a437c45788ad10921e545ea8afb2326169c5858b010a1a577a42dc85b113b227494c95e98e1e2a8294cd6bf0a8a1c5c2bf8af38b3a487a42dc85b113b1c3c54d485b8a8a5afc38786d90e2e57a442d878b113a165c585485b8a8a15fc3778591113a216c1a487352532225244ec57f079a2bcc1c9819d113a4b9a42dc5910afe1b7c36c834102562c2c0ce885aabd31514b5f857f2b0e1644af496c5a5322292af4d6bf0e1e1bbc36f8763071a0e4caf48a4aad874a9476b56c1aa52163a8fcc3cb078247e2af9c6ef0db2212442085372be61cd2b5ed6bd2c5d5afe386870f153d5af67f995a6ad770d241a156b78e0e5adab5cc6550d89090e1218496a3cf13a423691e6ad6f1a8c39090f0ad6b16248eb56b38e0a4e2290fc19d0782487a904c57f0df6151438a9208ad63116c21d42a983e608d415452938b2e4a4ab57c72921f95ab62cb921aad5711f42d68570ad530414b53c09302d143c632a947122fe183c35e90f10e955a962d290b2a8eb119ca3a56a39b7e05cc72f56a1869a1bdc399569f8e2a1deab4ec2352b395a6e83a8bd4ad33) (ReplayFast.packedGroup 6 0x14fc577c40f17aa47c4911465b8c6e196a56bc1e3253122761da889c956344fc5ea4a6f8af64852184ca6f061229e2537c59d03290c2655883090cc629bc05487150dba3ff42bd921511363f3cb178a1a86130c24558c1950b4a299a184ca6f0782198c36e964906120584b18430994de0f043318687032a1bbc36e8ffd0af6428453e83090b462d52537c1950e1a168c5e249d58d4a136a4e3c1f52c81243638a839312191f562be8a628c5f15140f64195832a2752214c53f0a1a40c20cac8af10820654054862f0e1a1b642148aa50d422d82214c0a90cc61c3431b906d15190a1e34387150c6e437c45888af115a451442087950457575c90a41958c5e065405486630d0e1c54377863721be10a445888af076a451442095d724a106561e086dd0152065431781ed050e08ac52686630d0e1c5437786db24a21dfc2bd8583115e22b47fe8a5f10821e545378b1908ee250454481612172554c05c83e3297510a686f8b8d115d0a1e05486630d0e08ac31787150dde0a1c18493230c6a0dbc928877f116222bc8a288412bad0dbe3bb9694850f02a4331862f0e1a1bbc143836f085202e43438715077e59c49284429815208ac31787150db22854b178371ab8222ba1b7c287015208ac0ca862f03da1c5437786dd16320dbc1b888af2c5e28521b8c0a90c5e1b64ae0436f8e2a285447988f70d3a0efcb118a050d4254a49084287815208ac31787150eee0f4c14383c10efe22bc3ea8aee850f1ddc1e980a9045618bc38a962f115e1f54523422b81521c543318ab1121a02a438a862f0dba1c340ca81ed16ce21243bb836906e20f4c11581a7084e47644148663264618d489d83bb251222b47f88b8f20762c64ade8ad684571ddc1b4837107a60a1c054862f032a07b45588b6710821c54331863720e63df48e281ff0d2a18748368829237e542c1dd877f115a3fc42138663015218dc38682e90dde1b745c789c7163256440b08baf2bf6489c1b784290cd608ac0e3860286e31c34054862f16ce1c541b887d517ba2e3642090730152198c36f86d91efa54748e2437181521c5438683bb171a1e0c4568ff10dba065431781ed15622d9c420866317261f545cc866b0d120dc40b08b1914c52e6605486dd0e1a198c0ca862f03da2ac41dd8b9d02c259245cc4b9da0222c3a5ccc16114e617bc58c8a2714c608a49374b9381521c5437786df2a652e360548b6710821a5405487150e1a1bbc36f8b8d2a662a925c6c69d144d2d9e1dd88af25112b8e23e951a95b711b4b234ab187260eec3868663015218bc56d86d925120e44457884115c62ac41f0955315ad2b8e8368ad695631c5431a863715c6453c99181e3156208a482d4adb87260e3405486630e1a1b6c1dd9289116221c456d82c1045a1a9c13693550556078c0fa8f7d15492b6e054870d07260eec94488af06d218bc38a877707a62a343eac7d5015121a627c88688fab14fc28695f28c5f02a438a86630c5e1f54486862f07261f563ea8a44921b250444d8fcf12191f563868a81171a065433180a913aa22b43ca8941071a22c48a2857b0dde1f5424288eb11de480c7e68a0324222b6c7f486a1037e593c53e47d58782295c2bd80a90e2a1dfc45788410dba40240b084770cc602a44a087150dde1b6c53c8ffd2406299c501925d208a02e435094bb14fa0f8c8e2419581521c5433186ef0db606545b38b930af62e642c083c10efe22b445987950faa25041c688eb11de295c0ce92031f9a11dc50181612172217c0c980b90176299a5cccb670c5d2e4e0ca85b10e1a2e348fc870d01522d9c5c68b05033a49ac459879723fe2f125c6c0a90e2a198c377868716eb0f049284b6781521c542a2921f015215142bf85b10e121c3473881a516bf155476b41958cc627540ca8b5f115a1e544a0839314892d7e0ca862f8e1a2a020cac9d5115a1e5445786630c720654054866310821c548a186370c6a1c341439323144d0a1e3868aa4832b1b6438680a913aa22bc33188ad0f2a18e438a88410a8a450c31a863716be0f1c3778735069222cc3ea88b110661fcc2d887770dbe1a741148b67096202ec91a828703c62dd43178b99243e0d0c23b819496eb12c41a480a90b621c543bb86df0db219ec90f8343032b15ec095819529892d9e33180a913aa22bc4208715228618dc45687950c721c345b386a10d4a2eda5b3c0a90cc6275445788410e2a450c31b88ad0f2a18e43868aa50db21c3405489d5115e198c45687950c722d867aa8a8c96bf29343508f5516c1275691080a8921b0eec3bf40a9ad7602a45af8663121a250444d8fcf13aa1c742ca921692af0eec4ab4b578b3a49aa589c71d15152436b5d839f121a5aec0548b5f0cc61a1c38486db141a29fc42f936727a629c2586d0750f01243638496bb0ceb0e4c52746398d0e4d9a121c5790ba215da0cdc675048506669408a7e815302a43848a4f16be0664b5d870914fe160cb5d8663242a226c7e787092a762a2a0ccc70914c21b74b5d8b5f0cc62c344568795242a15ec804816112821bbc90188b1228a1b6c23b90b90d0e1c2417480b9152a24244868a8b141a3ff41df85010e3a168ca8f84a72bd21a8420580bb29765afc302860107ca066c0cc86390fb23f4a586c6dd2d762d7c3848a9523260f045ba4adb84622c324abc7810efe)) (q (ReplayFast.packedGroup 6 0x3d6e22d846509b538d6352847d23ee1b026f4c64f2b8936de01f94649b3708948744be98e0a4ec25f3c70727612f8e843808f0dda14449d9802e97c30a3482b4bdd879252ea5e5c52d0a62397a5e2c05129392ef611e908497770f1c9374bb7833a3b525d9d1af204d2ebe0a79282975b3d746f5851d1ed51e6e443879b2a31200e34e8802974b05b46cf46af8d5e1392444d09d21122222339c7fd0ce52e7622c843a97370b3c37e95ea97331c742d1878297271b2c3b047f58e3e1fd25c8c08f0cfe120cae74b8f8a1a1c7436b4b8d8bde1a1c8488940970b17d42f9866096fb089c1cc83bb1007200c5be86cb25dd2df683e86c710052de6167926d072e1bf4ae34b778436076a5b9c2e504760e2a44ac0910159210e34e90d10786204436393708ff739040b98d988feb1a5c83747d3874655bc16c925727f6435a387c08d005d1c361e385a50f051c2636a86cf0d920e4c331c3bb2a0657fca838760892b18bc5f4853d17c110a6b2d8a528613023c01f803d063502a6872965c811f1c2404786d921fa125405487f50e1e14fc38c86630e1a1bbc18487d315de2dcc21488948fa72edc5bb86370ff646fa184c0a90fea1c3c29f8719011e198c36c86a906124e940f6857d1085125605487f5011e1b74b3781ed0e1e14fc3318597092a023c38686d921fa29ca384c66301521fd4387853f0e121bbc3e981ed15de196c04786dd2cde0c2452f47d38a7e164c24a47098fa61c2257dcde90a3e3d6a384c70d1ce21c3c05487f50e12155429f8afa96971a5c8184b479b2638d40b98eb08fb3011c3ec470f81521fd438788958fa607b2387c7f5011e02a4384870d0db216c42a288950aaa1c3c5a58b0f15d606741de8baf1d7a02ec9528b469697023c36c86a30f1a164405487f50a8a198c24ac57f09292d1e6cd92331ae5225644a866301521fd431c8545114a1e5c2bf819d0b921644b3d808e96031a8c35e4895811e0f4444a84b101521fd42a285b10e121c342aa8b0f033a02ecb618db9246635fa44ac08f0e1a1b6487e8bae8feb22543fa87d30e1229be2aa81a52cbd225605487f510bb150c53b48578c6e4f123faca790fa722ac047470fa12e023a33bc5ef0d1219dc8aa465b8e3210ac34b865a8d330dfc9ea43c3a40642ac868408f811e2d1a115c7192241065634c861c83271d5cab9408f8e1e198c3fa8ab10cc61fd4343808f0e1e065405486ef07862e6c38b842903da064c431888b113608aa214c7170afe59820c9c8570152065404783c31736198c3fa870f0dba2e4483693c5111a2de43ca8a6f1ff9023e0ca870d155a02a4214840b16c218bc0f6866303261a0c38781950dde1a1c5c2857f26ce22943cb808f09ce13d442e44298e1e02a433186ef085207b43fa868725b64d9a214c1930d0619f438781950152198c38686ef0a02161c255842917c659d4836825911262ba48a295a288531c3c0ca80a90cc61bbc5be408f894e023c254419396961b6ca6e870f032a02a4331870d0dde1b7481c86930d421a9c21481ed0c5e2e145de8bef164a166c38b80bb0e62222c44a87d30f2e06741de85c9032615ec5804b858c5e07b434393670afe228c450914510762104a9291430e7206fc36783492bfa148a214c70f032a02a4331870d0dde1b748c98b610b22102c2148b7d8d0e18048a2889320da2a3a214cbbd17de10a45f14b4b8fea0e3438786630dde1a1c4a088a3228a18042058b4b16c314045a8c4770b0e129a5a5c6630e1e0e344a088a50f2e228442086db29ba065405481ed0c5e15fc8a1871720721a845dc859b2375023e33e808f015a5402558cab122751c3e33180a90c6e06545538b470fea1c3c1e1866301522d540ca8a8e968f06545414b458d7a1afc07a850895ef3c742ff8ee88e1f02a433181950c6e2a9c36c86350e1e52b256ac71923b11c3e38793db08ee18d436c86a1229e18a456a86c1095207d446482592c392b563fa819509ce140427a8a830cc61a1c0ca80a903da18bc2bf9367114a1e5c42ed6690b89210e2cb88428feb06543868aac8cdf472ca1d43c3832a2994184c6d90d5202a4184866f06122df435486d927310c263fa8af706122d1405483c30cc61a1c35486ef16f61c642a183b9033a0e4ca1d87951026217444683ef0b961cc41598ad495ef165c5bd47f581520f0c331868706121b743fa85910b36165cac38a5508fa2d1c57b857902c22d423fac3c30afe02a42a28663092b5b1431c43c381521c2438686dd0db22e1424a81ed0c5e0f0c1e88afd033a1fd45a585ad0aaa2ddc76b80bb254a36e25a5cafd20ee2ddc05d8b4b28ae48cc0648d7c96973b549528db68feb165c5c743c38e1a02a45c286d906122d2c24a862f03da1c2436f8aeb16ee1554a8983b9033a0f0c57e44958d524e62184c1950e1a0c245cf86a924f90c260ca8309092a1aa40ca849501521b6452b857f0cdf4e640f64495abb22e1a184c19514ca0f3452b80a90cc61b643fa85910d5248544508f5514b1065624a80a9032a164436e83090b3a07b48c985478b46296224ac0a916c2198c3438309032a16742d285a30e2a1bbc207858317aa228c450889b228a20ac41d88411f9e44ec94886410c8600dc2a383c120fa19bc24b849501b623d488745478a8e1cd40a0852896cf169452a4b618e1a06542d18a8c96ab) (q (ReplayFast.packedGroup 6 0x197460b910b038a25a24a5c1d506ba27a433c867f0bea305c35d804b00a225a44f8894d12f2137c443899b13965694404466f861e07541ae868128220f848b285ed83aa0d744f48933075a2ba460b8523956a33321f0c3490d020f84291826b075a2ba455a8cce8a4717cc16282c915662ba455c8abd076e48d45bc43e184820eb43a8839f199d0c3e0ea89e90cde148c187835d17f207544f483e10cde148c18794110bda0b2450845ed8cf21a04135819d15be141c361430f80ee1a042f985f5235e0c3c60585ed14220b2491745ed80ea3f5465083490be617e412081db1926091c1258cb301ce308c5568aa1017209f45f845238cde07541a489e90be617d429182412ae2252c57682b50bda2c6a576c6790be617d4659822126e219822f6c68b164a2c7c591839f0bd9252e0ea82412ae227a42f9941106ba0d8461b894b129a2c6c576906f246530de0ea836106be27a42f982b5186e32cc32e910a986f07541ae89e910f60ad44b48c1719652fe62f98aa1017221ec51f452383aa1a04291803f00da24c4137826b07460bec86a4523942207541a489e90d0217cc2fa852306ba0e8c13781bf155a2a845538aab10b32164a92452383aa0f84291832913d230b41ba8c370f220d8448e906e8a4707544f486e10d021ba48919211246e09ac92b821d068e053c03f90d50cba148c66b466f83aa1a047f5866f14220b041d1923704d519be1208feb071a07541a485f507660d7490f868b155a2a9c55585eda876472c8e243e183aa1b8437483e107964a2c7f59123207a19bc81b81d513d219fc2f985f518fe2fe46138221182e1984231846908ce31cc25485ed18ee2e1e2478b86982f0d849b1466f8cf20b1489080e90d850f860ea89e90be617d42fc83e1048219bc03b807503b6305c187835d076630ec5fc8c6f0496319a61dc679221e03cc3614c178cf231fc88780f30d8119be12095710cde0ecc182903715cf2fe4635824718cd19be81b8bf918de092463543e18cde0e341f0466f83aa1a046408a1115c209b21f0c1d50d0217cc2fc866f15c20f8491b821903b60c141364ae182b23cf21f0c1d50cf21a04374826b07c23fdc1c481a5065223148288c41182e0634665466f83aa27a434085f30bf231fc637822107c20e8c3c8866f03ba09aa337c1d506c227a463f82210cf219fc16486bb05f641bc81a804b129a137c60980bb13350f860ea834913d217cc2fa83b315c22b94574835d0d0e1be457387170cde1cca0eac3e103aa4f82608cc3b182205cc6284c4d842a07da61bcc4d02d6318a0eac1d5250230dc36d86e9062e406c6148a3e986f4a040ea89e9071a32f41328cdb0746406c51f867f0be617dc61b86bb155a47a45329485095147a62f98aa10d0e1bf47f78a8299b732f40ea926c997b4a040ea86e90db63d141d947518be62ba45a18b710722336c64343e187c24a040a68f3c87c3445c37086790dd21b0c07983e117020d0a1f0c6790d7e1b0c23386e10be617d436d83e1042a056c3a6866087c319e42f985f50d861afc23380f3042a4d8c33041d583aa4bac3a8913483ab4b040ea92d913d20f8410d92f523d10f8665e8cb307c233320eac6790be617e48e381d516ee1afa0ead1c725b227a40ea92f523ee07548e38679170a4dc623386c2a5eb44d4aab8b84a5b34b6437086db0e9600fc88b86e10cf217cc2fc86db0cba197c5bb82bd0d8601fc84c9280a5b34b6c96c92ef8bbe4dca96dc6e10db61d3296cc6e10db61d2c35d93e093d31b8436d863513d21d2c4fa510d8be617e401f8217221a076a960d2810dd21b6c97591c702960c6294cc68d0b021d92936c6e10dd20b0416382651faa49b419f51358cf21afa4f4c6350cf227a435f4bef833a2a624f4c9e913eb17cc2fa915493d30acc1a489f506ba27a417d8bee93d31b8437485f312d227a4891839d076a2fc68bc894097df18d45f6c6790d7a3a8407a8df893eb18d437086790be617d436d8bed13ee27d45f7863717e21af435f8df70e963a8407a9134a5031b8437485f50bf20d0443f92f49a07340c633526d8d024b0413552578d0209ac16082c71fa948d650881c51541336e5f681c515d132a66708cdb091e301217bc2cf072e0bda615cc2b0a3a32a2919c1c51925487e2f98aa0a3ff325465b8247181947e62f985f7290947de9f48c7ea3e303ac15751e9a80a50028e3c5f30bf20984642c21703b51ffe6678cc107c632023f0c5db03491b3e1678701044e07148ba87ff05ed14a6343813f01ae1e847e490610f5a1f047f780a1000e5442291c17902de308c631850f82163212209c5f50bee12c405d842b087e306a1a7c8411076148c29486cf0a1e104c39a87e1069e1e725e6cbcd152946fe2f985f718fe1d1ca4285eca313119c5c2515595562a8431b8aa6a28719f435f51218d4e46225e6c1ed1799443e0789570a2131194892855ea1d311948844621a1be422431050e583da2a52869c68f2875434676d8fbb0b863ed285fd5d1070942ae1d98fea934307b44d050a18742079a848c5c10b7e3ec2842d697111541de3178734a0df197432f807ea0b74f14526503b89e61372818cdbd1cba05cc76d46af88fa1aba808c06900ca155a7f4c6a500a2012c23990d29fa711b4366412f8e2e04ba7bec69b2d3d1c9e35487272b753d7603280690ab5) (ReplayFast.packedGroup 6 0x4a0a58dc04d02161c3a58bc4b70972338257fc04b24910d5e0ff835695db128c2c74ae98206421a573c5f30bea4fca572c6db0ea21dba56fc4a329f12b669f6902892d3012c4b44ad18bea17dc5ce470f8bf217dc01d870e959f08441488fd4958f020c06c80a0957b174c2b8482d8d1220b255cc08101412ad614a91ce956703ac81b4ab181ca40da4fbc04704021e724fac6e90db6471c18c92ea93e303e48cd49e9811602b240bc8172139279e06880dd1829275e10a918892ef25dc0b5816d181d263e03c81a092f303941574977987a05fc6094969807a17e42fb8093020a00ba4b3cc7518d2186c63f487b90f634124a5c6870df2530c90a493395062ab42bf8a98926314c4a54487b9946186c6754751860e4e8a367cd0519be17fc64a43f99a0631fa1f4c6ff15650f866158cae84d330e49708c64833f17e42f9819f01fa0f8436d8df703b61b8433c867f0dd224cc3679117250247343a5874d02a20fa41fc86bb0ea241bc46480ed01ce0b1426f8f45033e1b848e683f90db60fa42fc85f301fa37dc0ed8aa10dc21b6c3a586350bea252c1348b41165e2cc4654842b166d09a643d81c504d22bfa3a8c67f0dd217cc01d830913ce24c44b392b3038a09a44c746cf9266067c07e83e10db637dc37086790cfe0d843a886bd1d4203d4a2d945d05961b3c48d96328d9f0d840cf86790d7a3a842f986db1bee03d488589d706ba0d24159876f071a25a45f689770d9e259a4b4c9690d9e25e23a8c3e112660d749d1819f07c219741fc86bb01fa1b6c6fb836113d21d1c3a849e981da2766a2d902893af067c07e8a109267067c1f086790d7e1b0c2fc85f301fa1b6c6fb81db0eda1b844eb91e30a0e4cf4059874d06c247fc498893320dd275e0cf83e10cf21afc31a86c30be603f436d876f13ae03cc07493e106ba0eac890880515be2f9459e887b162d275e1f0819f0cf21afc32e86db1bee03f40d293e106ba0d84a2d945d2052470c4f489d713b241ba4f4c19f0cf21afc9f086db0c6a17e42f980fd1bee076c61c819d237e2b9c56849b988d2148a1f0c19f0db64e241f0494d82964a024a5c5f515ca2b1c56c8acf085632a21f0c1a507c2216633c86bf0d864f842f6c22123110f864fa83e10d7634121f0c67907c21af4291c21f17090f860d286790d7a11a455a430f8be617e46424269991a2fec2478c8a83ab0d348a5419f833e27a4682419f833e09a418781d50be617d4110866110b211a41f085fd17a10f864fb913925aa1ba434083890852333a0cfc26913ee0c3c0ea867907c2305c076819e87c309a40ea835d1686504418789e90cf20f8495d85ed19990f8613481d506ba2d0c1b0835f13ee0c3c4f4867922720f84a26852300461b044a580ef28b9252e03b84ff015d0f8634086e9199a0e241c78b7084d307544f4830f04d232e42f985f51296088433092d500d20f84667494b8cf2252c10e86be92974b54666891d07c31a043749139071210a2134c1d504d20f8442c894b0cf258da4a5c3f904d121662f985f504422ac21f0c269061e07542f985f706be0d741b090230cde148ca4283e08cdf19e436145ed8d7e148e07682652d2619bc1d6426984d20f8418781d5226a03b41329693082755c494583b087c30c3c4f486790dd217cc2fc86db199a0e7451f831d257a1afa134c30f03aa19e434086e904d2148c7f5838907c219743a384130bda1b0a209c65d06c2088401d86790cfe17d407686bb29d237e481a84df13e225344cd84131395148e13481d5061e19e4291865d0e8e17b436180ed04ca5a4c337d28b2ae117b60ea830f007603bc6fc85fd1371148e13481d504420c3c33c85f30bea1e443309189074601dca58928b2ae21b0a134c1d504420c3c33c82690a46462488186c28a4709a40ea835d075d09a60ea8221061e00ec1a485f307c20d741b0865d04d20acc076894b1bf2442c1608969126625e455e86ce84d30754a08830f007619e434082690d862af40778ca71bf217b415a918312990f8611086790dd217cc2fc86db0f22462418e92bd0d850c3e0ea85f5061e0f8429183590cde0c2c42c88231571216657481d5061e0f84291866f060a06fc1a489e90bea33341c9921f149a21645b74ab98be617d455c866095d317e42f981d5061e0f8429183590cde076c182925f13d217d45b88b25076e2bb44118ae895db0f4c66b4ae9861e17e42f981d507c2148c1ac866f03b60c14340826d06b627dc886830b1573462423487508cdf075418783e10a460d644f4867f0be617d43378ab925aa2bb4330918908c612a458d8ae916e22e7c1c88b239802330c2478cc69637333c55ec393073e2af2576cc0b192633341258ae907262af255cc66f061e0f8429186e90db645c2558c4630cc11d4633f84a919ea303466f85fd170d19be0ea830f07c2148c1ac89e90cfe1a042f985f504d60b04337866108c61aec254875115620edc1e98cd8956b4fdc5e64ab38d0e3fba2fec5fd18712ac65928b1b15fe2ac4583475196e22db45a68ab116b119be340826b05820c3c1f0852303aa495c12082e913d2324c6508c83257e06bc3eb87a703d219bc19483bd19ad19be37086e907a60d1a291c1d513d21a0491b879122ca0eb4291875087c30c3c0ea89e90be650441af835d06c20f843378241075a1d441cf8ccd190e)))) (q (q (ReplayFast.packedGroup 6 0xd3c5268351149e1c143838a51148a292c8cf857f0c72290445284770d42193c6f487970d0a20bc2e284e70d8212a44648259241d0d461b784e314921e345298599011e28ac38a8f7d115e21047eb434f89c629243c68a530b32023c51588d511b21bbc38d8827149e3df445788ad116621043ca87970e6a1cc41a886370c7a292c3858a51148a15fc904919f25ce171406f82f1069d209e3c68a5309c62924382870714a2291452590df0faf41d431c436f89c629243c68a530b321f5c52787050e0e29445228a4b0c72226c7e7836f21651f5e271862f14891e3652284e31492023c51586d90fae1e3452847d789c61c14527862f14de29223c6c6a3073a4b9c45387990fae54243c68a4f076a3f923ebc591148e1c3e0ce921a89c7023c515870f149e138c3eb8591148a291c412c715069a554c4458fcf108e58bc86f91d9142a584452647d7948e1c3c52784e3011e28ac1a686dd0fae2944522955311163f3c84191a714851f5e3878a4f011e28ac1a686dd073a2914aa9888d23261e54ad892688e1f023c38283af0e1e290c2d3808f14561c14528839d1156294c7b985a3148d1c3e3838a4b011e28ac3828a51073a22ac52993d31281138e4558a5287f3577c2c743e187c23e4425a8f8e87c312e425b8f8a801b19fc37383e1001a0fe42eb85dd0ae10fe60d283e0801b0f8400684e307f2033481b44e3819a264c205867f0dce129c981857689b709941d944319326102c2fe43f9a5020fe41f0800d019a1b8433c867f0dce1ba42fa86db0862015408a92f909c642d42b2840509b5138e33c867f0bea17dc2e884db2aaa10ea218d329182a035465643f987c247c400643e1801a07ac37386e90be617e41fc83e107f2003433f86e7086207ac00684e318a10fe600681eb1326102c2f985f50bf21f5c63b88250e1e015402780511826034c63592bd0d760fe44b389dc904b07ac3eb8c77001a17cc2fc8105104e304c0698c6b257a2092413c1eb001a1f5c5ff8c76904b264ca238c7b184e147c20585f30d760fe453d47d783d6033406a80e1182631ac55a8bcc89c701544bb44c5898a10ba218c02327fe15da1f0cc7701aa03846098c6b01160154a2092bd022a09041f081eb18ce2b3c63481af00ae033417487d7257d0f869d1928080ab00ec2fc85f715fd003660680d9104a21344f38ad1001a32ac61f80d9195e14c40f58c6b019a500c06c899308160f8453b400da502209460680cf03d603340068acf204e304a006d28113ce1aec4268ad1104a07ac02a805900ae03344c989e9204e31e4634896718ea0fd4298843109c6209c006942e93d34a0441281eb019a409c61e49e7904a303406c80db03d6033463b8cad204e4a02426c825019a439c0f58c80904b303406c80cf03d6264c205867f0bea209442685df15a217642e98c3d182631ac63a8c7b18fa1aec56785330926259c2568b8a909b036c67a4825981a036406781eb1326279c4f4884d177e209461e85d70bba2cc45bd8c48977f264c2fa8c79183e32bc2eb85dd0d762b3c5988cf7193a124c5c5484d9326102c33f84ad0bba3202412c5b101b2033c0f5805500b2264c2f985f5177e304c6358c750d762b3c1fa853112ce10c45c58bdb104a103c4268548977f264c2eb85dd16622dec68049e993ce303406780db03d6264c20586790cfe12a463b8c4519c230746768531177e174467884db13d12efe676899319de2dee249851916f527a60668183236a317a4f3cc0d019e036c4c985f50bee2b44a41843f188a30746768cf309aa33c4297818318be25a4618851d177d143e0a9943083d7035c06881eb27f22fcc2878bf513ce05ac5fb49e7a9e605dc604450f81ae07ac4f393f90d76302c0688bf3159e2ff46298c050c362f94025850f13d12f964c985f30bea00fc4ed85ff17f527a606b81eb13ce03445f993f917ee05bc60182952a1e05c460441eb93ce037c06681eb17ca27a40458cc725960f6466947d7a6921f5a0f5c0d103d63092629c4c9085d07ae0f58bffa88e1b9c33f94f30ae107ae04589e703d6436a217c5f50bee53220f5c08b13ce1aec2658bff03d605c463141eb8bf2279c2f992bd011612c426584c917fe03340b88acf13261b8433c86810dd217d462a8c5318ba10bc0d792cb0c36209c3c6838b18b629343f3819f078a07aa5ffc9e7019a31840b780c3052a3352216c3f50859279e06e89e717fe037c6568c5702ee4be42658cb098af30fc58d848718ae05c46584c8381ae512c639d28f28ed311e2228fc8889311247e44c4381ce2ad261dc79d0f5651da61bcbf9065a323a615c0fb2689308e41b84f0982f088486542138cf21a042fa85f9042607dc821832701ea47ba5e1ca7714fa10ac5334bbf8dc21b6c5df874917852ba60268ae890a3114427688510a912ffe06e80d717fd303e0a38139188d2fe6024804719352d065a08ce497db051465d4be581be505a5e8ccfb282633a25e6cacf0dc21ba41a34b9f8442413a5cec0630355148e33c85230d8521ee43d89c2970f19e435e4b798f5e02824c9ccdf0cf247e44c986bc96e303cc0d04b6d826e5a0a5a6c14d03512d0e22394ee968333dc2988c488a4f14342934b3d81d6056c0d04b378cfe1b9c2b84b17962e33c425a8ce6966333e4597cb2f0a5a14bc6214b2f99c614cc6234b25829a) (ReplayFast.packedGroup 6 0x1a343ca926925ce15ec872848912d6260c28b8add12a124fe49482df050e259c20f830907460e341a4896d1136229c7e78799127e251c49683bf246124fe38a82872c5e24fc955893a92cf259c1df899711363f3caf889c18e2a26ce38e89c4932f1bec01d803f240625b41c6839d124208c4137496d97aa49a4973857b21ca122446f496780de01b41b38287128e24d438a834d073a24fc49d92ab115e22b442087951fae49a429d857b15f124fe143803b008257dc49c8bd511422104aa9893e92531d6417d4925807e0104b334905808221bc48f89da91b3103c2c188d891e744ec4a842a3925e18f44944287850e458c151916f118123ae8838780854723cc036806b00de01c449281c5054623ac489828720d201bc036806b00e20a8c4f38ff911363f3c86f890491d723ac143806d007a00fc02080712d223bcc6ed8efb0a3a3bdc2e68556924b01b4035806f00e2079a479c8ff050e010443748d9a47e44fc7f34827808221bc4f14515808a2db21efc7230c9e1d22143c28712ce209c4b688a110822364479428792ce279c1ef88270de201b4035803b008201bc03882a312da0a1c44d8fcf1efa145431a9323132e57dc4c28b55138114564f383df104e01bc036806b00e20a8c38a896d11363f3c3bf83b511422104451914512ce1bc414385ef124a09043ac87552b461ccc39883490a2a146444282cd2a660c245fa496d87be249434788270de21d841c68feb083e2fda4b3c92513ce0f7c41386f10e2a01b4035806f00e2480c450889b10823f3c15190df25120ed41dd89670c6a1ccc1a6896d12e22f944ed496d807e0104aea87cf12bd259e01f80412646184c4ed4925a2de279c1ef88270de21c54036806b007e01040378071124a24a430987cf0c6a192c490892b069a1ccc44582a322d524968b7892513ce0f7c41386f100da01ac009806f00e20a8c4868287125607d449185f522b208dcace80c4924b45bc493482787be26b437d89e700da01ac037807122de24b41cf920311363f3c80982a3104e08dc4ab8972904f279c1ef89ad0df645bc496920311363f3c86f89eb0bea4f44ace899887bf209c4d98bfb104e25b44d9896707be249453789b292cf26cc31e896d17fe300c46b89e70a2e259c4d24c03a2de24825ffc9b30c7a25b4413841f074a0ea44918927124a2ffc49449b392da45bc497496d93ce25b44f989b30482300c4ba851713362592601c9e712da27cc4d9806d00d6010403780711806259416c82a307960c241a48c09180a0f047bb4c09807a0f046f84c058e2a1bd428e9386980725b412082e9215525b64138bfd121601bc036896d05d20d9c0e2803f069a3baa4b6c96d17f72624537c03b00822fea4b6c96d083e25445378feb129d29be4f3871500da01ac037807107760a8c3bf88ad1fe2489c0b0900692db1bcc4f3871500da01ac037807112da25441d2896b07760a8c16b877f061222bc1a488410e664714537496d80da01ac0378071180a30240f383a5011e1bcc4f387150076010416b8c0306120d2439a95f723c6222c4b689a11f9e2f6a604c955074a25ba602c2412c7e259c5ffc2d706120d244f383bb17fd300eb35862e97ff01bc036806b00e20a8c37989e70e2a1dfc45788410e6a18bc2c6848897fb18f447f4bfb88ee162c2564a6f8c6a4c8c4c248279226209c47548f38de6279c38a88f292cf1bcc4f3871500de01b40358071054623641dd877f115e2104479c733238a18d44b3482780de01b40358071054618f44f3804117f629bc2be90e5121623fc2f7840f0d12209c0f39437083e23041c683a50ab623cc46b853f0776089c9378f950b4e2392413c63d11fe00fc020916f104e23025fdc06d00e216242af890b0c5e18f402088ff081e3e5a5fbcff90ec20e644a748ab869222aa5fac9ed1256257c0e2968497e73f847ff8f7c97cb4a2c16f81f50e563fb25edc5991ef92f361248ee6977f061c0bf8e24971735f40c18d4896f735fc713817f1cdd2d261dc95851d652bfe0ce8eb095eb3a5c17a8eac95a30e4cb2b4ab59cca4a7470e4a6f80da00f402080710ab637f24f4c06d007a01040388de51e7e3d2c28f851d1e923d1c2e6855e93cf425c48d49dd869a377a4e5c42b20cd266e1d8841e932325c431e897492cf4c8c4d448d986920d344aa88ab85ae0c221efc3a707bd21362f788770fd245d230cc6ff0c31209e0e28ef2904b3d4c83642a3854601fc2c895871236168c479478d881e3f9a31ec70b2ab9107e04782d716910f7e116940885471644ac3804b00a2107c15183df13350a8e2c89587083e0a8a26bc04f00961a0c33d82b0883f107c2d185a51321107e028804b0b220f7e23e9014854716844e5429b88ae107a14cc0431ab20a640728e2501ce38bc0238e2b05360c9c1f38e328537010c6ac829901ca38940738e2f07be391a14cc0431ab2011c715933b18960a6414d84d720ad0a6e0638027004a025404b86292b7210e214cc0431ab2011c715933b18960a6c15182990189138e1e083b915e90dbe956808f06190d468728a78869f291c2718a49069e14f4522434f8f1a294c38e84e3149216541a78a430d4a0d4452787050e0e209c5288a4514962934286863921f637a21a8c4e314921e345298595011e28ac4128a44869f138c524878d14a6166437786db06de)) (q (ReplayFast.packedGroup 6 0x235a12bca6f047e0e941288015002605a4ab582a2847f09441f083ef0e5208fc12b8a6f21fa0a8a12bc0710c7a01bc330806d06ce1d644c88973129e29341a68470847f094439490fd00da01ac1268251035248142c886a90bea1ca41f7806f07c20d9c143801900e2157421b8a6f0c661424361961d04ae1a142b1846f0eae08fc4a38229049a18f44ef8a951332262434f80bb0ced08fe036806b00de01c44d0823f2ca911c631b8f4c87df01bc03683e106ce094414380170e5249f416f83cd0d524ed21f0c3e104a20f34454825087c3094439093b721fa235c151c757049a18f414388c711fe23e4472966311bd0a161f08da51b4e12cc6d14281811e4e42128c06112350936030967f123508fe1a681e683ab1a9427c85a7275d071e01e803f05de0bc46ed4087807a00fc77582f51bc90206167929480c3071c49b806103aa020438a808712ca107c1c688ab113d021e31e88ff03aa01b4035806f00e2021c1c6841f03cd021e49b83bf0d3a071c04087152c5e22c43f98d9b0bde1a2c7ee8087044a0ad414088b50f321fb439681d504820a1c8ab83ef04a2093c068803f008201bc0388f1d15ee122c79980a30c2e1ec2040c90b00c224dc0ea83bf038e089434e82b5047e58bc45887f305020a8c1428d9b04820a1c8ab803d007600c401f804103ca0e347748ddd1e3a347465a889f040a0934067808102823f7424580a30f5a1efc3ed87a1023e10340e4423f83aa018411f82a3a2d227ca11fc71b03aa071c1208287047e4f348b1895e847f18f40ea8937077e071c11282410d3a0a1c009801713be27ac4b0868b0bea1a8420f83a5071a25cc11f955925e507560e38241050e455c49b82b5077e089434e80610eaa00fc1cd8b1103aa1c6c151863d08e2277c4f5868b0f3607142fa86a1109a25cc7718ee508d60dcc34244718c7a09041439157007e4f3477481c513b50a8e4f989ed104e247ca8c81e30fd21fbc8a441d5926e071c58880612c5e22c43f6951917fa209c4f941c7838e075415194090462235a151c1c700c224dc238841f050e0a8c490892d0de61c548ab87ce83ab23040e39589056624dc1e2869d00c211c40ea841f0982258438a962f11621fcc83881e300da43541b48777050e1dbc36c86df22391306159893708e20b3c8a5838f069a26cc94a41d5925e27ccac482b32812107c118896503aa25d2238c1c705f60796382876e838f071c0308912838f200c46081c703c911be037806d06ce00f40208973129e27744b741e5874e0e3449b81e5056611bc4b9894f0e2a0d341df91072be111be49b846f119d079631e89370d3a00ec01f826b22a6088c31a81e5078a1df4431847112b629bc479895488e324dc237c2cf13824a520f2c93700c225cc4c8894f0e2a1bcc1a690850e65071e46083a711ae01c446087052d221304401863d071a00ec01f863b04d6450c31a8a6f126e0f1434e82290efa218c00b806f050e07dc31481c70e3624144c2913b1351071e49b83c50d3a08a4979877d10c600c4af8929511621b2c167887112a222ec4ad895f08e211bc301861f03ca071a31dc93704520f1403887052d22130407e863d071a1a7401d804104ae18ec35295f70d0a18a423592f28c770acc49b8229078a18f434e8a6f0c524bcc23586850d6e18ec94a82cf12a211b44a9463b926e0f1434e822925ee1c4c31d915e8c53005c037828703ee24dc31482cf252a1c6c4828689130918a64a8868912b51306350864f136e1c8c48f8de92796095c3a486290bb2130424c8b448f9f0d34b1788af10821f3a401c38d126e1a74030828707520e948ab82a32302248c114877d11160b5c8b18309125a0d2438a86f30f9f1ccc8e2863510e624aa244c39307430f1440142538e3a24a2030c4890d1a0184143803f008224d43e7895904a621bc309892512aa26b449e89270c2a18d44d483a11ff21c5434e889d23e9094e1298937850e231a129c93500c2249c3e78061134a01b4035806f00e24284112869d09121d54036806b00de01c44a08b8d11464514129848b1fce079a129c94111461fb424482250d1a018412981c512a924d601e803f126a023c49b83a3201d24de49a8041245212243468287127224ec49b89710d3a0efc37c91f50e2a458c4b9493b89121a3403082872302200c49e4939871a107a49ac4890d1a018449c893b12b224d41c992d0926b24d41c6940904620e744a7493580c2256449d869d12721224346893492b31bf44aa493b80c20a1c49e493980c224ea244c06112721f3c4bd8927091224ee14383bf1279122601f804109121a1c4aa86fd134a21bc3098925135a18d44d4871519b912264aa803b007e1bf449d8489115a1e543af87610af60e34a86942092771d6438a893a927f1a846f4493b85f626b23e7c93900c200fc02087cf124e107c1c683a312761a1c4d2493b850e24f44d289ef12dd200e11488029273018449c808f2aba269437c8287127a0e7c15a83bf12b22fc44b7834905b20c2249cc68f00c20a1c49e89550d3a1bf41d083bf126b47d438e899c925316543bd4489850e00ec02095f120fa24e434d95f71275018649f892912160184244841e80c324d4030839d0726253a49ac287126e145c49a4489850e0e3446380618e2a0a1c8c086fb00c2005400980190d3a57c48fa88ad0d0e) (q (ReplayFast.packedGroup 6 0x5b024b7c013214525b6009960a92d7004c84547d180261f424b3c0132b5525960098ac092c3004c9dc495f802654f24adc01325b9256600989aa92ab004c89249538026444a16ec01305b9254600994da929f004c882494980264f52311c0130c45251e00993bc9287004c871493d8026411a49dc013232d24e60099136926f004c6fc493580264382497c013223521f6009887c925b004c80e4879802621e2495c01321ed24a60098fcc924f004c8464479802611e2492c0131e9d248e0099034805f004c017407f802601fa490d4e10e4a248407991bd06ea06949d283d324c21a9c2ed82bd2d220ec2490c1a50342154c93042479a4a091c777491b86ea0eba489c6f9224d242e3fa90892c6919c63358671161a1d7a482c01308ca43ba47fd191031605e471348f9827a14c425a88508cef012433b4017859e005a479c049168523961cb8b9a91bf1d4c5c647d9806e1f6232dc6892b91066e335819a8a531bcc32d40ab8d4a02aa04cc0990a510bde37e82f691af0534a18470d8d361c32467c6f524851f562bf87d48f3716543cd4005826e0012463c0fb22c111fe0749490885b110c216407188fe01c2460c39f21a522f607392ca91770f2c5f248ab83f65282357c5ad0d5d227e047922c913b023c90e4317811e0c5a18ec08f06390c6604783188e23023c3884299808a0a6243fc08f262121860aa81570e9d2136047937c855b1a9c156483181364102413c71d23d502ae23980aa90331caca89481381ae5182401c08f20bd1fa616796588fcb1d4cae147db811e20623e7c3c92c251ee601c944e8f63023c9bc479b8afe482a00cc01308d2087c88d400581f20462001c48f000a1eb4051800300160062389c4012909182604786088da3098ca75467781be311a331c6631d863b740c88d7e8cc7198c7c381791b7d198e0be817b1b4118f675d83dd1e6d18ee80095a889bf1a9427a84770b1657e4253840b13264d5404884df218e4f6cadb80ad13c118ce3ca8ff1059e4dac335836c8c531c74331433f868e0cfc08795348c3f0e947f5461d8026059c33d847d2bc5185e009961921b1185648b88e1235a243a309ce5d02fe36f2300c16d1aad13ae0a381450e6902de23684eb016e12f22d5ce4f096a39422aec065173914ae27991b309ba53dc9994529802608eca6c44c1ad0e334410f84f50d4a11ccafc84a701da102c4c9909b21720b2a259c4d909a61a1218dc08f0635122e072902688e3053ca13832488df0924563441fa126032406280950d4e1a1220ac01328e910360198c3a87df0e741cf89fa86df0fd422184148613112c01c80df028a1e72180c033019e1e4a08fc34d023d0bee0ab8125011e4cfc230855b29021cfca7d840106010be61af92e88547042c43042878c3a20c425d425780261b8c3a494cb04424832128c33d24c60d02126c15706dd08fe1ae808f05be46f418d83a32099080e1e889c6835303cc15740c784f209dc78340c19b16361413a8d9c810f021c76183db1d61021e1f38f3880e308e4060809c80df09c413681b703b901b6009807f220a087c3a5406b802603d431191050e95018632a919c80830d0443f8342807f004c026913c807b080c25b8277017a1ee43f294a08077194435e40198072123c22591da80270a1c46380130076235a009c03f002600f40209229076e08a447f801305ae0c241a480190de20e4c4a08bf11142226c159884120260db436887330c6a454a01fc23f121500f601d8013010e266a01dc0612782246a018c729274900660438912802f1bf41cb95ee802b1a0c2544013919e018448d823f050e01bc0368367049a004c4a3839d002a277c4a0889b2026221c9e08972802b0a1c0368015002e00fc020806f04a1004e1ce86fd00de01c41a680130bf61a1c4a088a3114245143fe8841003218d4330873324e6549430087390da21c640e1844d05f225044538799007600c468f90f3076a0fb445e85288033004c1a6803f00824532009c03f0082004c3098013069a0e7400c89cd050e250c036806b03520ef40ce8eaf07da204c7f88887079a25c200cc34d073a1bf43a986a3007a00ec01f8041025a3bac79f8cbf1a3e37944de898305da1c642478fd909263d0c4508f49108222142ec85cf1fae14ac7e04013869a0a1c035801300de01c412b8019128619842d580c723ca265200cc03d1bca010479f806d002a006403889250ab610ec7a3851d02663d044ce425785460d34036806b03522bfa126c06f00da08fc1b38087050e005400b803f008209344f18251924a18540fb86d90dbe04cc1a1424d847e021c4f9834d050e2524037806d06ce093449793c112ea09448a982b32295094611f808713e60a1c4a493c112ea221c40386351392210437b834d2b350936143803f04820ad40e291571dc108fe04382fa838f247c327872523aa22a2043c24d00de08fc20f806d03ca0d9c01e803f128a071c043424d850e01ac0378257047e09448ab80fd0d461dbc36c90c520ae164412681e5054601b4038855f083e0d9c120863d007a00ec018804112b6258445d89550a8a27a47cb8dfb1a6e36e41a98355081a033c9fa43e19e2e34741258ee884af095c11f824d00da01ac03781e5083e0d9c0d491950736233a12bc23f007600fc13888c0847f095c11f42a39342274a11fc23f074a) (ReplayFast.packedGroup 6 0x147c78e4b7b84ca559257ccb7b15f235ac0b98e1495f305b40b58d5a95bb2be456e816d02d6352a56ecd6d02fe385a4f9c0e700d918064f98e7a818f311c56e860120c5030606380c118aa3c62181c30323e526b644e89ac98eb388c0c58d7a98d70ba41d64c69a4f24e745134c67a7ca317a631c2e103764ba2630d18d0af1317e33f84a693c3278418c4c5d87de283c1cd8a3c93c3278418a4c5786ea0ec262ac27d1dfd314e16b831898a308bc4924c4f85ba0c623dac0450f69312603e8c48989701dc039855a989301e42ad4c4795ba384255bc461080253ea10fc21f156d031e06380c0988b1a041374c3f84b21a1261dc68104d930ae25380ae8ceb19d4554473988b610f212dc25b0d091cde39b86c70e712fee16b831a978b06dc0ef4af595ea37346e782ef1ba112e67678d7709723b1a5dfc13f18552ad6975821704c247cc37647b580922fea2ffcbc50bfd11ee27084dd08f610ea2ffcab5177e35740c58e02848b17fc1228a0886030c043da80bc8423013c108807e95eb2bd417882f31d3130c66c78e7b02fe38c2613d2831cf530967558d8f02e638c24f9ceab02d638c247fc8ff1b423b0c0b98e488b7716ec4f94c1f9c1e05d47424c1d996e1bb255bc04b156d2f165df8bc502f205d46a34c15982a307406d80d51a0d307668980cf1aed305606b80df01a234224eec72513b9304e0b981771b19038e02580e300fd302e6058f231e55302e2e185bf1e49302610b821d063530166b68e17031a3aa2601c5c11e512ffe0c18f3097fb0acc8ca83e525512fde09f8bf6835b06b40f4445780a2115c03f4bfb8086354a098c0f902612ae61248ab897ef050c09b8e2097eb04e40a38dc697e73b7c1f28f748893012422443098f7a0c225f8c15b28f52f96225912a9213112c1fa890897c719fc2544bcd9e0607f4789436fa6620dba4fdd2b914560e444fd4bc59c1639940b98d62977f2efc0c2816f030235225dfcab502da05ac6a84aff97162bfc0b581711ab10a7614e921297172efc57f8b8a977f3574701818d1cd9003e0ce8a34800f44cc28e8007001e2422109c4e7177e084c7c64bbf892212346944b9d973a2efc69d848d1a592efe24784911f352e767c98d3509263ed25cdcd37091e3e5a1f0c20504123ba2001c44b0005091e1f091a3048d2e4e34b938c97230e64113868f17260db24b9c70712e5235604785f50e564c4a391c72311a911e623c9044971b1bf48a04997874e41fa20ac15901e610522a6c6830cfa16a487c41cd827a14c42a641cb8096265a08ec13b01f20bc408e40a1800a1f043d787dd039a072c02b800901410006246844b01b613b441b8835103e1eac000945896db00d49fa4b4581ca508c26a9546852706d4149804f08c6182c826961b08f251525a1d357277d152e29880f90a952c363a98c4e8c530b3c1c786fd0c512bfe0b68bbe95f3357c73081731c09186631a86188fd707148ba87eb25212bde2c4963c95d316245424add8256418c0b581731acd2b066bb8e9d04ee3a8a55bc0e700fd29be3059396867b0134027833c842b013c10a807e85370a6c55b842494474ab49c9424b944629bc122824b1a3529be5e68d1693e74ce47db49ef8dfe180a4f6c24b0bfe28222ddc5bb0b723ec24f5c59924dd26ee2ce89ba889f17fc227864893d30a74849868493cf1c7492849e38d4a4f624f0c2db03b5277e0ce8d7e93bb023c1ae874a93b70b3c1c7836c930b12044c249d385ae0d7418d49cd8dea41da414c6f3105221043018733139306fc1a48316938f37b41798eec936f394c2478d0e9357086c110831a857f13ec16286c2817f02fc15f962a93430c140ec494b8122527a48cc03301b23f22488c0db28ed18ce2cc8bf2872f0e5c3194909a8f2123c99b461d846e4a2c1e584d70c39240e2f987070dd923f616b831691c70f1494f48dd842e0c5a326c7230c9a1c1c3a548d58e0a193c4db93cb2b76457c3a4846502ba01aa466c723127e193c21387490a7614d208bc11706920c62107c20f2b65194e350868483e307c432990a8917f195435e48b78e421d323edc65524811d766878d370a6234c23adc08d02d11816484891111ba1f6c3ae875b0af60e3401b8039116e0e7c1c9839d117e2354466956f02ce0b643e9816511e223f44c486050dc61c844318ffd12323f3c84188e28fb70e3401b8039073e0e4c1ce88bf11aa2334ab787db03ae252c47e48dd9212244401c80351206237447486fb11e214344d59083134222bc47e883b0a4a1c9429d917e935724644d2c7212749237601c899311d2238c2c189ab11b9240e4848911120623a44d288e32232246438d8695275a49a24d2c6fb0eb226944e388dc934b1a344d290810ecd271e2c384770a022d8425588f1120600dc01a842b218e3bd46fa8f6304ce0c441d9491192225acc48449c58a0e0b2436249c1991226448ae49bd8e4a45fa4d9d3c52112420a4d6c1072aa126ae2798b51218e13cc2d385872bb64d5481d49a98caa45724d0c687128244fc4d049a5806600e4aba49a1806e00e437c8604933b503417a87dd13371f0400242139f3e123c69740138026084a4ccc01315d1265e00990e8932b004c8844991802641ba4c4c01317c526160098b909307004c5e2497b802654fa34cc0130d3125d600996b692e7004c87849718026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc7684c1f828604625ecce6f1afe06147614bb588fa31448524bad9c86307a57dcafb175926ee4dd8bd90b422ed263acd7718ea3afa695c74f0e9a1c1c9ca42ef85e20bbc6eb4afb95f6146428d8de680fb1094211807d2859302e28f8dfa97df14f4545485d90ba29fa5e7c263198d2b0607a8ac08a8b151442e4ac1aad230fc907931e8b832f3c56085c10b7a35e413b8e9e97d713dc27d904e97af1b64a5a4bcf98163a9c5e78ea283a7074c9784ac19582302c2df8f0d04ee36c25e7c5bd1d492e5e077930284a31c941284b91811e4c4a1e4c3c7079228524b3c6a712cd2df638a85452c952da63478d2a969f1bc493b48e38de61cca117c8e3045e1b6c3ba8617172e333a471c22f1107340467e85bf19011f3ea8b8a308c8f0b3c1c788828c6715f42a28632845f1dcc1174495892a2f1c2a1853d179d0f661f183d9282a1cd22dac79b140516ce6e890d0855b16d46f4422f8b6608bc54b927f140e191c54c422f845e24a40b281670b66217c2d79521005e1f3cb0282ad13763dca3e7c2e51312073c6f1832f26f507460e88060845f238c2d9822f25be3adc54b87cf17dd2c563478b7c95e328d43ed8a9092b722b47f887951721238e2d98dcf045e2a5c49987cf940e191e5428a792a7641d4964422f9b9e16cc4718b15045e37343238161055a2da452442ad97b22fbc5da85a11d7108be012822f2186256c15680cb17ae2dac5a787cf15e12f5e1dc923892b708bc1e986a70582256c92f4b6993762f4a58acbd717d6168c7388eb891c7373c2d985910b5e37c423e86a5214a4974495822302c2238c524847d0d4a24ac0b08bd309c62fbc75948e397ae2da45f58b150e3a238cafd4dcf8b662e5a4add2f92a8916ce6e78de91b9e16cc4948f710b5e1a944ad8de49a5b0d9469645b39b9e16cc6498f709beb26443a44dcf8b6a37442d784f50faa373a4e8c07b2cc916ce2d9885f0b5e37a42d9885f0b5e16d22d9c5b313a23dc26f8c5af2a820f4a227c207089d27462d98de507a658b435382c1045a497c9ee86c3218627426f6c22f005d37a676d8fbb0b723efa6f2cedb07b23e126e7ca810b02295a2d9cde50b66373c2d7847d24ba0f4c0ce84e31d6537966f287d519be0e4c5404de58b6a16bc6edc4f529ba57e433e82590d8537468488ed70b7a3b42323c573298a144c3234dcd88fa57343528571022649d22dacdcd1dba16fc7de45b38b6616d475a4d298cba34a26e7ceb90b7e3db26e6c5b30b6a3b5a6e3c3931491369e1df915b2c5d268e35089a32d91301e4c98493091a301a6d2c6790a461af26cbc71507760b3cb228fd6883f03a420f4d619c0e35840b98e629b1711a423286c09aef35dc0ba81731b3935de72281791aad139635284e4939f1194a6f49a388d2119436249819346273c20789809aeb1d1c9f04d6da1da531a6b3cd4b076535966dd816d1d21357e0b485fe9aa70b0c162807e9a970b1c164807e9a9319ec3614d398b3a451a699c79510d9126624c86c29a630edcb2e4d2fa69e1b0a696c36300fd238e7f988e291b3284451f8a6511b22a82695c687141134a632a930d1321347e18d83b29a37159457c4d17a31a0a324f9c04b13e5344e6de8edb02f23e1214bc16f1f0d0a2e14582970d0909e60c38d7284eb3c2413a82791b1134260c781911ab5341e6838d09030206146ad4d099ad6062c70a4d079b4239240bf8e888607086c13383029a07340c6ba8e1f02fe399a681cd031aca05cc7064d0382da05ac6a94cbd8aca32ce6598cbd2d4533e698a87bb0f8e04c2001c0db00050cfe375833e85f74f9417d42ad804a0ab267bcd971c3533ce2ce9668839b111c0e642bf8d4e0afa421c3bf108533c609b9350978303ac5e04131826e04c2677c747290d2fd609f8bf48ca717d432949a184322682674c6e3049901ae232806a92bf0f2c4af4ce782ae414a143c697050d103606b840c92c3059c4b04ce19b7a3b6c0b68e9299bf2914524857f14a133768948f3099b705c40bd8d66935701fc16e89aa89c70ef42714ccd8122333266cc3b92d29334e6ff8cd31e950f761ba8cb6810f021c1ee8f1a89c319fc33c84e099af56b48c6857499ab11a439d855a99a70bcc77d4c7381b631ca666c25f205111d68eb846108ea5792665cccb1f6634e42478f989997332c695848d1a65332e24884931f21331e10b81e193c207820ddc025037640ba656ccad1cde389c0c18edc9987330c76d4cad995a05ac0b88e5e998734542498ec497832f049a54cbf82a204cc0878572997b05ec0bb8d5a99771b7c1a14cb787620ebc133831a996b03540708d8e9967389c76e818d1afd32c64f49056995f056c62581a09827036406d8f28936f26dc7254c058eda0eba5c5cc05182655b47174aff97162bfc656ce1502ee3a52655c0c915f11fee3fd8eba9953425c0fb4ca79c6205d478d4c7b98f62d1a650c29f2381326e0ae8556895f034406b8d0a88eb12bc8eb84ab08ea1082649d58513fa0e7c528425f84be1a12608cc931e650f7675583dd1e2525de4bb8c1099273c0430d8f20991b1c143b84c8b9b1638b40bf8e788c27184c7494c7d852a43d263dc3e30ff52ff65fe91951d560f8c789406d81da01b263bcc771cde389c0c08ec298ef31dc74481751c2931de0b791e097c3134c5f04c5582da3682623cf2f1bba) (ReplayFast.packedGroup 6 0x30ec35d918e933f264c6378cc9185e3164600851d190525fe003836515be1b8436d87490d762b9249ec5190a3e30ca256c9930be62d6c53c4365a7ee0c1e00382879326102c2fe8a78800f4b6c597800684d3264c2f9897f133e103c4df4007800e264c2058c3d04d21cb4370867f0db61d241438eeb2d221aec110814f06ca12b477a8f89127a10bc1838b23198a33246178c4115f6152a61ec9930dc217cc36d85cf0e920a1c35d814f1f1214042178b3114b22a1c2078a7684d31b8436d874d04d22cbe0038155050f139c37085f50db61d2475086350d7608847c485070a022554217803f120e23dc47388e10e3e2cbc215846d050d306e48088ef081e2382591cce31325001e37086db000e1d323eccc9503f6328a3e7cc451326102c33f84a90be62c8c6438a5d145a07144ff40079dda001a368cc950fb2328a183c9930be60fbc3e78a9f081e298a003c5b1000e19e413483070da21b0a183c3070b621ba418e8efa84d31cb42d8899304d233f2607cc0f18792fb66368bed18f1010e0248043183533b64c9844b089a33b2707d40b281d2b961af835d1de90c1e37086db0e9a19bc77e8ae51c1e0c1a003c99319fa1134396899319fa33d461c800718193bf6930866f0b62471c77dc72d132600e420585f319fa17f46408c95187211340a18a3111da29ec0f581c30f4533464c9840b0bfa47fc5014aed8d761d2a183c6e10db61d241108307238600740aa8ef507661aec576936288633344281842f007e2cc42184aed8cf20af256fcaed01fa2b7a636c149028e31b277bc67f0bf217dc0b3895088631b8436d87490e9a088477a8d2d0862267a77ac93d07653086182826a962f2c5c2d28c20987b31e409e8c3c9de7099c4d04d1f8dd217cc2fc8b771a3d383e33c80ad01da099400d91151c1d3bb693093a29dd71b8433c86db0e9217ac35d9675172d3b9e6228c929dcb056433c8f3d0d853b8e13193aa9dc3432454a4123803a019409149c38c36270a5c2c06900ce2e1276fc6a30d853a961e08b4e9c331adc3424de588a23a926e4c49f0b1d0cde1e983372c552f366f28bcc9adf0ca457c4bd997b205e40b78d6a985746bc04341739b9205cc6a24823904630aa6b0d0c30b5d35366b08d4d1ade05fc70c4d4d82da05ac6a64e219c420d024b7c0250036008c119896e9da33dc47b785bd1ed13b3e802876c9d8f032cb4480c899c7110c2268ce29d7f00940ec4eb98d861b1475bc6a10cc13abeb078e049d5b17d423e92a28e6b1c549cd873483ef080422441bb837607da754c205041a3bf2753c3750755379e11b90fe9ba713e42f0427584ea3c6c780827d1b1d34beb3a85010d42459c3628d2f104609aa5fbc6271899252e077894a97eb2fd45fb4dc38cfe379a5fbcbf71ba604f46e14ea5888e11347c541bb836a06ea751cf6d0a6238fa74fc15328a13a76030826128e1126635395e70582126274cc34d0e2a369a71dc715069a0b3c1dd90ad265538067e88e6889331264b48433d80ce01941b3833c93970efc7348fd12be114e638f89ca8a171bac285842b0e3e212483985388e471a843914d6d878a35b4b2e44738d4a11cc0f280fd1c023342296c52d0a6638ea272c04b00a2139274bc4f90d4a3e2485386bc9d2700b421d4e918aa2253a743d20712053a1634782b5044a093a73cc2c10d4e59d2734c3bf219d399e9589297250a2b12731c0db00bd398631a905a8c8f1c741dd96350c8e22b2646c7051919394e41d88ce9ca3023c728465186522ff214dd561053510ce32884329ca334b43a64e4f877658d2726c40f0d4e0b049ee86c30c6a139c41646d3a40e1b4a723c42b15a9390eb4d90829c733df483a92969c671c54af84e2f9eca3d842978e389c5b1c94930824d23791b4ea7185788327404c1db86d3032538ae297852d1c9914e629c87f49c4b1aacaaf4e238dca1d32710d54f068d135e241848109ae00ba70fcf6f1c8214bc7b946478a1a191a70ec42b050d32366028c8c88b31a8439586510d821164a564b0d92821d843478a0893df06fc4f7462d8dfa2c321fcc3f90ae510ce219862c9c371bc49dd92969c2f08dcb0049a393461b0a323c7030c8d384635382c10d85383e69683b2938f271c79a444f827e113a706c3b7002d0b6e1d783b105b6073c18d463d8c7a3d62703c58b2a45381623b84ac85cb03b413189d8837b08ec17281bc8603010c1804e0385be22626fdc67b0d7937e604783191be31b943a54de98dba1b8c3a54de78cf611dcab44dd397ea2fdc6e948c7806a48ac4634de583fe082478044af895e033c6bf4de3836e21fa5f1c99308162f8a6cfc9470aed2eb6374830f063919665d68e691d7a060471045bb8b761962628cd9f131a06046ac45bb8b76314232cc5bb1dad195e32c865700fd32160db8c84852f0a5c76e408581060214685437ba69a0dec11e8115005d375e84986b929a511be2378f309b3f06144c6446f9a7a37fc7b98f4b118e4a3c23749b58cf61b024c6cd9f1d0e05fc723497d92fa26d44be857d131937463278c4c9b9f43ac138925f0d7e182418f81b523a24252631cc63005d0b8617088989b9b1c945c84cbb8e4a32ec3a64dc5827a050c0a48dc492fb15fc2c0897c9b6311fc013949a974b36c40b78ba49b633a1c0bc8d689af31d0c39e86ec9aef19f43604c519dba)) (q (ReplayFast.packedGroup 6 0x22bc42088e280ab0034680403f8dc219e49cc800d0bd6015401f814b0a0a14040038993081619e437485f30bea17e486c861712d24fec198812700f20c5c330924d0d7e4444160806b07a631d202ac00d0bca17ac2628b23000e17cc2fa803f0ea2052c647850521b20cc409380790622198402a406b83322aa201fc00d0bca17ac26284f9007d0036006806500d6018ca49806c80d700340328069000e01ac2af806d801a001c5c28051009a17cc2fa88f7121e2404483863717a101ae003800d170a0144027804d0bea01ac03685d9166221ea036c00d00d6019403480070ab617a2035c007001a01a42e78da480ab44445f689930072102c6408cc11a0a1b3c0f58ea90c91010e07a8054801b00340d2804280ab11944a74043801a001c402835080270d9464b820919310036006801301ea010c28293f11299010e00685d900261aec8ae842f007f264c20585f50bfa2f0c6754013801a17740038858801b19e40068007002626e435e40138cf24cf4006c589001a004c021803f164a26640a6867f0d024d4c04e4043801a00fca708013007e010c34086e90712072c1848043800e104c337403f802600342e8867f0dce090c77b803f03961ba461d8c2d01e240dc18c403f8dd20ebc33780f1238e40dc18d4013802600fc0064013801a004c2c393a6802700342e891f1002500fe0a6902a80271b9c37086790f0e067c37485f50bee045402a84e1087e2cc458b8993081617f45d0400d80860034035814b0bd22f8c33785a90b4e1594009830f175a01b401f40138d021ba41c48679185a0c640a7832d065204cc011954921b6004a184cc3b188a4f9c94040438bd21594006806b008619bc94086810dd20e2495b93e71dcd010e374800d0bd21b8437386db127619bc56785a718fa0d1a006c04302960032009c4e30025072e6498cce801b19bc940806b008619bc076815527460ba42f985f9257a303c006868119da17d456c82411fbe1b42021c06b03961ba458d80070be617e433792bd063a2e1c291845d008610c418441cb80d6072c2f985f90cde4af4a758b8704821ba418e800d1c1e33b434085f50bf210c47ef8c290da110c60038790882710c4940406b800e01ac209866f129a10c610e92d4882717a433c85f50bee169c2b2843f0cde010c35e866f238e33b400389930816148c03b84130582495c0648c150bfa1f644cf406b80d61d440a592810cdd01ae2f4806b0aca19e4337826501da04b4209c4131a3d072e37386e9022a01544bb406b8cf22dec3614007839601ac00341cb8862014402680071326102c47b8b31039617442eb844f98be26fa218c007086201ae977806b0946113c0e544a380d61f84003444f800e175459b4431a31e001c03586e10db610543a641cb834a001a035c6e10db601ac3a640fd927a264a035cee5000d00fe4c985f3146e28c42078a2c802731c460c816d18b5001e00380fd0ffd001e34080fd0dd2001c009942507124f9c36d876f0e8e264c20585f3199e1b3c183401386ba03f40038431043a05744c9840b0cfe4bac009803f1192317c232806d03cd00fe21892eb01fa001c3a3803f2aca128a01fc01308624bac07e86db000e1dbc10e874702ba1cb44c986e10be631140768983186e25fc232806b039600fc640800d095a26044be844e895b174c65944a3932617cc6678d05181a27b464a406d999e30e417a8c94802701b4218800702ba4bac07e821d0e8e264c205867f1192128c2548c2d08ca004c0e582cb22b212b2251c0070e8e19e425186bc895b1b6c3b78993081617cc6678c39192a1b3c59482f5167d01b621892eb01fa1b6c003876f02ba1b8433f86e70b1e26fc2a885cd0bb201b42bc8ef7185a27ec3e7443181fa320436d86e10dce1ba466783e5183903f607e84311342001a218c43101fa001c37086db095a319c35d874b08ca140464d44ad81fa10c400386e10db65a444fa90110faa1d2c0ae806b09591f5607e89f52d2210c435d84ad895a2dec68087d515bf301c52b49f581fa001c4fa8430889f264c01c8c91186a113c67f49f58aa2154cb4891c70dc219e437486db137e01ac6b386bd0e8e0c6a4dfc9930be6306a218c0070cde119421886e10db626fc64d874a937f35d400349a1a84a4362218c00701fa19bc2e98b3681fb001c37086db01fa055c3a894250862155c234874a81fb1b8436d89a101fa2bb44df40fd81fa1b8436d89a10e9503f600389a108d21ba44fa831b15be26fc4c9840b0cfe5a4c2548ae5165e03f41d590110aca3bda597c993081619fcb49959895cb001c4c985f30aa6162460d8d6693eb19e44fa86c295bf268400389bf0bea17dcb5880430613264c6408cf5192a30e46328cc1040a0c24a1949bf93424f824cfc99f19012686003897f0bb2119464d499f98722efc632497f800e1d1c5c34431800e19fc37385cd0af1010e0218acf17f10d960ff81fd1949001e00392da860f2a7c1c98a4a800f32e4003428799fe16fc67d4007860e001c4418286860f0c1c4cf81e4860f0d9418380070dc21b6c3a485f90be6511c35d8681086209b45bb8cd088631b8436d87491d42088435d94470b1e15942184307860e220c36d897f0ede267e07e800706ca2b7c37085f90db626843a486bb19a125fe003858f090a0d9456f86810dd225fc1c4899f1926) (q (ReplayFast.packedGroup 6 0x11c23dcc00719cd12ce00384b28f23001c912441f800e107a192c007064918ee003863a8f1f001c674424d800e09323c3c0072ad11e0e00388948ebf001ca694751800e38d238bc00729a11bd600390b88ddb001cb16409b800e026a374c0072b391b9e00390388dc3001c92e46db800e217a368c00729b91b3e003889c8123001c04844c3800e130a146c00705191a160039316861b001c18642ff800e0bfa340c00728cd19fe003905287ab001c1ea4679800e4d5a337c0072001199600393548cb7001c9ad4649800e4d62140c007050118c600393608c4b001c9ae45ed800e415a083c007020d17a60038fc48a97001c3124423800e4112103c007106102e60038684816f001c37640178b0e17b42bd80b70172108c10384a3081617a42c885a7002e384466c83b11926152c7b78a8d155214fc54040178792005c5468aa9150229cc467924f2c69005e25180170de22d3c94486cf0d1a22bc7298a58802f128c3aa8a61149e2a2c5388a250d1a11b4b1a8229002e02ec4588a3b11222b6cad0808f03c62a743188aa28c7f1dec257d0df0e3a2a22211c0b70bd215942d387251a5645fc1b08423272a00ac3628133095d081e5478aad15061bec532840b040e18fc55542079506143455686fb14a651f449f8aa70e3e10a466c9021059e498451f40b98172192405b840b0af617a42c88207151a2aa432d8a80840f17a42d385910946102c2bd819b040e2964530865b919e493c9104649817202dc2058a8314ca2a3c55586f5155a15ec31fcad3119d02e605b947d0af6075449f85e90b2215942b086490c7e298c5468a73154a1a6c236842b078258d448588b103c620cc25f80b50176456405c463f800e17a42c88725276245fc377964d0cf219fc36886808a9718fc2a54649800e15842b28591151e2ab453a8be70c91152e928877f0df622b46998a028a834a2c05c45278cfa1af2291c0071b99125e013802d09022492176c47d2b1d02de2f680b70bd10bae17582ed115a1e545ea8b6685db168c9558a6885d71bec251820714c2296452a853f1c720f6476a42078df61a345ea92010d01066e52b8a7714fe168c2a540b78cde1d542bd85910aca169c1758a8114c624545468a730e3a1a6c1e08783116222bc4198849016e066c54f886f27422aa47238aa4833720ec415914508da14342f786890dfe103c89d92910cb621544428521092e149c176820708a2066c2a08b6c85d71d5429187150de21b3c36d8bd5242a491c3af8a5914aa29744ff86651f4e143429f9229115e0bac51646db9142226c4248fcf1efa29a4286853f1dae209c74746cf94ae299c7d390752355148e3388a6114fe5a6c291467190de593433c86fb0d0219fc3688cd924c21b3c5198a470ce2239233fc67f14b11b4634d86fb08da498416f90bf076a1b3c5438a33073a19c446f46cf8df6279a340ca690cff1c745ba467994f6295c53b8a672a7617bc37c869b078222c433887e48cdf2a3c2f48a65150616442b285a714ea19bc555853f1dae3a3c7d8816d173651a46dc466f955a29943468a830af621bc55086490852294c48983e9113618d493081930d8a23641608a288c932a84532846d0af649849458a3f01720e7434f80bb12264f2c4518aa71066496a31fc68f0d1a27fa30bd5e121550d4e38b83530c7e1cca2fed3c7113517e60a58ec715f117de87a85f5800e039c68b45f386ea23fa2f6c5a90bd1157e2af8f3b02f605dc6aa455f9cae3b522a5c68d1d49148e5458aa92a762aaa27fc3b1192633da270c3352c560f4a262cf51096e3652257caf918fa31da256c0070e7a506a251c715162509e613c84a3031205f40c88d5c894709e45d28e6d030a35f213cc4a3095a09e473244ad82e205ec6b144a3974a3b02199c0070665125600393b0889f16942d18a688873001c2b4925488631b7c711442f942a284c50e8629144d104e003874308e10d961da8bd886af114c2784347871e38ea19fc69d1ad90c3e0b08c508613367c85e42878b621252009c6e3002509a604f84ae84af0e4c5e94255871e365a0f6c13b06ad07ae371833e8397174c4e7419f8dba2ada08fc2551909045616c898881fb00d45f2406b827e047a02ac6dd04ad00fe06a88f88027144c4af400d888e152a003c007034a004a003c007001a264c205850118bd001e0098679007e177c00386bc807f003402a80130cfe1b9c86c857129724e9c2eb80fd15bd001e00380130bbe072a009c013007e001c2aa4013801a00fc00385f50be6004c4418ee08027004c006803f000e31fc14383508027003401f80071326102c2fa85f700d6121462f84ff2d161aec2f689d70872220c5f68013152a07b45e48ba319d60fd43dc842b03d6258c63c406b801a00fc9f788830f1e015201fc007007e04547ae8007170a0144026800d132617cc36d819f0a0201ac1348bd10612160c207876d13c90c2600e801b000e17cc4ac89b10c6e269a0cfc007170a0144027804d001a17d467f8c9f19ca2d044e14115807e00344c9840b089d01ae028804d000e2e141348bd1009e17d44c58987022a14fc64e403f801a4fbc035803f0ba6067a035c03f0612015400689930816317c00390d9189601ac9818d05180e2b9a184c007007e072e33c89b90d85067e0068b36822b001c2f985f516fd027624684f080db) (ReplayFast.packedGroup 6 0x6820ddc1bb058e19542c39678837706ec28082e50b0e17aa172c2e500420b1c32a93df16c10b9616394cd0a0206ec32f82e5002e1d0407696750e4a1954a4085872ac61c4c415866f180a2ff200bc0170bd50b96a668939126a005a0ddc725058e197432f85012796533407582f905ca3524210893500aa01fc49b8e5111ca05342188341197606ec1ee8242850b0a146a1851d1f4910862c382c700ca0be4172967501d61404694956285f303ac73c85e885cb0b1c35b80eb0cbe0b2c23b885e858f1404b0a8dfb0b0e42ec25382c700d2008421082e50e0e53ea163c5011bf6161c85d94cd2c2a25fc4ee84db0e4a03b435e86a70cfa2c044c086df058e0b2ca59961d27fa0be2163d6150a0237ec2c390bb01da25fc1638935206e1d3a4c1c0ed1dc526063a48e910e950b96032806700d20b924bfd6150a0237ec2c390bb094e17ac2a9855112fe019c01093df05ca01824bfd6150a02161c2f585530aa2352c6fd90bb094e03b449a8217233a10840138d2292fb1a043a291c892ef19ec2b191b092df066c2f24107820e288a275d0990fc90d56275835507d925a62d193c92aa5258e07c851f02351f7e25e88330fbd257e1268318929b27748de92610cba4da24a1c157041e274a1b8c3712511232e00988268f07066c2f546d58e4a21bc481917f080237822f1c19b0bc50f0e1de83c28cc3484c4a180ca849f229c3cc88a30fda093c4e483ea8b1b478c2c685012cea1c2cb3c95630d8a1a84a428463004e198403a90288b8b1a848a78ad70d7d0bf68f1907f0b1a59d438587832cf106c617e8a1f142a171451383930daa226c0d846d5942a17145138393085e28a417e8a1f1f9e404c9c789568b8b28542178a2907760bf450f894d143a1c742ca877f115e22b44248ff10b8a285c2c5943713f2489c0b08e071436405c21380ab0b5d17162178a2905fa287c4a68a1d0e3a28541dd85950efe22bc41d82d724f217141d49437143615ec2868fcb2b2628822e2c42f14520bf450f8a1d0e3a28541dd85950efe22cc3cb88ad1fe222bc4208849107649e44fc938307221a441b68b3b0daa286435288cb144a150c11585350c6a109c3a884e727861712465c2fd143e232c392897314363f2c510494d942610bc5148a15143649e41dd838f059e2e3c50e442f85fa287c39490fd1432166c50a819d143a10bc51383932436286a217ca1d05fa287c0ce81a5143614f45af8a1b143a1ca487e8a1905fa287c4658975276e28848f38a1685fb0bf40188a2885fb285477c8393143a0bf4a9d842f115e22b4420879518d2250451087db2482289431a906d143524ee34787608e6b168c2d28ac88d571bdc33fc34d0e69195e2518a8f0e322aaa326ccb501b64b1c68e461d846637b2202c405033513168b382aa88f711a46fd8f5a880b09442e685d908f618342628c4b08091836353861d1fd60de494544ff8d8a520466e447b84a217342ec84c51896101412885cd0bb21314338864d08f6312462587590d4e384427f860d20ca32b42b58093236a27543e895952d6118366248c4b05ae0c6418e815d2902183432b86c503aa076c01290da8c9b312c3ac83b11c221012312c5cd03350a5e14b8e9489bb4f6426e86ab2d6113160a892830266156c014802308d237ec492447b82ae0934198878f19aa37ec2bc4405927632b20e9c35d05be1c94047862513a61f9432681d284a3094432793cb0bb2141c282894c87df1a9423d42518336154c39285510bb217342c382511aa6101416f84c507de3a1c43743ef9aa643d46a587250cfe1d6431283b307de25ac9418cf68c4b0b7c392808f06ba08fc3f28342898b07544af8ae2880b154c2a88d4b2aca354ca84875907a619c41d88c931bc25ac40ea90f509c63d5c69084c514a9094639295090d8a352432f87410e8e1f944b1825107a6189416f8343080a37444ea802501962bfa4b1c6c50e8e258c1e58e0292c738443ac83b117f9257e21d94e9092d18961be85690c4923ae34e83bf11d50a2e14586c28caf195c35e49599c221b848499100929f11c43a64943812e02e20cdc5890335173e1c6926713f5066e0cd80170b9e4e7a296ce2f0a5a3a8a0cdc19b002e173c5568a8109f2250c5548b2d1519250e53985a50a0e141449b874f0d76337249dd1cf196520b638f8e1c8ce3560c24b42eb9516298453f8e4314e1066e33880170a0213e42e7857b105a0bac0cd482d951e2a0c53a8aab0a7e16847de46b59c2e0f52338d261002e140427c85050a0e24dc3a786bb0c9e10f433883af17f919c62bd84e70e4a45fc3a78635105a532c69586b5089e19c235ac6b50ad605940b3893b1286102463142a5a34a0a943ea482d950629d45508a650df6103c236882c929b24dc3a7494b81d246d2003c007207d24f6003896e9277001c9a04915800e3862480c007129523e60038d6086f3001c1bc425f800e097a472c0071d3d237e00389ac91b3001c71648cf800e4b32464c007176922760038d78912b001c6eb4891800e5a7242dc00710b5220e0038dda90f7001c560485f800e30fa42cc007218520c600390a49057001c5c84827800e2fa2402c00724e90a2e003828a8fff001c66647e5800e51ba3f0c00719611f660038be084b7001c12d4479800e11e23eac00713d11f3e0038b428527001c1494471800e)))) (q (q (ReplayFast.packedGroup 6 0xfc28d80a51e5900fe04f8e7b1e5e04dc07f80931e5216c408d87c10f5e046479685e108a250a42988f2102723c7424689111a3a03ac8988cb5007e145209cd41f02fe363a08cc09f1cf602962ea8bfe813f027ca708ddc813f029479780931e52027c6c78119026e03e409c409f8232024c79485b101ca199446294c11a3a12c41578c131bba04dc07c809f1e4211140d68f2f0ba20bb20d6c49109da574c08d409f8cca5304268809f1e3a024c05284ab28f9046604f8f1d012653846ee80a51e5e146c79685d508c2046433288c529821accabe94a682330294a708ddd1e5e146c79685d502323cc2052c09f1e3a024c2d885d10bb63cc479680a5023306346c740a59e6253846ee8f2901ca199446294c11a3a1acc2588c13014a1214aaa94a6814b114429780f9026e4c6c276409f8816538404f968f0bb6311a04fd4e11bba03e409b80931e52027c2d881ad014a199468e8c1300023cbc2e885db1e621b5479640a581263ca4a708ddd026e03e40d6809f089600e402285b1196a13b402f8837106a07e43df881f19e2105c20882e90386002c77480a5023106b625894c11b1e12dc79885d11e5e04e605081199a3a00fc81540a1a616529204fc485091e0282049c5b10bae03cc2ef85dd1e623cb479780931e3a113404f40a1a74e3472049c5d71e62177c79685dd1e5e16c405083fd023237740c180931cf6115479984c70136063423f8d8e8233175c79894e1030639ea050c0f30bae3cc42d885df1e5a17747978f21088e027e04982af1bb9024e297851b01f250a2045c06f1d5501e60a58e3080df065c03c8e3102ee3cc43008565033a027c68e819700f21804612840d1c6205dc79894f31e52077c049897f008a04e4797849100de1e84611406f80f238c409c81970c02329c612804502ee3cc4049897f0116027c79780a11a3a06b4a7982011e66118c03783752b0615bc255841c80df01e46538197184a022c71881390c0201140bb8f31012625fc0ce809f0142377407c8d1d29e63ca424881df00de1c4c3e0951081433474a798f290922077c082903d10ca3ba40509061267e091a050c1fb05e901be1008f331bba03e468e806f02321f043898485091e0d2c78e8ee9048e118c21285fb01410d2e242848f25c63c72037c1f900de3ccc100c20105eb0c9c780406f9e2e377417a8ee905d233bcb47860b00de29ba0d6c57b1bba065c03c8c251c6205dc798860129e63ca40ef81391e3a311c4b187c10f5e2084409409f80f2065c3328c248117065c03c8c25055201e471881771e62065c6128601081a06b45fe8ca706ea5aa46ee80f90aca3cbc78994f31e52077c049897f008a04e404f84910696022c7e4968120c23cb43e08c470482001423a8c6a86972f341a58ca128a651b20d6c19700f218046128e3102ee3cc4a798c030359103601982a98cca34720efc44508963c84a0f8f1c80f301e4798817b02e205f46c78e7b1e36042c194885e821b2274a31407980f23ca4086814f8996107a086c10d1e5a01e479482a90296077c099814f1bba0c4c6c780d102da05e473d8f1b066a2f340ce808a855311342238f1d1e420a8e1fe930481173c4c01a81391f921f042b28f2f0a3601ac3d140798296077c099814f021a3cb409c819708a201e4013808b0626363c0b681791cf63c6c19a8bcd0545022e79685c301be053c0a58ddd006a01cc09c8197018a12c426a808b066a021a045cf21179a41aa03cc1df026601cc02680791e3605bc0bc8e7b1b1e024ca7a91cf055200ba03cc10d1e5a114406f81df0266053c789814b1bba00d40398079009a04e40cb83351e022f34023879f0f423f243f387ad0f82022c6c7816d1cf60a8e20682a317f9103606f8ddd006a1e843d68d1d294a06b62b28f2e8117377409c81ad004a022c0498d1d1cf6501ca1995af04823ba417481d8835b030c01782730359077e0868f2d009a065c0858e7b02da05bc6c78f1b03be132c79485c306520ce43c18103005619e453c83512d1e1c1ca42874e83bf042c73d816d1b1e065c011810d018a032c074804d212e1e0c2d7410d827205443b4885111ca3c6c789944326ca509c73d802b0052008c086810306720cd4415816d1bba3c045e68d8f008e25fc0ef92f9018a032ca358d1d01d2425c7908f290b5e11142e6840d09223cba0efc03509b2132c26a84d31e523c842228677118e1f0478b94331dd2096c0ec81df120631224bfc0cd01be03142658f2891cb1da478d88511e6205c473d810b1e6205ec6c781711cf6217e0498197205a2ff2428c76906523c6a3b4c16f288639ea09cc1390c8704fc718811d8296377201fc14d1c62363c01f8f290bae0634798403f80f601e42d8814d1c62056c79681531bba056409a80eb1b1e0474790818d1e6230c42e893a71e5e121401f411d9e5a377408e851b2d1e3cbc25292fa823b114465a8f131c62190c774811d0ed212149818c30823b33c408e82e91e2e40cc1338ebe8ed311443e08713907213c2321c0f9068a0bccb464515826e03e428a811b03f21f043e2892308ae208440e8f331e3a105c321912e8dab14bc42845ab8b56356201fc51b007d19beb3d876e89b7160c3b444218a0e0af21eec0610caa21bc38381bb22fe378436a8df7004224d44e291f285f33cf436242e587823de2163c06500c6) (ReplayFast.packedGroup 6 0x144025804d1a050dbe028804f06971a8496941ab835616a403180650342012c0268cb2835723dc0328063035623ec393890700a2012c0ce86af11ce10ac765433b8096013457c401f8176007a181c69b16290bf634783a103610bd639090fc85db3b0c74481711f0d0b766c684b51e4d0aa6973835084d3023c16e80b684cb18bc5f7424995a207ea112c6a30dcd085634e8b98840324f446441fb94a20e741c98a2a83ef169434d80bb0fbd07be35c90ea83db1a043a641df8e724cd43a441cd8b3a3b720dcc59d215d06be23e8ae30d4a1d7c7c441ad8ba218920a1d557083904ee2478e62827306240c18e368247425c217411d8d420bf208cc19d265903fe7588e7d02e23d2a062cec318aa3a22048c09100e102a604a84b280f301e452480a9146a58341dc8a8514f2031416789db1a62088c50f86e9212e29ac3238a98818b02a451a8079150a2924167835114f21c0c2868757100e56043918a9281532ea41a8835d05ae023c392926113ba13ac126834313a61954826407986a21c148d48a5b250e281c47d88cb24f6287c51a8225056a29e41cd87eb00f22a42052c3791009022e054876080f31c9432a917f0c1e326c8af40578e420d7416b89dd24c2197431883431286155a01cc36f0235007e032806900ce018c04589d90072364c00e801f1b32015c5d489170726236c5598d7f07ca002c13187b080af007c6cc806500d2019c031808b13b209040278d89009a356c00e81251a8a015c4ce8d8280af0194034806700c6022c4ec801f0072364c6cc826300160f94052401f80ca01a403380630116276412080391b26013c6c4804d1ab6007400f944d1de609946a28d83001600d40fd81af018a0ba41b390371afe23bc06e807900ad031600292ff10e9022e68580391b26018c81b8065003a03fc17481251a8a019c01c8d9306ce00cc6bf826911de022c02bc85300ad022e0268d5b026e00e46c980511b5e013c6c4801f03ee370403c874703f636e46c1851d018901e60278d8900a236bc0268d5b026e07dc6e080391b260c4c7e48677088e36cc6dc80790115015e6bf872d0072364c0288daf009a356c57c8cb3033a23fc0e6856d00ae36e207fc0ff0246351207fc04d1ab600143dd87c711a600e46c980511b5e0d7498e8f5d1b71029681b8d7e807301346ad8039014a048c6a281310f921ef400240b188a24d1a052c065003a007c03382e9014a360c0ec80b104ce366417886068163019c174801f014a360c0ec8039009e01346c481ff1ab604ec0288daf0626342c01980b11a8a04c417887cd1b32098400580d9123211242218dc1018b53c46d440a585d20292058c2e929c900e60268d5b00a236bc2988db900723d72049c0f92d0100e604980b105d201341a4804f00421cb4392834329ca1b7c6a2874b05e600e46c193091b5102c6049804d1ab601446d785311b7236cc7ae80511b5e013402783491ab614cc6df85311b7236240ff813b0e5a1c940f6834310020b5c45c80c4807336cc026804f1ab601446d785331b7e14c46dc8d8903fe04ec01c80b103da2004062c6771afe17542ae40b19b6601341a4804f06860b7c46d82d7071e01446d783f50072111437586df009e36240ff804d1ab604ec03383131b3202946c181b9156a0c0c2fd8cb51a161e7424791de814b019400e895c812701446d7804d1ab614c46dc806900ca14cc6df85d30aad022e6de851b290236e203cc15d0e8e1764a7e406f84922db202bc7450d01002e037800b1d55011e22e8bf70c4e3a4a01fc14d28e5002e0d2804700163cb40a1803f1bb9002e02380571d56002c32140478116011c79680578baa0292023c00b1c6204740458079012614ec02385e101e640da023c00b1c6201e40498f2f0a3600d42eb84711e5211440588e7b259e03ec3dd87bd018a1e9c68e93bf00520cb4780804700ae4d144fb81fb1e6621fc77440579e02015c3268cb504e64be489888ab03de12cc7748de3182102c60058e31175e01e60498f2f001638c403c92cf1cf62c94045407981163c4c07f8d1d01263cbc28d85b10f8a2074a768f330f821f740058e31029a03ac03c811908ce254c10a81f904363c04774804705e60724a0e92bf0bf63c7412084a10161046603c800b1c623c4c07f8d1d01263cbc28d85b10f8a2074a768f330f8200d47948451277e19941898fc9179a0f8419a86090676152a03cc0ff1a3a002c71880931e5e146c3e2880f164a39ec03c8f290cca32d203cc0931e5e16c42eb8f310b0a1214a34807881ff03140058e3100de3aac0a68b70818b1f043d7853b01263cbc0058e311e5217ac248814d1222309a049c0931e5a176c04540a5801638c45928e7b1e624efc011810f00f2027e07296490189024e0058e31009a14ec0cd8b25001638c4026853b0336174473d8f31001638c40a6818726a6363a03cc1871b1d00fe03c800b8116027c73d800b0ba22ffa005c0931e52002c65a8c130551002e2d88093013e3cbc08c8f2d0bc200fc6ee80a500163c7479484511cf604e452c81ad1a3a020c07f41ad893a52e209cc48509222f0468e400b9e52114409e812b0a32535c2a4800b07ea30c44278f2122621eac68e8c1328b1029679484511cf6029468e8c130106124407fc0a30f66206c27840a58a623c840959131186100fe797809f1cf6)) (q (ReplayFast.packedGroup 6 0x1a1c0b0888b11362a1c9208a770c6a192c1548b190e662a243718349223e2222181c393077606ec54286ed03621a74114877d11364b9c53b42fd87522a345238a050d1e0e6417e86a707622c54181869514d22a2427a846b0c9e247c36082890dcd11ae52383bb0cda1c2454584a30de250ec36b862d2baa4c8c45082cd1466170c54343a9951a29641d48a870df2291c24c8a05073224ec44d90131f9e2284113846b03621a341d883bb162a427c9ba895706da2a245198779059a41a49918a8b0b8718d4414449994b211ac0d883a9150e1be43468a4707760e4c84f89411512228c834932303ea451454586352b1a06fcb21446b8d1a122452343a98d1a291c1d4848903610ea652383a90d1a0eec58a8393140a5754544871b213e18743788a330fb62a2a1d4c6952baa2a22134ca6904d211ac54584a30752296424c8ba9140912661dd822707222c221d4c3bb0d3641f44568ff1115e0b5c04791e3150a0ea431f858b08ee28140d895bd0b8511ae13483bb06d219343919691140a173c54485f108d6162c52c446b844e29a434889eb15d109a61b48a690eee28cc13481b10d4e1b54545969103ca15ec1d58e9d0932579c5438a5908d61c047268a768dab145c53b46998daa281433fca6909462a2c33f869887532104a1b857b0752162c53b8a59139a0d2459390d7150d19fe3898a850dee1a741df85450cfd1c4e8ae86352c5e4b0cb5046d595161b541208a6904e61c9c3898a848e4f023c74b8f890eda03c4625819a8e271a74251877b0e2622d43cc88b30f2e1c9c5238391033a39a2393c5b1264215ec13291ba8dab2c44519463f8d3a18fc36a88b08c7f16645ed863f0e462a2a389ca3316222a2a36aca050fe62ce2134ca8f04d21664542858914ee5a4428b8a8a8d5f12c413986a30cc202ecb3f8a85034a277a34ccba9146519de84b8a8e8ce742dc08a46718bba066a326c3a903c904a69568129002d191e0d886352b2d190eabb82108c8355dc79e413b889604ea300c6550d811616300807b0b09095646782550d85059e0b384168c63138c761426586a2099442e4627880a06c205fc6b3017d18960ac90371e7a03949f5962a880b08b4374426fa092083c13743d987b217221f5c14d23410aee20285ea84ab03a43f0403b8d42141401d41c38de61c541dd838f059e0d341a382550ff202048568625028e204444581c307d65a8406e86410575189616783bb071e19cc3f446238d961b1c1c893848c3b1bf4346839d23e90cfe33e80e90bd909a6167838f067d006e00d82688403006c10041ad803606b230ac01b12dd178e00d85e28c1f006c30e4607803619c2202c01b0809066e00d819a84a3006c12844978036125a021c01b0085180600d8e50882b006c20a437b80360dea184c01b0611170e00d89668b83006c5f54585803637d22c0c01b1a5908be00d822e8abb006c6a9454b8036352a28ec01b1acd146600d89aa8a2b006c6274479803611e2284c01b12e513c600d8c1689cb006c4e040558036015204cc01b0131134e00d890489a3006ca45401980360062263c01b173d131600d89948977006c4c841158036045225cc01b130912ce00d897a893b006c34c448d803625d223fc01b12e111d600d896c88c7006c4b5444980361f42221c01b12c910be00d89608027006c009441f8036255220bc01b12a1104600d943e881b006ca4743f5803625221f0c01b0c450dbe00d894686cf006c49c434b803624da19ec01b12690cee00d892e858f006c43e4213803624b20f3c01b10f1072600d892a8357006c49441698036249a057c01b124900be00d802e80ff006c03f40698316384a033c6a3017101966f48abc80c71bec2bf8b7c80a33ef45e58fac809f3dfc25a8f7a809b22c4b1a404b8d4e1312010c1c9260222aa00fc57b0b8100766c384b51e1d006e0328063034202bc00d801f03ca245a00dc021003e245c031804b009a019c487801b11b60f2c1e681b1123a0074461806905960ad45888b8b11a61594990401d8036236c16f80af003e245c025804d04620e2465e8065009e013403394370eea0d9c92c401b86d2243c057801f122e007400d816924ce0142057c021003a006c816833a80d3230c031804b009a019c0d882cb056a2b72028c72d00ca018c025804d00ce01a40f38367069a3532010c06500c60684010801d0036012c0268d5e8043007c48b804b009a0b1c2ff802126425a4419e4021803e245c0318051009601a42b585650b12162c27288fb11c2239c284819d09d212e200fc021003e012c026855d19650086028804b003e45ec473804d058e2bfc00e801b02d206ac48e85a5003e0144027804b06de456448381b1017636b421588f6803f0b1c028804f003e0d2c483401f8356247401088fb0b221d64025804d21be22b43ca801f0bfe0ed40578fe911c218542c08b8d250a031c469838d0726158495788da815f06ac2d7401f804223ec2c881ab123a437c4568795003a006c02581690ade02bc47386f5003e06c2057c6db1fd2230c470858110d900862c881ab123a012c1f08ae30aca239c47b836f120e54ec21581ab123a1a6c031805100360084458883307ea243c0dd80af11c211b425d84e7042637842f543f5915e21242158ad511dd0f861f0836f120d0f861f088f7009610ac57188e687c3) (q (ReplayFast.packedGroup 6 0x1ac0298002851f098c7b381c71ede042475d82590626052c03541c784c63d9ca218e8308b63aec0b69365038e3662131cebb051e510c74182631e6e05b40b793651b323d6401188bd07ce002a131c28f2886098a147c14b1ede111c75d804904b201ac134cbaf1d0605bc14741259e6e0814092406b9ede37bc03581478a3609a47b8406b9d7600d479b814705223f243d187c100d50a4679b81ff1e0a0cd431e4125824a3bba131c263051f0ca47ac426983360082131cebb02de3a0a12cc0df01ae03447b48d25090e3662084c45102124c147b4424f9bde16c42ee942b1ee107c626581cb83063dca0cfd2a104b2130c16093e2827f037c06e80d11ed23c5c6cc94692882126c12c84c3051a4f8a092cf3703fe08241068f051e2e3dd4a46829282070124189941f1ecd00de2308125006e040a092cc9b0ba63da422994811ee9040e0928e40806f06fc23081512886156c74194951d76072c0818def027e00dca408745033e0c9201bcdef006e06fc79b8945062a0814a1988d12455040e081901b05f623f2092c1bf08c2525475d812b03e2055c2ad816b1d06041417d8125011e4dec3a58bfd043e1fea0f8c461292a3aec0df81cb03e252040cf817512fa3d620f8cdef037e3cdc4a283451335072e06f80d701a23da46928d990942072a0eec4b1096a53046cc4109888e11347b383fd1ebd029e3048109014e3cdc1938f59065e1a1433c8e8303023902084c609042e040c082810926fe0a441478d06814f00641a480230056102c10b85152c4a3c5413180a70d763da2053cd25036a07742fd8f150482029a0f4cc73260d076e10d860b0881074609b8035008a111c49841c78056508a0dbc98d035706ac0c381831aa106ae6b1818d1c150456382894e80f317f44604021804201e452483b903562a6408a8a07150a256ca9d411583562a6403c8a49077200846e38115036208b4376885914b629ac34696a50d36169445693810f2a0e5c54a894115e106ae08a812280f304540d8807908fa1e4203cc021022a06c411b885b14b61a34353807914d611b40db80b5038e2a641e096a50d3616940d588b1115a49fc41987952702250425e8a951522139c2fa8600836f04540d882370d4e00840db83cf115244041588a85152a281c0f188c1114621c43fa88bb152506de08a81b1046e216c52d802115320f04b5288ad0f2a2f5453c41ab822a57840d84115822a0d4204bcdbf2382032c04b8578822b076c0db8a490042045451a86fd073a0b7c39281ab152221bc481840103d222b43ca8ff90ec21d8c503868d0af608c40e88a5b08ee23e40b3857483d3076c54c869d077a2e6454241ab8042045451a839d0dfa076c54c869d077a1a1c8fa871d150904560ed8a99036e292403c8021150a54ec456879503562a444a0811524fe1b6c2d741ab8042076c54c8a852a7622c43f680790fb60184503927f037e3a1208ac02103b62a640db8a49150a54ec456879500f2250490a838d24fe15ec7e381ab02ca1c9408a41db836e29240e3d50506a106de0108a85036e2a6434e8489162a18a43438a07146a2a443ed8350836f0da403c8351091a2a440db8721011e0b5c930835d038e37dc275895f049a0d0c16d8ca8836f00843438bb11469069e37081b0823316942d08a8e8123066c2f5408b8eee3362044d2ab20ba2ce2010c079152d0026022820505e62db4002930f0f8200245bc401180422a345238011151e0224545848d212e2a1c0d8868700622ec45198057811e071c02b408980222a3c0918021151a1cb45238011151e1a8c0448031150a04645198281150a144428981a514ee09942aa860f033a15fc76985670171022652383b70452008454686f1072628141d8868f056a24ec045938b059a093c519402180222a3c01081b10d5e5abc53440218cee00461818a8b0552291c47888f500221dbc812808f150e070c519401186060bf41548a4707560b5c0088a8700422a24aea91d10c964e849d490a8804309a4543808905d228141c883bb1516128c11386a5096223c447a8695213a220444494390c464bdc456888b06aa3fc41a9873106da111c16982d1034e09cc15f8091004217a41888d191de20c0412a8d82834f281425881b10e4e39a434c85b91509024613982bf03d217a43f187a70f7a1e4c60f82b91a1a035c40b40898d4a18d483d91b90d7e1af4b43915d042e03d416593230dd251f42aa826515120a247884011811e1db45458a0504d21a9425888f111ea17ec0088a8908660244044863526461afc35e90a901ea190a048c1f103b606dc756408991aa1cac1dd84a3011222344458ff11f9e489caf8816103620244a9381a7086a0706289802e81131bcc04788e30e620d2429d831b04ca196c0cd40118d161bcc1c883bb044e1a5431b909d1fb650e444088ad07ee218c7f891d30c06489c1b6842d0382022416980108607291c17e8a05055209a4352872303ca2a241d586952872218c392926113ba14243dc8635150e274c53b868b13dd0bf652382a904d21a941dd82fd0e460794239864d15120e3474e8a59191228cc38d909d150e1e1c04088b10d121c040d8914527ba49948b642fd896219fc31342a985fa0ea43768a47151a1c241c983a905fa0c0c54586f10776128c36b82cf14660b343bb81b10d3a08a424496bd0efa) (ReplayFast.packedGroup 6 0x176371850a80b30dfc1bd405381ce1f62024c4310dbe1b9400c874a808f00641f085e0807f168c0284039807238fc74081811ead00e609c8e7f031e382201bc4cd0faa0cfc26140098f8e02c2001c075131d0006004800100723aea000c009019a00046cc80d5019e034c7b48d251e2e1ae43c3849b10f5000633280091a4a016406d8f6900023dbc03e80031c8237bc07c814f1c3e093c0d24009806e000c3fd932f001100de0008f6f001200dc7b985b71ed216e475d80031c8200fc0f880a71d0500fe0018e412982060c7414037801216c4000814f034a4662004c0011ede000c720807d1bde00fc7b380090f964c72004c0011ede00fc7b3807d1bde002401b851b1ee2000c7208837008e3aec0b58e830ff605d47ac8c430016037c0e8819b0c5d011e0008f6f00fa37bc00480370a363dc40238f690bba0082023c049008e3a0a024c03f1ece00047b7807d1bde002401b851b1ee258940018e410092174431781d102fe04942458d988093000c0e58e40808f00047b7803f1ece111c0ee84ee807f00047b7807d1bde002401b851b1ee258940018e4128fa121424f84a51ed23494228803f004217447b981831d06011c3d68837294613b46cc84b12981011e0018e4100fa4c646f7403f80fa000401b8f6f028e37ba01bc0031c8201f467c8dee801300047b780031c8201f46f780f9026e011470f85311ece002408d87c1006e5114a0e809f1ed100de0018e4100fa37bc07c81370012046c3e2881d0f8220e40008f6f0a623d9c70f805d0a9e00dc75d803f1e6e1cbc10481ff08ba3c5c78284cf008e0a2448a403f80ba07e40ac803f1eea082c78b80f125ca115c2eb85d11ebe3da404e8f70807f05640018e4100fa37bc07c8137082a11747b48b450822366469280a129323dc2004c0011ede000c72085311ece01f4b12853f0012014c54a4037832e00047b780031c8214c47b38e1f0ff605ac0ba84d51d063d6401f91c0801300047b780031c3e01f46f7851b035a3dc2000c0dd00023aec02485b10006390403e8def026e00d402287fb02d605d40bb8e831eb23dcc0518c430b9a3da40058f7101be00241f387a11f92024c79b88370f82147c0ae80051ebe0ba4230803719de3bbc7ba821906ae038c2488d248013000475d80031c8205ac74180a31ed205dc7b987fb088a112c7b3941f1ebd000606e85b10006390403e8def026e00d4022815b0bbe17542ed8f691ee63dc4b018183031e03947418f59118a1994a608c43053e3494258800b1e0a036c248800103fa017c7af844508a63d9c7ba93431b6e3cdc77782470011037e0fe82091e0a0c9c79b40dd834a3aec06bc19d0041029e0018e4129e6530446284cd1ee61f540c78f5881473aec0018e410ff605dca798f7280fb01f4051807d014e3da40798153000639040c181a31ee5029e03e80031c82029c74180dd01ca035a06ec0dd00fa054c06f918b014e1e3c2b940df82a6524a06ec0dd000639040538e8300fa143c0e540dd81ba3dbc2288d2501b63dc424884e71da2029c74194770f66206c27684b101be3a0a01fcc7d053e00fc00540df80fa000c720934b004605fc5c48d9881bb029c74180031c82199406bc17f1b3103465b483fa814f538403e40a3a9c23a0a04fc2a31ebd01f6051809f1ede01f475d80a70aca3dc42df8020814f027c0cd800300fa027c2f594f30ff5028e7418ebb000605ac720409f9d76000c720942502d63a0a03ec0031c823aec0bb8f728093037c0248f6880a747b4863882f25fa18ac712403981ae04fc692400380723aec0018f732c4e05f40b88f591d06310c328404981ba035c06880491e2e34946cc84f3033d012606e80d701a23c5c6928d9928d24f8c24d828c80732c9474180031ee600e40c38d98807300e49df810f00462c9404f403f83fa3c1201ccb251d06000c7b98187007e3662001c003028a3cdc1318e83007217540a593651bde0504a4b8f67009251247b4807d00a634940758b4c80fb3cdc0ff8209041a08140928f051e2e3dd477780a71ebd014e07e8bf11ebd00e6001803900a6349406d8f690bae0faa029c039000605340e382590cca175c6cc80d51ed100e67b780531a4a052c00181c71ee237bc28d82631d0637bc07d81451e6e052403e8f670092111c9a28209040a049478b8eef1ebe2f3c2fd803880fb098c74180fb000603ac0a28f3702920534898810906264d140fc820d12463dd2029c1451e6e3dbc0a482631d06000c0a680531ece0424099814b005603dc6f793051ed201f40f4848f1ebe040c092934480fb00cc79b8f6f02925894081941f024a51f46cc879d090a539a029c2631d06020c01981451e6e3dbc0a480030092111c02988f31f921e7c3d687c10fee501c0518241090a09a40a58def2c4a4b3ca1995af1ee23bbc17485d125c601f478a862f1eea17ec782861b0c8909a60a28f371ede052422380330092014c7e487c104c63a0c983814b1bdd014e1318e830106051479b8003029a0824106814b024a3c5c7ba805307c23da2131cb250005096601091a11da1071e07588d6828b05146cc8003029a0ca47ac832d1e0a09f40d88f3d054d0516001806b829a4d4a029cf5f2c4a2422001d17d1d7609a41318f671d76096479b8145038e3dbc084828f09aa507c6d892f902963d7cb128f691a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c4375814712be09b49cb857b02ce168c665824b13fd051e0dd857b2d222694b3881470b46059a07bc0b10af65a440dd872524c205a40b5835f06c2107c0489671025240dcb398f3d134a169c07280eb0e061b146a4916701ee193c3a181df033e0e341d983af2a96043421790bf076a05dc0d1c1b114e62a945318a9f017610ac2078da2833f09b462e8afa82d71d3c0dd857b02d617ac27c86bb0e4a34ac0b4859124c25a44b388bfd010e269428683af076a246c152928b15f204ac0a581b102ce085438e88af109214dc0b8c51b1be505ae392874d0dde1d3c32781bb1a56532c218816924c202c42bd96910bae59c40949673134a169c6ef816b0aee352479e814d17ae0d0c1da81e3063e0bbc0b881778b065764b26909f14bd05c6539816712162a920b5c57b1bbe2c945eb834312360c7c1778afa82d3498439280b10af65a440dd85e10bca374c28385052bea0d2c02a874f08621d34327865f266a12ec4a981532ce259cc5eb83431bbe15cc48d831f05de14b20b3d5d9155902c64de81670376018432a85530aa2174cb5c854b042e2774058404f809e36820b3c1bb10de15eca9081499bc2107422f85e0828f05141c680b50aa6179c59e8f3d016a5424b4881bb0d8a5ae43279395199629745318a5714be299437f9186828b02d42a885530a0e107c2e984bb028a154c25d9629016a5a442a881bb0aea15c49818de90b0208648a883b2828b4bbcb48854b008622540678145028e052c57f4147981214720a2d425288630242f983ac827f09343c7873b2c5215da09cc36f0d9d04be1d881d30765043635393dd084212ea05ac5890bb609442e685d90af615442a9853b037602d45408a8d14c604bc286854b021902d609c85db04a217642e6857b0aa2154c29d81bb15022a34531850d0b3e0434539855d0a9626a44f181b1141e2a7c05a869d077e1bfc2078d9b0a4220fc3f841398bb609442e69509155904bea848aad15022a345078a630e3a1434086855d0362225c34e9271077e078c45888af123e1fcc4248aa51b3614e405a83ef14e50436b5c86c50c322a7a01dc5230755003e013803b015a1bc408680211466003c45788ad10821e5411591ad0c6a5a1c516400f801e28fc08680211466165401d87152512437c3bd8a390d3a06c41e388bb145504360d78026815b28f40318589004e58ec8d34063804e003c51f8021146600ec2a1871514622bcc2be84df145900ee51d803b00c65a4451e4063804e00ec519800f147e168c51d806303aa2b8c0dd85a709f251f4a348ccb1459018e00780ad147d00ee51d800f147e00ec51e80ad007628f401381d515c606ec0d68251135228c49ed8a33145a176c51b806b081e3e747cb852f1c95009e0868a3d004e28ecb48803b8b12018a013c027145a28bc0078a3f007600843198a308203112405b403b804e28b40868a3d0b121db436c86ef14621c2c51b812f0902103c34485ef001e28fc38a8a2f08da1a6c3aa8a330b3e143429f8b4b147200ec21b94ad0c6a44ec431886b1f9e211c43b87a5108a58d4922836b020206cc16a85250f860012097c027145a043451e85890eda1c2c51b86890bde28c43b9838d145e003c51f8ecf218228cc2c8850d0a7e2d2c51c86a10ca60de41118bbb1455009e0868a3d025e0084a668a3b0b1611dc517876d2cee3b3c0138a30825f003c51f85b1033a16bc0dc410d9466003c51f8a2f025e0084841859f021a28c2097ca2f1462003c51f87590df604bc51696732b6904be0078a3f0b3e06ec51d8f7d0a7e22bc424853926de28e2092cad10001046e2c3854c801f1a8c08d8a2d0dce425c3c48729036243f49d28a2f053a06940079252823728cc08d8a3b134a542424680210b5a28dc51791e71461046e5198729274a00840d2800f0a86017a056c021146228cc007879a80c71c8c51c96910af628c40108a330a7a1c7c0318af3147d018e0108a31034a003c519853d00be28eca84848d276e16b451b8a2d23ce28ba02fc72d16bd009e2b2872d0b22017c51e87110236009c015802d083211d45b08e0509ce55340108063147e1a8c23c8804814353ac2c6405f88ee04bc51f870b146e159439685910db23df445888af10e2017c01380a10ee642eca5b83a7015a1632050c8410c5e0284092412f8e5a59fc0d2800f0c5e2d7a08dc6dd201228c439685910dde046c51f86a32cde1b9c1328021013215fc90c8a2a823728c42c886d91efa22bc08d812594725704519411b8b223df445788490b22391c519405f8e1628dc2fd872d0aca164436c847714621c4402f81250a06046c51f86a30ffe581a092c5fb08ee129c9ed9485295a28e442b8a328237139c28080210c5e2f6c4598797001e172a086c8ad0f2a22bc41d86fb0afe18e451b810d147621bc20596c714650436456879525ce15fc37d88b30f2e16c438a862f07b104262b080ae8207560c23b84fc8167475cb4880b281fb01dc03a80f301e23ae2059d4f92aca02cc5ca86c500ee01d475b40f7a72a57d436240e38642043206fc08f0d02314a06ec2130d89036e06486a50bd903562888408819f1b7c6f840b183b245cc016841d10dd029e0478584814706ec697405986e60162029c4d900a50286379812e813f05a40b3409d8f1e237a049c5d90ce101f617180290216388202fceaf2bb5) (ReplayFast.packedGroup 6 0x7d48ac416b8eee05c40d2814f02d505c60d286f1032e1ddc1a4814f16160e341cf839d001e1f4c16c8159032e1c541a48feb06b206c4887962f115e21043998635083e26d46bb8389017205843528bdd140105ae1a4819716160e74007808f073e0e3437881590e2a3fac0d8962f115e22d442087990e660fc431a82b302d64844067956f065610ba0b5c2b306b20d2450492c5083e282c6bb92d720b101b61a4819702d2003c3bb87150e5a0b5c0368c9307da2c2c6d38815153e06c442086f3258a1cccadf8aa482d30d1c528839d161501b60a78159032e0d245d481690e2a3cf481b816b01e62a7c9628aa50d42189436081b10c6a01b4b17416b82b20d240a7835917523cf438a819716160e341c983070d0e4b14526841f0d42189436081b10c6a2134b174169955219d4b048a9c82ab49042789228829f0f040aa83b5029e06c41db8a532422443c50882b50015053e66c815506ba2aac1da81970692187cabd952f2516053c5568a11071a53043789203114e1e641f982b3224105561da8cd9028e55e4945835f029e53046f3801d01e20cf20a7c1590d663cf481b80e520f1051e1de81b0824b0ebc0924145808a00d44f8413f854e09d40d840c586ca031209ec2390171044e2d38112825f228445791fa822711f42c393d72326433429584f30956548404681130836192423a8403046a4b1a086c83d10763f3c45091fa81f300743a7407b821a05fc0c1807b1a6a342c0a78d3c80f703e469d815b1a6e054c03d851b1a1901ee0ad812f021a060c0bf81531a16343496787c5103a34f40a6815b026a01ec2288549168a1d72097c5bd1a6d04360a68d0e81f305346878183034a06b469e40f7852a1c5a076c1ab031e06440c48d4681c706440c78d5681bb3e0c0c68d9c819f08c484780cd846203349d39515034a03ac5598b8106fa033c1a186e301b9033ea2f81b5019d03768c981a4819f370c067919281a3176c12840cf9f8e105c2b49520819b08c413640c18b760082058ce5d1db640c40ba8c431f0901962b580a4809705c46fe400d8ba25a4400e87250e9a023c0948043037600340a694bf007f3cf46a4400d8e5a5a443a784310c9e197c695874d011e4cd465d8341007e4e9c48d800d1c2209ba01fd4cb0aee35242fb861280732e7452b401d8162007481b80e515c500760588159034200fc05880f101ca03042ee803900961b143a1873d09d61cb43278605266a5ae406681ad2a1201940dd80cf02321ed431a81ad0b623e942d58d43027a034406e80e305ba07440fe801c81c73c7c7d08f0b03fa1144a5440dd8d2e10ac9e28dad20e6062c4578b9881a306b42d88fa5272a0a146f28bc7160e1e8c21582b71e3d033e06081ad2a1229d422780b101e203042ee86c50e861cf4275864f266a29a40d68050807f02c407880e50182177401c804b0d8a1d0c39e84eb0e5a193c30293352d72033403a81ad2a12056403281bb0b62033c5dc803f1755033e0678b1f1bb22f7a067c7b50e5a16947d285ab1a8603e409e80cf06ba1a04a1a82851bca1e8c4d785311e3e07f478540cf8b4a0b9201cc0b10182177407880eb035a1b14191889d0e861cf427596b922ce0d74193831f04d615a41c583ab13f600e2060c0b100ca010c2d880cf0a0e03c407285e10d8a104c0608323113a15b430940c181e21b14327933501ca012c20980e501e203340ac872d0362030406889210ada038a068cc8b01a238a46c2817f1ce903460fe82771b6a36ac6a081d11aad033e81b80b1819e0242006c3b318ba37ac7b58e3d1ec62bec006406580ca024428385050b024e8a032c155274612b41b1841f05f1010e009857b0376295c032891f127e193ca3e80d10e9e154c2a880430422141c05840d180ca033c9e540658af65a4400980651501033e2838505069502c60768b9c80cb15ec00981bb14ae02c44d28a7d150629dc5e18a6700ca11b431a80cf09ce1b32067c1bb0026295c23689a5150629dc2cf86950e3e17c434687530af61b14310877b116220cc42a84bf04f606c416182c5067a0d9c570874e816313e435285a703aa374ca90847b087501960098a77134a2a0c53e89b314cd010e362962900c9004e05881bb01ee57942a885530a7615ecb489671134a1434009854b0aba010c1c683b3028e059c0d8808f0b22169c1e0871d0d3a085487a88af109214d4466842703461bec06840438aa2154c2a58f3d037615ecb4880b10086033c3a0873b0cbe087c3f2830d13c2078406e40cf837615ecb4885531e7a010c2a8855d0a96033c6f48ffd21ea043410985d3042e15cc18b944306620372086cde91e7a06ec2bd9691016237eca5e8577066237e466380ddace631ec57a408787c60002021c5530aa215742a5857b2d2206ecb38850d134a02c4af2853b00861cfc3a285e713e616442d3816703620f0438e869d042a22bc4248535119a109c0d185830df6588c4ff401381ee05a4009808717fa402c3a380dc810f03dc2a98013021a13940b4857b134a02c40a286c51a92459ca40873b297a021c1e982df06ea55bc1a18af9063e4be4135401382d215ecb4880f70aa605ac5fe8087028a0ec462b8d49027e15dc009812e82d715443a386c50a0e0d2a0b4c1bb0af65a444d29671016203dcaf285510baa177c00186c51a92459c26894810e76)) (q (ReplayFast.packedGroup 6 0x1b8431841b5836a5abc23e804701ae05ac37a86db036e5a442b08826836f06c45558657141a0e6c4e541b588fa1a9405c804701ae069417484df036a1bd436d823b093a0fd404f812706f20e0428880b905d240943b7829b178a1b642048af5086a2ebc71041b588fa1a9405c82e90c0e06d438281e50e4a0eac09b860e836b5abc23e804701ae0694174819f1d86040c0d9c6e107a506ae1b78826834709945af419f82da063e1e083b9165505b60b5816c82f32dcc0c7838a82db0f041dc8b6e8203034c4bb872121fa4edc38286a3218a12340f2872300ce58e42b083ab03be08cc06a810082d71cb402383510a8a05ac17480470e5a2ecc0ce80470e5a0ba45c18ed682d7067402381a5069a3ac207fc0ff065232b2023d67f008d040e1d589fb0001012e0258dfd18163e5a059c6a70515028639287e480fb0eac1e9916d0d4e1e1a023c07d02da1624860804702061dcc050952102925acc0b580b315ee162486080470a0e40dc3b9876d0dbe1b645928b351d4e0d02023c5e70bc235246fd815b008d05b603e81032d6a05b42c487732d662cd41d581790bd6555c00180fd00fe3ae4306957682f331244d18c4b0c1a0b2a0b6c5890ee65acc0b5810301425ad4afa85d7016702cc52b8a5914c20d344b440b381662cd466183ab01b6067c0b684931b7a33840bc8ea71f0905b6685817902da349c1ba8d10833f36a40bc816d1eee0dd4745416b8b1205a659a800e8207162459a800f2d6a162405081030b121db436e8ffd0ee60e9c1c6969102d20f04530834f153a29c42f786890b4a05ac93741698a2e0d3a081c773074e5a443b68b35146229ec47488ed14fe070c1a740a18142162423b8ecf02c259dc2c896072d2246a459a96b5132e040c12f8693001e0d3c32b83bb101a4a3203ed6b51542162459a800f0ee606bc5418a7500fa294c1d38a11014229943c688630fde047659c860d036102862c4876d0dba5accaee80a1163101f62c48b352d662a0c0d78a750eda1b7436c87732d6a2a84007836907720eac0b5816914ca1bb4aee8b19023a0f4c03e875a82d7088c11481b112b2384416093dd0d4e0954282890104d64374825416988da1a243ab85ef13b620248a288552b4244ec34f864682af195405a80f8829f0e4438a907d115a3fc491388b10fe60ad4141816d1395051639284ea826f00a40118685015d047e2a38a6482131c940f640f5a38235cc1ba8d7081df0394a608c6081d306942dd40d3966a3232060c3930de21d5c333901f287501d6157831880d30c3c0db80691ad101c633e8c2104d901be44880710211005e241802e802b0014037801522ce0b641c4801701220d4403a85b280e704dc0a2406f802a0b64002916707121b14a1294810631005e002801505b21b14930873b0e8e257a00ac06f002a0b640028017071219f429388bf023e12b418b401780de005416c816b24f600140479425002e0cc49fd807310c222dc70b86b7045e11fc82c401580de0b640b58015284a0e246258e16802b001400a85b301220d4203bc785016d005600282d9011e005403b838507124d343408683047a042203bc09100ed00560028091002a55bc03bc07506a10056002809124f6000416c8015071249fc03ac5650b750056002927b05b20c5c11b8527023e260c30580150122163a037d3c105b20c7418c806f070a55bc0b48d6e80df0b6418e816b000a01bc90890592a5e0b2c33e811f00ee22fc9d0820f2a8602441178565018101be16c8319000a023c03786810ada15a42f3406f80de46f42aa406f85b20c64002809101d20ca46218cb2800b0b6403a93c10356001435c80f502d622540cf86b520b20e2403783190652034c003861481a723e4659406f82ae04140498207036500160d5927b278201d416c808f17fa00148a19059071201bc18591770c22034c000800b07ca2fcc74d82451d89034e22f80d31b9208ba037cbfd06520ba45fa81a3045e0004005944707ca2fcc76b8dd51c4e34541058455008a0364037400583562ff423380db036a0c2c00240d38a0e053a002cbfd05d2000400583e507ae37546bf8ec30652389c00287c10f5e034c68a80ef029d034e0698ab8836b036c0d58bfd0442119c9e082d9063a052c26385c10a0e16bc65941b38bca08ba0d5c0f3206e06a444f40e98aca069411740dba12603a437a80da8347141c282814e833f0b6407a816b1c2d063e11e802e82af15ac117407580ea46f416c80750632057418e8219098901d60ab8171098a0b649af807502ae063c232814f17f9063e0b584d282e31c94126416b843a23720b4c2172569053e1ac835b00fd01b60ac8f3d0eee06940a7816b032e1c541a4806d02d20fb44088fcf20fa1a6c0b88f89148505c61a483ed10223f3c38a907d0d260d1c0078b3501261b0a0b4c06d0e5a55e41c6926682ab0e3c007406d8eee06940a7816b02b2065c38a834902d201b400781710362369c1c68c9302aa075c075827082e30d243bb81a5029e065c0b58169001e01b40ac817102aa05de1d8817682e303ac0b8953902ef324c0004171860a45b41d8416b834a1ddc0a7816b032e1c54396834902e23fac0d8962f116a1e641f882b52af20acc93d8a0f04622acc136417182d605640cb87150e5a0d241c68da707da06c44088fcf2af24d4c84e83a5154a) (q (ReplayFast.packedGroup 6 0x59e0138166824b009c0924129804e04a20e5c0270c2d071e01381fa8387009c12441b9804e0fe20dbc02724fd06d60138cde8357009c65b41a7804e315a0d1c027217d067e013891a833b009c5a4418f804e24ca0c4c027085105f6013961682ef009c1c34171804e39c20b7c027076105b60138b1c82d7009c5874169804e2aa20afc027141d05160138a8c827b009c5284137804e2a0208dc027154904660138a62822b009c5824111804e2ab2085c0271641041e0138b02820b009c57e4101804e2b32074c027153d034e0138ba68173036489640ad804e0eba054c1e716e60c241c5848109060b9c01740a5804e163a04dc2ed052e05f40c48e6e8083113c08c8a74807700dc19b401786ba026c0e780a518a60e8c0208523015200ec00b40a98e4a023c84c936c802f0f4c00b86e0808301049304017880e144c00b404181360d740528c5304c2073c39282d7011e155c22c80470e4a22641a18041041e0a846c540a581360c444a6409ba4c20d7416b8171063500e6025803881030b3c3a988af115a22143ca966c80ef15fc2cb921880df046c1124067804e0eca032d1a5254a17aa02cc02714e5015e013817680a311f42d381a6808f19e49b2403ba12e015a01bc037054900ae06b8ed4804f009c9e0802b01360162013c051008e035c0d28027191a011c0d1402780b2158c2bd875900a202b40b5859100de011c06b80270056019427385af0076019c52782650446171c40589da80cb162c3ac8051015a05ac037804701ae0694015806514e229842aa826509d23b32032c04700b200ac2d780510075016602c81e5005601bc0408027008e069406b807700ca02a40528afe8153011c0d282a518fa13fc2dd40a58e0a0512050ca75154e10ac54740658056009c02381a501ae01dc1ba80648103011ca84808080ef011c92580811d81019602883ab01a615ac02380d7034a0144013802b00761b8404083d31d8101460478027008e014403280a10eda0d442aa8561033a069413282d700ee3af2050c0a100cb014402cc047034a0d4406b939f008e0734015855519e60a1c76a4051811e009c01580472d2249ec0d280d700a216bc0408ec107a61a9c392806500b1020667989ba80cb159c25c4059826e02e44028239046a02ba028c047034a5a4404786a30e4222a4a8484eb04aa346a01dc7050e4213ac9db802b11521a8c24687232d225424b1c81df12ee041c2b080d50202016403340278056011c01385af0075009e01386dd007615843b64027876a22a4028802b00ca0a04013406582d60ee4527405180ca1d641d2808100a202b2040c3b5035600ea032c065011e00ec04085650ee1020603283b5247a0202050c02b0137011c2d7408181160ee45299097028d019601581e5004e01460b583c1028e425c555403b808e069401d81e506a219bc015855519e60f041438bb6807700ec1da802b00ca1b743718081013619ec0288fc309c5026e1da803b00ca02040f585110a261b8c3c584e303e61a9c09e802e8103011c1a885550dc61b742598439034a0ab2032c04700ca0ed499284e3005612cc8e0807d834a198a032d5870c1a00ec015804702da063c46a81a50c0e0d4421f8cf30782067476483b916a629342158b6280770ed40158705249600ec271872500a204dc03e85710af21a9c032407d89c60ed401586eb03d620640f183c100fa0ee45a9407d808e0ee45ac8a4d16d62d8c215871f0fea33cc425901680a31a0c33d848309023ebc22484d70a2602da01dc3b50966209c2b49690805711f4028803b00561a941bc402b82d20144015803b0ad21dac39285230c7624f41d5406f808e008201dc16900a200ec7fd802b0ed61b8c275804700c70694656403b805605a4028876b2d5e11f42b0806f00c601f40239019034a17fc05480c32bda1e4401d407d82a20282031c523092a018c1d5406f805601bc0b480510ed600ac2b08109008e069463b406f8e4a0452015c16900a21dac02381a500561554037856104ca396476b8e8f066605bc7c0406f808e05a4015855506a20694b57858b08fa20c42dd8ffb07ea4bb403783d309c606d2037c47d00dd00ae02385550055018eaf683d2805705a40288565008e06941a885bb08fa162c03196af0d4a13dc27d809b00ca0de40158111010202940cf83ab036a096c03e40a580fe14646049184810305a4028876b08fa1594032813702160de4023835100c60694b57815f065606d41ad819e80c7041435280a480a301440319267024d018e0f280470aaa01440a581a504ca3962028c051008e018c2aa405181021d640db80e9008e05a40d280810eb202b4629808f00a215942b084710996037c2ff4051808e0d44132805108c600442cb8fbc80a3011c0748759010202b4629826506a206945d7855f16ca132430f80110b2e0142074c06301d106de8de80ac81d305a402381a501021d64056826518a6023c07485650ac211c4340865881d3011c074835080c7020402391bd00c506d67c08f870b723b0a0d3c5750ae2144c402416982d202060b581b501020e341c781e5149d02060da96af008e035c0d282e908fa02041e995ed075607942aa82651d6902060da96af008e035c0d2816b05d211f40db819f1d662aac5278657075602040d341b7836a5abc23e804701ae069417481e50756) (ReplayFast.packedGroup 6 0x18d4920964d14da40242cf85390dc60dc454d404f80560e4c0d883a10d1a0edc045802114c214041e98b5100a257748f68a710cca013a045c017025e00ac2d8839301ae00442cb921b14fd01be0d280d71d85005e3928016809b1bb452e401780ae012401580170249012600881bb008600ac3ab806100de012408c80e9011617bc344800f015a05541678701009a4464088871d012e176caf28fe3026d025e2f781bb023200743a786352ace04da026c1bb02320164236804d0362025c08895090bae1754006404980de018400881bb0056012452e808b001e18a44d28aa08117023c08480a6809300ac1c9804900c206ecb26806f0022010c48988a310e2022c007808f0212029c3a6874b14aa4bbc2ea86350c9e028ca8481e6821300743a383630aa24bbc19d86c48117010c01583931226226c80988a10ffa228c3f6914500c206ecb2680110c5238340e281b10116269450840a780c206ec801874d0e96176c977865f081a2e72024c4f9223201840dd964d008600ac1c980a31542244c45188a111361fb43fe9013009205bc50881c511b2003a024c6a509f2446403784e51c221b0c0ac814d07a601241a040a38056122402b8e11036101be03784f90122154c272805680df018400881bb008600ac0378a5d0232295434386f907261d9c44d8fcf274a393c532406f80c20044015806f00b211b407485ef0d1201340d88097134a044204bc46d0d36167c1dd9635116251fc0af8e1127ba139c31a864f105a046a026c75704521a7c1db89a510aa013408840618e0e0182037c04300561a340378097036212244d28a74812f00ac1c986a70a1229b448988a3228a015c045c0a32a564f72037c68d008600ac1c9800100ae1d94056889b032606c43538e1101464f74210821b0426029a030c1bb10de018432a917f08c21d2c1ee920705fd00ae0158021012e01bc4d28a5280df022c521801100de420a068ce1107a502fe0218fbe8117025c0158021069e4464529801101a2043402b95570116168c2d38f8702120f4c02a94cb064e02fa086c0d10056008408685a70bc50346086802b0042025c09e80d10b4e3ff4a9095ad09ba144cb53410d805613e40104097805600840d78a4f012e294c38a8a431f4e01be4568795027a00ac010806f14822f545224097948600ac01080110b42048c84b80bb0b524e943718096805706ac0868a5300560bd4527402b8356043452980110b2e16b401541ab9486166c0868a53025e293c39085b1069e04f42468a4b0022035c0da81e4825f16c4008854301ae017e0d2805e805700442a1872d0b6215540d2802a821b04f42d88a45036a1bec0df80110b2a143429e91fd021a4034097852109ce21242059017084e071c5208477035612a44fe9441248e594c44d94ab1485071e52280110b2a06fc09e86fb0b6206d409788490ab21e6c346817524a106fe38e8010835704f452286fb0b6206d40d58a4f00221654286853d021a1484376840b036221bc34e8a4b0fae094a0d5c715027a291437681b10356292cb4c863883571c5452286ed036216c40da834f035622bc1e495f083574f3c008406f835601bc52941ab80a2290c00895dd08ee04f40dd8a4f0de20d3c2d19083115e22b442488410f2a06ac49d894113fa292c522853f20da14e431a8a4d0d4209720d5c051148600440dd8a4f210622bc420883b071a06ac0e340518b0e1a9402841ab85ae04f43788b610816291408bc53f2aa6143408b852482cf059c541419584520f1434e877c83130f3c096c12d0b521e2c7e186e32cf904b60d6932481fb17840ee8505087903ae0e891c10715033603380270001028e353822d1c2224048b6408d80162aac088808d001e0e741a6800100ce02b4af081b1077a04b2046c08d0312015c00082d7019a028c07980eb22ce09aa066c111060a0c440eb8aa103d6200a051c08d05ae015c0c48001034a0abc81b81e9063606ac45181bf03ae028c8a28aa114ca4a44541408d801602341d18a11056a06c411b928b034e43fc0d28f892981023616c8111000200141cf8d490d8a459c508842326ee0e24066826d22ee1a8407e81a5035a0234411407582220e7400782d7073e28440c4838d002a0b245708074825b044455586f1025a284415981e9114221045478657032a1ccc0f5c63510e645520f4c1e9151d04b6901839f056a45e2032d28b00c901de32b8aab151e14fc0f488a110823f5c007906d0c6a000408886f1032a0e8c550915514a62d5453280770d4204b401041e99556044446089411422065455041e7a78a2a9a0cacaab0e320444541853f03ce003c3e99241031218d483688251c36224c532857b10e20ffc325888303622a9c050819483cf2aac541853f0e32044437882e9073a3f5c000888d111602b43ca88470462136c3b18a65031e1b442808a7500824e8429c8aa680774f7402b401b8d4e1b8411682c11c222564240848321260aac01d81f30035079690a88a3114a21c43cb85c90a760f7c73087488387070c056800083bf023c5fd95310c2107160e2839d044e0e5417b83db22e907760ee8e551c56396a0eec1dd1f7214cc7d141dd9c563ea20bfce951cbe05fc6df41d39c2a06346b541d1846e484a0e7c26100cd01fe234815d00fd070616c86728037070400d41cd8df62c32013c02718b9)))) (q (q (ReplayFast.packedGroup 6 0x1d404640a780760162043c0cf024e03c436d83cb23820dd40d880e1019e003c0008087016e029c2d781ad065202c2053c0a7066a0352043c00105e2021c6ea40d59d62364c781817b017609dc53a80d500b1001e1188375000e2e5c0f740a7968e0bc405340ffa8861852078c23105be0e2c06780f101fe09cc8e794e9118a30aa078c0e1019e003c1188ff7071a0b7c1c580f1039606c41de8da10176040c2c8926b115a1e5434e885900b229c47ec806f1d321aac52a81970a76140415d4103877a368405d8a7515c601ba078c0f1077a03fe0e581b081e3198c7c38da1031a2c9472440eb846220c437080ea81c3033c11886a301c20f340038fc2819f0e8c07880cf15c23cf40a9889e819f0e8c0788003034a555c3e980cf0bae3ae2078c3a30029038e1ba800480a301440718dbb0316396a073cf87030a36fa063cedb1cba05d47c240b1816213e44a58cb311fe140407380c706fe00042b78027172e0f5413640e7816213e44a588ff1966040c2b785a90365031e27c80c706ea252c47f40c789f22be40e591a4816317ac677815d0d8a087486a804306ce02c407380c681c30f3406ec2df03450036006809081ab00ec47540c589020352060c2eb02d101862cb8060816f03fc8e08cb306523ac47a5817b1b2502b61798d80814f05cc6ea40a39f5652247da409d802e118a04bc0e5177a030a029c0530bed022e47f9443018902068ee81db19a501fe7c38dbf0316397a00cc1a50bbe00646578551058e1b12038d5cd0081006604081a50bbe00641108cef081a01fc03882bc810332bc1ae80cc80ef2ccc5e38ba10b4a271a030c03b0e1d01763a3801c80a3037472240498e4a0182009ca030092284401d805109b649a402e807714b2004c38e85a32a76143456288af0a7e212429a936f084e2b0c0ea842b157d01de02e83c1007601440e692690df61d84334866b08ee044c39a8ff5116222bc3f9883b1092210450280111402004c5b0850d0dea283420581b112d214fc8369245247607dc15b834d0a4a114c070807280bb00ec02892e7004101460248a1111363f3ca9d8a04809f05bc3678066809b019c01d8000809301242d880d7007628142cb921b14050126024872900ae0b7c1e6812d15d62abc0d280d7159603ac94d40498092069406b87292b0e0f440268abb02de0672026cfeb0272019a024c18900ad00ee1ce8011001e00ec16b838d2ade05940e086e3070608c406f8015055e47c4078826c80770e74008800f073e00ec02480d7140a06dc1cf85b5142101261c6839f00220e7400782d700762844502953b115e210445687951076012437d8bd513fe06ec5b08a0d0816045a024c39f140500ee047838d088500c60188e6b1af6061c76c403199b63592015c2d9011e49844ee872506ba02740238655047e0d0a00bd56f071a0084018859d00564a2c0d880170afe035c4218a02805700842ce817102be00ac2a0403185b2023c01d8031022100ee1c6928b036200ec9e0818e80770084ab78b5d1406035cb568a0480631ca405b85130a220f340bc40178042005c0b8815f00573804935401796ae22b43ca92e72562280a008c02b0062070c008802100ae012401d80590056005c0b485430b26013408d86a900b2080c0b881a50cc206c42aa86b0809b1c6429480e9248218d49e28b9310e21b24abf403bad5e00ae024801702d200ac08883bb0076004402685a3251222bc45688411fe2014434a805d009200ac00b8169022200442d18051009e01642028056809f0eec94488af1092013a028c02b009204441dd801702d200442d19289115e00ec026811b0e5601440d886ad1eaa04da028c71507761a74b17814f115e22b40af88411fe2221c028405d8362053c443815f00a3003c0289240809f10ac56a8136809b04441dd816901d2013408d909d0c6e22bc420804e809b05a408883bb0b464a2445888af0fe6210402680518c6a013e8368136809b1cac01081110e2a0eec99181b104521a748a794ad03c6109ca7f886900b100ee00b804902d2044438a803b2c5e22bc42088b10fe61a740e182d700ae00ac1dd8011009a18d492080e90c6e046c39585c4809b150c38a822b0e6e1b2c3798349252a03a41c690d6807706c4024801700ae00ac08883bb02d200ec70882c10c6a139c00580110b2a150c94488af116621043cb873707ce172a024c04d011600843928048809b015c0158393009e08b403b808100a2013442d801114aa54ec83a8fd8809b01dc37880510e2a00ac1c983bb0d3647d434685a5121a013c02b804d00ae013c16086a700a200ac2d2825702c201dc38a870d115e21041dd870901820b3c007877701021bc40eb81df22da4be48f8910109c22be2028c05d00560e4c02880568103015c027808b00420b047c4407780ae013c116885900ae013c02e8aab045a216c175405d809e022cac58020809f022c010804f0b524e7c027c02b00ae0e4c027805180ee2a0a027c1b100560e4c02787152d7a05843788709076e38cc040800f115e21240ca889b252e15ec44583a10116008402b95ad002201445338057005606c41db839307420654445804f11364a5c2bd8e33115e212437887090e2a020400796bd02c2022c01095ad002201443468a570022167c804847703920f4c350805d14f90146343906d0a7e) (ReplayFast.packedGroup 6 0x1644003812b02960b7c00586bb01f2183401282cb18120332005c00b09ce44840be8781115e212400f8107022a05ac082804b248a3f4c8f6810b127e05b200fc2b5003e034c080804b004a26f4afa401f817635fc6d083e72a59001e00181ad20622be447f8043000e0052009c003035a00ec0008003001a0f042c8801f094600943bf8013115a01e43ca81991ccd007e00d8043003a3e142f58037005d007600d8043000606bc2e98553003a0064a5e80c718fa1b1402e9620801b007c00181ad035e00a4006801b0bd600b428391b502ce344a006c01b001a007c00181ad035e00a42f58011004a00c4032816719c100c607183752ab60002006c01f000606b40d7802901f2010c006864f09ce0284051401f800606b40d780290a7617542e9801f0086154c00e8019297a031c0888a8f14ca2a0c63e8aef2d722a8200fc0030ba617540d681af00621a9c00f808b005a46dc361402d8152004200fc0030ba600c401680190165005600f8057034e0052016c0030ba600c470885d50052007c01680568063000c2ea80330062022a019c1af18960322018c0030ba600a42ea801f07a600b6023801500662be200ed0312506338200dc01b0006174400881af0baa175c0068025003a555c9538039240e538c121401d82a600fca5c401b800606bc2ea85d7001a16a400d801d29c2007c0008075113e01b4060401d835e000c2d485d70baa1744006856d0036555c012856f274e5384a608033009e1b6401c841d084a00b49d086f5212a190409f401b80061744a5b814300064e9ca7085d50bae174401c4003806206bc00185db00360074a65800901de2c9401e8921006900f600d80310006176c07c865d035e193c21e801d00122c942c393a70ad6055c9ca80c5012600a40e1809f013224541708cbb0066373c066401b803e00c40148009000615a4a7081af2982024c59280350066037a001d521005200c40d780090006555ca6094e1007a03cc2ef8501172e254c81b8149086e006c437804301f224fc02a80fd00a21aec2b889210d06067c13681e1004e2bec03b401b801200a401a804103860f4c629801b02dd010601280e3019900f60d780312aae00a42f0815b0ab6010405f403580fe34246d0818d1c9100c601881af001246d44a585e30bce02d46254033834e0dd40684031996603fc004402f86ea3382014d3c10021007e01881c28033014c0464009803e005c0178029001200640c18187010e356a017c017006604b407b802f1dbd00ce00f8665001201acaab80190306005c01a93d7007a024c4db811e805300640e180292a12118c0338201008100a600480190306061c00f808f0386000cabc802500ce009c6a7934d1b22052c0ec8d3f015a003a011c01302bd006600b801f006600640a681a10022118c9df83390052008c08780af009e19ec2104033803e0024008809101cd006600c80091cbe06047c3401982fe03dc01980190a76005c01b85e08067002400f866501ca068403d808300322ac44bc8dc50532005c049800b0d8a37fc72f80fb1e96082406c80330a763edc6ff8451288a02e4039824101010066022801f0006555c00b8fbd00320cf419d80e5295e1cec3a087cf02fd01167de801f02b60684072955700060cec00c84d10012039c0bf80630296011c012806708dd00260048e94807b4f5c3694035802e025400f4009803e555c0018009029a104479e895300d6052c00b85b11ad60c4c7468dcb00161b146888191096e00d47448329066a39f473b8bcd028209dc01e813b017a0c047398e8b00b61eda004c1d3003e005c03885db012601a433280e512f22ac407b81a1026a3a3c0058e151a2239f47468dcb0a5e01140988209001102560728cd680e34e7c038408f83860b7c945801f01ca2ac406181a1012a056c1c48067004a532c047406980d203740e14069803e01a455890550dc6023a048d28b012d023e7fd80ee803f005c30a801f15fe32fc00f827915fe011c0e18463002e019c05a8024808f0544023406382a2070c023c08f06721f92018c0250199007e6568031003e070c00b85e703364d94945810f2c92219a018c017005f024c8498574803f007c00b85752126179a00fccad002e066c04780470672026a00bc01f0af2144c0318133002215e437186dd08c6005c03390990049007e0d28cad0122004424b8483005e11f423b84b325160cd406581bd014e027425981a5066a4a2c23181cf014a00c49b28021003e06c2053c47713a2468457f81330123043c0dc408da1263522043d3bf021e023c59280112ade0ccc0bb8683048501a60768068810b0dd41bb83a3004a08c406d866501d619ec042885923810216160916d2c82180418f402585be08c40438389071a03c41e581b101c2033c00786db076a009405d8a7514e2016434e871504fe1874355834d07da295429d819701ae1404048402585be08c4043838901c2033c00786db01e20f2c1b4808d0bf200948d783291955009616f823107120f2c1b4808518fa032c06d8661004a120c36286a1189a219c65683430b5e1b8c0d68576810b02146b5408d801e55e495281a51ad602140d48128810b09048588d451b0603ec13382611a1602140058ac70f52058a043c0f1079606c4067800f0db60dd48e080872af2048400080a7017635141788d9280eb)) (q (ReplayFast.packedGroup 4 0x10ac80b81368007004400b8021000200a408886db00b216641188171034a23e476e40018076000c0078777000216bc0d280211a72003a000c00f000600842ce80010d1e0044005800d242e22bc45688490f2a4d9c3b0929925621bbc36486f10af629dc46684c114c1003600786c7094641a406b83c30361002e00780030042167400584af242d002e001802100021a3c12088ad0f2a4d9c94c92b10af6295ca9b888f0155000e00580030b2206bc00082410022003c2518007242e11dc45686f50f2a06c4964800c800300040118011002f0094005c1bb00150006008800f0eee008c11888f9002e00041ba808500f9003e007802900420064547400f801e004400d802b0049006e0118029001e00ec008802b15561bc449d80230052004445187f3035e047453a400f809a00a40088025001e1bf401d801b0376010c5478a650d1a1d9c450883b00922a0c550840f07d2488c31a853b01f1006e00895e1028e06c4118803b034a035c42c8a75017616bc07a80088033018454140138112016403c8a70801b280c0448a6680170044003c003035a006c00385d3003a0094005808b001a005457c400d82a2156ca5e84691bf5002e00180190dea00ca003c01b000606b40d785eb000e53cc0324007835e000c0068013035a006c2f583c10a0e) (q (ReplayFast.packedGroup 3 0x169400280110006057c009800b000d002600680290b5e00240028003034a0054037400d80020514000800502d206bc010854302e2017a002c0010052044400280e9028a1c742d1800d035e05c490b88af116620ec4248797026e06bc0108001005204442d1871d00063f2c80b92930232109c2bd80aa801b00040a2801100520444001815f00b258d445887f3167206c499381ca801711dc37a81b0800b00040148111009200842ce886f0caa0044001815f028a1c74005847d0f2205c40d888971396078c1c68027123e00148638750801700040148111028a1c7402480210b3a21bc02c91ed2c6a24fc457811b1092) (ReplayFast.packedGroup 0 0x1005204441e08009000200a4088800d00b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33811 : (runProg 6 (evenMask 217) (s33811,get4 s33811 0) p33811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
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
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h107 h109 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z4757 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1694 65),Z5990,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R (R Z7172 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6346 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2748 117),Z7359,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4028 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨(R u120 Z2070 120),(R (R Z6698 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2955 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4488,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1490,(R Z5667 u106 106),Z1490,Z1490⟩,⟨Z2362,Z6949,Z2362,Z2362⟩,⟨(R Z3235 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z4778 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1762 u106 106),Z6090,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,Z7197,Z2639,Z2639⟩⟩,⟨⟨(R Z249 u14 14),Z3876,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1173,(R (R Z4893 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7422 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z487 u78 78),Z4126,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1368 91),Z5310,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2157,Z6839,Z2157,Z2157⟩,⟨(R u121 Z3026 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4562 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1518,(R (R Z5708 u106 106) u107 107),Z1518,Z1518⟩,⟨(R u15 Z2419 15),(R (R Z7008 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3353,Z7820,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z4814 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1818,Z6194,Z1818,Z1818⟩,⟨Z2680,(R (R Z7256 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z323,(R (R Z3978 u14 14) u78 78),Z323,Z323⟩,⟨(R u120 Z1212 120),Z5131,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2004,(R (R Z6530 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7458,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4226,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1390 91),Z5411,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2246,Z6897,Z2246,Z2246⟩,⟨Z3092,(R (R Z7717 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z871,(R Z4602 u107 107),Z871,Z871⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5756 u106 106) u107 107),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2469,(R (R Z7036 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3417,(R (R Z7852 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1113,(R (R Z4846 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1859 68),Z6282,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z7295,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4004 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5182,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2027,Z6630,Z2027,Z2027⟩,⟨(R u121 Z2936 121),Z7501,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨(R u91 Z1430 91),(R Z5557 u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u109 Z2322 109),Z6921,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z7749,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z916,Z4683,Z916,Z916⟩,⟨(R u32 Z1617 32),(R Z5815 u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2501 u128 128),Z7123,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z4762 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,Z6018,Z1706,Z1706⟩,⟨Z2601,Z7178,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z193 1),Z3854,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1156,(R (R (R Z4871 u14 14) u78 78) u107 107),Z1156,Z1156⟩,⟨Z1929,Z6366,Z1929,Z1929⟩,⟨(R u53 Z2759 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4037 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1327,(R Z5278 u107 107),Z1327,Z1327⟩,⟨Z2078,Z6725,Z2078,Z2078⟩,⟨(R u121 Z2976 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4502,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1498 u125 125),(R Z5673 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2377 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7796 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z4783 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1777,Z6114,Z1777,Z1777⟩,⟨Z2658,Z7223,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨Z1177,(R (R Z4901 u14 14) u78 78),Z1177,Z1177⟩,⟨(R Z1973 u118 118),Z6462,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2843 117),Z7431,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4166,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1373 91),Z5334,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2162,Z6856,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4570 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1544,(R Z5718 u107 107),Z1544,Z1544⟩,⟨(R u109 Z2430 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3372,Z7827,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z4819 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z6218,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u56 56),(R (R Z7264 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z3983 u14 14) u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u120 Z1224 120),(R Z5139 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2010,Z6550,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7471,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4246,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2264,Z6902,Z2264,Z2264⟩,⟨(R Z3099 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z888,(R Z4614 u107 107),Z888,Z888⟩,⟨(R u15 Z1573 15),(R Z5769 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2477 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1124 u118 118),(R (R (R Z4850 u14 14) u78 78) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u68 Z1864 68),Z6298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7302,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨Z2032,Z6646,Z2032,Z2032⟩,⟨(R u121 Z2943 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4312,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨(R u109 Z2328 109),Z6929,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3184 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4692,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 Z1627 32),Z5851,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2505 u128 128),Z7132,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4767 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨(R Z2608 u118 118),Z7184,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,(R (R Z4883 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1939,Z6386,Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z7392,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4041 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,Z5292,Z1331,Z1331⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2998 u106 106),(R (R Z7626 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4520 u107 107),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1502 32),(R Z5679 u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2401,Z6982,Z2401,Z2401⟩,⟨Z3319,Z7805,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R u117 Z1058 117),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z6146,Z1789,Z1789⟩,⟨Z2662,(R (R Z7237 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1181,Z5071,Z1181,Z1181⟩,⟨Z1977,Z6482,Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4186,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1377 91),Z5372,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2198,(R (R Z6868 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4580 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5732,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2454,Z7022,Z2454,Z2454⟩,⟨Z3378,(R (R Z7836 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z4824 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1836 4),Z6234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2698 120),Z7280,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3987 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R Z5156 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2016,Z6570,Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4266,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1410,Z5536,Z1410,Z1410⟩,⟨Z2285,Z6908,Z2285,Z2285⟩,⟨(R Z3104 u128 128),Z7735,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z897,Z4656,Z897,Z897⟩,⟨(R u91 Z1597 91),(R Z5788 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2484,Z7072,Z2484,Z2484⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u118 118),(R (R Z4856 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u53 Z1881 53),Z6314,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),Z7310,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4013 u14 14) u78 78) u107 107),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,Z5228,Z1300,Z1300⟩,⟨(R Z2056 u56 56),Z6662,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4398,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1471,Z5586,Z1471,Z1471⟩,⟨(R (R u109 Z2342 109) u125 125),Z6936,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7765 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4708,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5872,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4773 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,Z6066,Z1744,Z1744⟩,⟨Z2622,Z7191,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z4888 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1952,Z6406,Z1952,Z1952⟩,⟨(R u53 Z2819 53),Z7401,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4045 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨Z2147,(R (R Z6805 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z7656,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4542,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1509,Z5700,Z1509,Z1509⟩,⟨Z2409,(R (R Z7000 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3339,Z7812,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4794 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,(R (R Z6166 u64 64) u128 128),Z1814,Z1814⟩,⟨Z2669,Z7250,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z296 15),Z3910,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1196 32),Z5087,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1995,Z6494,Z1995,Z1995⟩,⟨(R u120 Z2895 120),Z7450,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4206,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1386 91),Z5397,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2215,Z6878,Z2215,Z2215⟩,⟨(R Z3078 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4588 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5746,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2461,(R (R Z7030 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3385,Z7843,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R (R Z4840 u14 14) u78 78) u107 107),Z1105,Z1105⟩,⟨(R u68 Z1851 68),Z6254,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2705 120),(R (R Z7286 u64 64) u128 128),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3995 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z5164 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2023,(R (R Z6598 u64 64) u128 128),Z2023,Z2023⟩,⟨(R u121 Z2930 121),Z7483,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4286,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),(R Z5550 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2291 u106 106) u107 107),Z6914,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3158,(R (R Z7740 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z911,Z4672,Z911,Z911⟩,⟨(R u32 Z1609 32),(R Z5801 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2491,Z7090,Z2491,Z2491⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1137,Z1137⟩,⟨(R u117 Z1907 117),Z6330,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z7339,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4022 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,Z5251,Z1311,Z1311⟩,⟨(R u120 Z2064 120),Z6678,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2951 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4420,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1481,Z5662,Z1481,Z1481⟩,⟨(R (R u109 Z2347 109) u125 125),Z6941,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3228,Z7779,Z3228,Z3228⟩⟩,⟨⟨Z970,(R (R Z4751 u14 14) u78 78),Z970,Z970⟩,⟨(R u1 Z1677 1),Z5970,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7160,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z7173,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1153,Z1153⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6350,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4029 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,Z5266,Z1319,Z1319⟩,⟨(R u120 Z2072 120),(R (R Z6706 u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2956 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4490,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1495 u125 125),(R Z5669 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2365,(R (R Z6958 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3237,Z7791,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4779 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1763 u106 106),Z6094,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z7198,Z2645,Z2645⟩⟩,⟨⟨(R Z250 u14 14),Z3877,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1174,(R (R Z4895 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1965,(R (R Z6446 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7428,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4134,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),Z5311,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2159,Z6845,Z2159,Z2159⟩,⟨(R u121 Z3027 121),Z7673,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4564 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1531,(R Z5710 u106 106),Z1531,Z1531⟩,⟨(R u15 Z2420 15),Z7009,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3355,Z7823,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R (R Z4815 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u4 Z1822 4),Z6206,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,Z7260,Z2681,Z2681⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3980 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 Z1215 120),Z5133,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2007,Z6538,Z2007,Z2007⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R Z7460 u64 64) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1391 91),Z5417,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,Z6898,Z2248,Z2248⟩,⟨Z3093,(R (R Z7722 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z879,(R Z4604 u107 107),Z879,Z879⟩,⟨(R u15 Z1567 15),(R (R Z5758 u106 106) u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2472,Z7038,Z2472,Z2472⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R (R Z4847 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u68 Z1860 68),Z6286,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z7296,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4005 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5185,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2028,Z6634,Z2028,Z2028⟩,⟨(R u121 Z2937 121),Z7502,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z624 u14 14) u45 45),Z4303,(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨Z1435,(R Z5558 u107 107),Z1435,Z1435⟩,⟨(R u109 Z2323 109),Z6923,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z7750,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z917,Z4686,Z917,Z917⟩,⟨(R u32 Z1618 32),(R Z5816 u107 107),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2502,Z7124,Z2502,Z2502⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z4763 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2602,Z7179,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3858,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,(R (R (R Z4873 u14 14) u78 78) u107 107),Z1157,Z1157⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4038 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5279 u107 107),Z1328,Z1328⟩,⟨Z2083,(R (R Z6730 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7615,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4504,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1499 u125 125),(R Z5675 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2382 109),Z6978,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7797,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R (R Z4785 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨Z2659,Z7224,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1178,(R (R Z4902 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z1974 u118 118),Z6466,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2844 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,Z4170,Z493,Z493⟩,⟨(R u91 Z1374 91),Z5339,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2190,Z6860,Z2190,Z2190⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7678,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4572 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5720 u107 107),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2435,Z7018,Z2435,Z2435⟩,⟨Z3373,(R (R Z7829 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z4820 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z6222,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2693 120),(R (R Z7271 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z3984 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1229 u96 96),Z5141,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2012,Z6558,Z2012,Z2012⟩,⟨(R u57 Z2918 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1405 32),Z5530,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2266,Z6905,Z2266,Z2266⟩,⟨(R Z3100 u128 128),(R (R Z7731 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z889,(R Z4620 u107 107),Z889,Z889⟩,⟨(R u91 Z1590 91),(R Z5771 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2479 u64 64),(R (R Z7067 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1125 u118 118),(R (R Z4852 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7303,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1291,Z5201,Z1291,Z1291⟩,⟨Z2034,(R (R Z6650 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u121 Z2944 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4374,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1458,Z5571,Z1458,Z1458⟩,⟨(R u109 Z2330 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3203,Z7759,Z3203,Z3203⟩⟩,⟨⟨Z940,Z4698,Z940,Z940⟩,⟨(R (R u32 Z1628 32) u64 64),Z5852,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2506 u128 128),Z7133,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z4768 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z6042,Z1735,Z1735⟩,⟨(R Z2609 u118 118),Z7185,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u65 Z212 65),Z3862,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,(R (R Z4884 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1942,Z6394,Z1942,Z1942⟩,⟨Z2806,(R (R Z7394 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4042 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1334,Z5295,Z1334,Z1334⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6787,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,(R (R Z7642 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z729 15),Z4528,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1504 32),Z5690,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2406,(R (R Z6991 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3327,(R (R Z7807 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4790 u14 14) u78 78) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1797,Z6150,Z1797,Z1797⟩,⟨Z2665,Z7245,Z2665,Z2665⟩⟩,⟨⟨(R Z280 u78 78),Z3885,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5072,Z1182,Z1182⟩,⟨Z1982,Z6486,Z1982,Z1982⟩,⟨(R u117 Z2848 117),Z7444,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4188,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u91 Z1379 91),(R (R Z5373 u106 106) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨(R Z3074 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4582 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5735,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2455,(R (R Z7026 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3380,Z7837,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1101,(R (R Z4825 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z6238,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2699 120),(R (R Z7282 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3988 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R Z5158 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2018,Z6578,Z2018,Z2018⟩,⟨(R u57 Z2927 57),Z7479,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4270,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),Z5541,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2287,Z6910,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7736,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z899,Z4662,Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5796 u107 107),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2485,Z7077,Z2485,Z2485⟩,Z3460⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R (R Z4857 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1900 117),Z6318,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4014 u14 14) u78 78) u107 107),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z5229,Z1302,Z1302⟩,⟨Z2058,Z6666,Z2058,Z2058⟩,⟨(R u57 Z2948 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4410,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1475,Z5658,Z1475,Z1475⟩,⟨(R (R u109 Z2344 109) u125 125),Z6937,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z7767 u64 64) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4722,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5954,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3627,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,Z6074,Z1750,Z1750⟩,⟨Z2623,Z7192,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,(R (R Z4889 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4046 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,Z5302,Z1338,Z1338⟩,⟨Z2149,Z6826,Z2149,Z2149⟩,⟨(R u57 Z3010 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4552,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1511 32),Z5701,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u15 Z2410 15),Z7004,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3341,(R (R Z7814 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4796 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1815 u107 107),Z6170,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2670,Z7252,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z301 15),Z3911,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1205 u56 56),Z5108,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1998,Z6514,Z1998,Z1998⟩,⟨(R u120 Z2904 120),(R (R Z7452 u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4210,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1387 91),Z5401,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,(R (R Z6880 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3086,Z7707,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z849 65),(R Z4596 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1557 32),Z5751,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2463,Z7031,Z2463,Z2463⟩,⟨Z3412,(R (R Z7845 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,(R (R Z4842 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1853 68),Z6258,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,Z7287,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3996 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5175,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z6602,Z2024,Z2024⟩,⟨(R u121 Z2932 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),(R Z5552 u107 107),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2292 u106 106) u107 107),(R (R Z6916 u64 64) u128 128),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3177,Z7743,Z3177,Z3177⟩⟩,⟨⟨Z913,Z4674,Z913,Z913⟩,⟨(R u32 Z1611 32),(R Z5802 u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2493,(R (R Z7094 u64 64) u128 128),Z2493,Z2493⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1141,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1141,Z1141⟩,⟨(R u117 Z1909 117),Z6334,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4024 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5252,Z1313,Z1313⟩,⟨(R u120 Z2066 120),Z6682,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2952 57),(R (R Z7565 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4474 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1484,(R (R Z5663 u106 106) u107 107),Z1484,Z1484⟩,⟨Z2348,Z6942,Z2348,Z2348⟩,⟨(R Z3232 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4752 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1680,Z5974,Z1680,Z1680⟩,⟨Z2560,(R (R Z7166 u64 64) u128 128),Z2560,Z2560⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4759 u14 14) u78 78) u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z7176,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1154,(R (R (R Z4869 u14 14) u78 78) u107 107),Z1154,Z1154⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z7365,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4030 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5275 u106 106),Z1325,Z1325⟩,⟨(R u120 Z2073 120),(R (R Z6710 u64 64) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2973 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4494,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1496 u125 125),(R Z5670 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2370 u14 14) u45 45),Z6967,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3256,(R (R Z7793 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z4781 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1764 u106 106),(R (R Z6098 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2646,Z7199,Z2646,Z2646⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨Z1175,(R (R Z4896 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7429,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4142,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1370 91),Z5312,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2160,(R (R Z6847 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7674,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4566 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R Z5714 u106 106),Z1533,Z1533⟩,⟨(R u15 Z2421 15),Z7010,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3357,Z7824,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z6210,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z7261,Z2690,Z2690⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z3981 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u120 Z1218 120),Z5135,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2008,Z6542,Z2008,Z2008⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R Z7467 u64 64) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4234,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1392 91),(R Z5522 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2254,(R (R Z6900 u64 64) u128 128),Z2254,Z2254⟩,⟨Z3094,Z7723,Z3094,Z3094⟩⟩,⟨⟨Z882,(R Z4610 u107 107),Z882,Z882⟩,⟨Z1568,(R (R Z5759 u106 106) u107 107),Z1568,Z1568⟩,⟨(R Z2475 u64 64),Z7042,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R (R Z4848 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R (R Z6290 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z7298,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4006 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,Z6638,Z2029,Z2029⟩,⟨(R u121 Z2938 121),Z7503,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4306,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1436,Z5567,Z1436,Z1436⟩,⟨(R u109 Z2325 109),Z6925,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7751,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨(R u32 Z1620 32),Z5842,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2503 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4765 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1726,(R (R Z6026 u64 64) u128 128),Z1726,Z1726⟩,⟨Z2606,Z7181,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z206 65),Z3859,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R (R (R Z4874 u14 14) u78 78) u107 107),Z1158,Z1158⟩,⟨Z1935,Z6378,Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4039 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,(R Z5282 u107 107),Z1329,Z1329⟩,⟨(R u57 Z2086 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),Z7618,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4508,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1500,(R Z5677 u107 107),Z1500,Z1500⟩,⟨Z2388,Z6979,Z2388,Z2388⟩,⟨(R Z3263 u125 125),Z7799,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R (R Z4787 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,Z6126,Z1787,Z1787⟩,⟨Z2660,Z7234,Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,(R (R Z4903 u14 14) u78 78),Z1179,Z1179⟩,⟨(R Z1975 u118 118),Z6470,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2845 117),Z7434,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4178,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1375 91),Z5356,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2194,(R (R Z6862 u64 64) u128 128),Z2194,Z2194⟩,⟨Z3052,(R (R Z7681 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z811,(R Z4578 u106 106),Z811,Z811⟩,⟨(R Z1548 u96 96),(R Z5722 u107 107),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u109 Z2441 109),Z7019,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3375,(R (R Z7831 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,(R (R Z4821 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u4 Z1833 4),Z6226,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z7274,Z2694,Z2694⟩⟩,⟨⟨Z334,(R (R Z3985 u14 14) u78 78),Z334,Z334⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨Z2013,Z6562,Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z7474,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4252,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1407 32),Z5531,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2267,Z6906,Z2267,Z2267⟩,⟨(R Z3101 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z890,Z4650,Z890,Z890⟩,⟨(R u91 Z1592 91),(R Z5773 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2481,Z7068,Z2481,Z2481⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u118 118),(R (R Z4853 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u53 Z1874 53),Z6306,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z7304,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1296,Z5207,Z1296,Z1296⟩,⟨Z2052,Z6654,Z2052,Z2052⟩,⟨(R (R u121 Z2945 121) u125 125),Z7528,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z707 15),Z4378,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1469,Z5576,Z1469,Z1469⟩,⟨(R u109 Z2334 109),Z6934,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),Z7760,(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4702,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5862,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2507,Z7134,Z2507,Z2507⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z4770 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,Z6054,Z1736,Z1736⟩,⟨(R Z2611 u118 118),(R (R Z7187 u64 64) u128 128),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z213 65),Z3863,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z4886 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1945,(R (R Z6398 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,(R (R Z4043 u14 14) u78 78),Z436,Z436⟩,⟨Z1335,Z5296,Z1335,Z1335⟩,⟨Z2138,(R (R Z6792 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z7649,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4530,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1505,Z5691,Z1505,Z1505⟩,⟨Z2407,Z6992,Z2407,Z2407⟩,⟨Z3331,Z7809,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4792 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,Z6154,Z1803,Z1803⟩,⟨Z2666,(R (R Z7247 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨(R u32 Z1184 32),Z5074,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1984,(R (R Z6489 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u120 Z2891 120),Z7448,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z546,Z4190,Z546,Z546⟩,⟨(R u91 Z1384 91),(R Z5383 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2210,(R (R Z6873 u64 64) u128 128),Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z7694,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4584 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨Z2458,Z7027,Z2458,Z2458⟩,⟨Z3382,(R (R Z7839 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z4838 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z6242,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z7283,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3993 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1256 u27 27),(R Z5162 u107 107),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2021,Z6590,Z2021,Z2021⟩,⟨(R u57 Z2928 57),Z7480,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4274 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),(R (R Z5542 u106 106) u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6912,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7737,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z901,Z4664,Z901,Z901⟩,⟨(R u32 Z1607 32),(R Z5797 u107 107),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2487,(R (R Z7081 u64 64) u128 128),Z2487,Z2487⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z4858 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u117 Z1903 117),Z6322,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z7328,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4015 u14 14) u78 78) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z5234,Z1305,Z1305⟩,⟨(R u120 Z2059 120),(R (R Z6670 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2949 57),Z7548,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4414,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1476,Z5660,Z1476,Z1476⟩,⟨(R (R u109 Z2345 109) u125 125),Z6939,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R (R Z3209 u118 118) u125 125),(R (R Z7768 u64 64) u128 128),(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R u91 Z961 91),Z4730,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7154,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4775 u14 14) u78 78) u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1760 u106 106),Z6078,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,Z7193,Z2634,Z2634⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1169,(R (R Z4891 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z7417,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R (R Z4048 u14 14) u78 78),Z464,Z464⟩,⟨Z1339,Z5305,Z1339,Z1339⟩,⟨Z2151,(R (R Z6828 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4554 u106 106) u107 107),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1513 32),Z5706,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u15 Z2411 15),Z7005,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3351,(R (R Z7816 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3707,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4797 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u107 107),Z6174,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,Z7253,Z2674,Z2674⟩⟩,⟨⟨Z304,(R Z3939 u107 107),Z304,Z304⟩,⟨Z1209,Z5114,Z1209,Z1209⟩,⟨Z2001,Z6526,Z2001,Z2001⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z7456,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4214 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1388 91),Z5402,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2243,(R (R Z6882 u64 64) u128 128),Z2243,Z2243⟩,⟨Z3087,Z7708,Z3087,Z3087⟩⟩,⟨⟨Z859,(R Z4598 u107 107),Z859,Z859⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5752,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2465,(R (R Z7033 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3413,(R (R Z7847 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R (R Z4843 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z6266,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),(R (R Z7289 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4001 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2025,Z6610,Z2025,Z2025⟩,⟨(R u121 Z2933 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4291,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),(R Z5553 u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2293 u107 107),Z6917,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3178,Z7744,Z3178,Z3178⟩⟩,⟨⟨Z914,Z4676,Z914,Z914⟩,⟨(R u32 Z1612 32),(R Z5809 u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2495,(R (R Z7117 u64 64) u128 128),Z2495,Z2495⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1146,Z1146⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6338,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2745 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4025 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1314,Z5256,Z1314,Z1314⟩,⟨Z2067,(R (R Z6686 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u57 Z2953 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4476 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1485,(R Z5665 u106 106),Z1485,Z1485⟩,⟨Z2359,Z6943,Z2359,Z2359⟩,⟨(R Z3233 u64 64),Z7784,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4754 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,(R (R Z7169 u64 64) u128 128),Z2573,Z2573⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z4761 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z7177,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z188 1),Z3841,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1155,(R (R (R Z4870 u14 14) u78 78) u107 107),Z1155,Z1155⟩,⟨Z1925,Z6362,Z1925,Z1925⟩,⟨(R u53 Z2758 53),Z7367,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4032 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5276 u106 106),Z1326,Z1326⟩,⟨(R u120 Z2076 120),Z6716,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2974 121),Z7601,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4496,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1497 u125 125),(R Z5671 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2376 109),Z6968,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z4782 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨Z2649,(R (R Z7201 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z254 u14 14),Z3879,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1176,(R (R Z4897 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z1971 u118 118),Z6454,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7430,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4150 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),Z5333,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2161,(R (R Z6855 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u121 Z3036 121),Z7675,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4568 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1535,(R Z5715 u106 106),Z1535,Z1535⟩,⟨(R u109 Z2429 109),Z7013,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3359,(R (R Z7826 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R (R Z4817 u14 14) u78 78) u107 107),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z6214,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u56 56),Z7262,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z330,(R (R Z3982 u14 14) u78 78),Z330,Z330⟩,⟨(R u120 Z1221 120),Z5137,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2009,Z6546,Z2009,Z2009⟩,⟨(R u57 Z2914 57),Z7468,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4242,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1393 91),(R Z5523 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2258,Z6901,Z2258,Z2258⟩,⟨Z3098,(R (R Z7726 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z885,(R Z4613 u107 107),Z885,Z885⟩,⟨(R u15 Z1569 15),(R (R Z5760 u106 106) u107 107),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2476,Z7048,Z2476,Z2476⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1119,Z1119⟩,⟨(R u68 Z1863 68),Z6294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z7300,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4008 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5191,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z7509,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4310,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1446 u96 96),Z5569,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u109 Z2326 109),Z6928,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R (R Z7753 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨(R u32 Z1623 32),Z5844,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2504 u128 128),Z7129,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4766 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z6034,Z1729,Z1729⟩,⟨(R Z2607 u118 118),Z7183,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z207 65),Z3860,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,(R (R (R Z4875 u14 14) u78 78) u107 107),Z1160,Z1160⟩,⟨Z1937,Z6382,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4040 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R Z5283 u107 107),Z1330,Z1330⟩,⟨(R u57 Z2091 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2981 121),Z7620,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4510,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1501 32),(R Z5678 u107 107),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6981 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3317,Z7800,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R (R Z4788 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,Z6130,Z1788,Z1788⟩,⟨Z2661,Z7235,Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3883,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,Z5066,Z1180,Z1180⟩,⟨(R Z1976 u118 118),Z6474,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2846 117),Z7435,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4182,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1376 91),Z5362,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2196,Z6865,Z2196,Z2196⟩,⟨Z3072,(R (R Z7684 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4579 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5723 u107 107),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2452 u79 79) u107 107),(R (R Z7021 u64 64) u128 128),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3376,Z7834,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z4823 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u4 Z1834 4),(R (R Z6230 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2697 120),Z7275,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3986 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5147,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2014,(R (R Z6566 u64 64) u128 128),Z2014,Z2014⟩,⟨(R u57 Z2921 57),Z7476,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4258,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,Z5535,Z1409,Z1409⟩,⟨Z2268,Z6907,Z2268,Z2268⟩,⟨(R Z3103 u128 128),Z7733,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z895,Z4652,Z895,Z895⟩,⟨Z1594,(R Z5787 u106 106),Z1594,Z1594⟩,⟨Z2482,Z7071,Z2482,Z2482⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u118 118),(R (R Z4854 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u53 Z1877 53),Z6310,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,(R Z5226 u107 107),Z1299,Z1299⟩,⟨(R Z2055 u56 56),Z6658,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2946,(R (R Z7530 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z708 15),(R Z4382 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1470,Z5585,Z1470,Z1470⟩,⟨(R u109 Z2336 109),Z6935,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R Z7762 u64 64) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R Z942 u27 27),Z4706,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5868,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7136 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4772 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1738,Z6062,Z1738,Z1738⟩,⟨Z2613,Z7190,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R (R Z4887 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1949,Z6402,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7400,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,(R (R Z4044 u14 14) u78 78),Z440,Z440⟩,⟨Z1336,Z5297,Z1336,Z1336⟩,⟨Z2140,Z6803,Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,Z4534,Z758,Z758⟩,⟨Z1507,Z5692,Z1507,Z1507⟩,⟨(R u15 Z2408 15),Z6998,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3337,(R (R Z7811 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4793 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1813 u107 107),Z6162,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z7248,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z3894 u14 14) u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1187 32),Z5081,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1986,(R (R Z6490 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u120 Z2892 120),Z7449,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4198,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1385 91),(R Z5389 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2212,(R (R Z6877 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z3077 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1555 32),Z5745,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2459,Z7028,Z2459,Z2459⟩,⟨Z3384,(R (R Z7841 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3749,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z6246,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),Z7284,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3994 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5163 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2022,Z6594,Z2022,Z2022⟩,⟨(R u57 Z2929 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4275 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),(R Z5548 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2290 u106 106) u107 107),Z6913,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7738,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z908,Z4670,Z908,Z908⟩,⟨(R u32 Z1608 32),(R Z5800 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2489,Z7087,Z2489,Z2489⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R (R (R (R Z4859 u14 14) u78 78) u106 106) u107 107),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6326,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2736 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,(R (R (R Z4016 u14 14) u78 78) u107 107),Z387,Z387⟩,⟨Z1310,(R Z5249 u107 107),Z1310,Z1310⟩,⟨(R u120 Z2062 120),Z6674,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2950 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4418,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1479,Z5661,Z1479,Z1479⟩,⟨(R (R u109 Z2346 109) u125 125),Z6940,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3211,(R (R Z7775 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z966,Z4732,Z966,Z966⟩,⟨(R u1 Z1672 1),Z5966,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7155,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z4777 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,Z6082,Z1761,Z1761⟩,⟨Z2635,Z7195,Z2635,Z2635⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1172,(R (R Z4892 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1961,Z6434,Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z7418,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4122,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1340,Z5306,Z1340,Z1340⟩,⟨Z2154,(R (R Z6838 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z7670,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4556 u106 106) u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1515 32),Z5707,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2418,Z7006,Z2418,Z2418⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R (R Z4798 u14 14) u78 78),Z1070,Z1070⟩,⟨(R Z1817 u107 107),Z6186,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,Z7254,Z2675,Z2675⟩⟩,⟨⟨Z317,(R (R Z3977 u14 14) u78 78),Z317,Z317⟩,⟨Z1211,Z5127,Z1211,Z1211⟩,⟨Z2003,(R (R Z6529 u64 64) u128 128),Z2003,Z2003⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7457,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4218 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1389 91),Z5406,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2245,Z6891,Z2245,Z2245⟩,⟨Z3088,(R (R Z7711 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z864,(R Z4600 u107 107),Z864,Z864⟩,⟨(R u32 Z1562 32),(R (R Z5755 u106 106) u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2467,(R (R Z7035 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3415,(R (R Z7850 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R (R Z4844 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u68 Z1857 68),Z6270,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2710 120),(R (R Z7291 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4002 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5177,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2026,(R (R Z6626 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u121 Z2934 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4294,Z595,Z595⟩,⟨(R u91 Z1429 91),(R Z5556 u107 107),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2294 u106 106),Z6920,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3179 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z915,Z4682,Z915,Z915⟩,⟨(R u32 Z1614 32),(R Z5810 u107 107),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z7120,Z2498,Z2498⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1150,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1150,Z1150⟩,⟨(R u117 Z1913 117),Z6342,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z7353,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4026 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5257,Z1316,Z1316⟩,⟨(R u120 Z2068 120),Z6694,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2954 57),Z7574,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4480 u107 107),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1487,(R Z5666 u106 106),Z1487,Z1487⟩,⟨Z2360,(R (R Z6945 u64 64) u128 128),Z2360,Z2360⟩,⟨(R Z3234 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4756 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R (R Z7171 u64 64) u128 128),Z2576,Z2576⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33811 ok33811)
