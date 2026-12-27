import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s28325 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1008905281637974068) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 918829988340924462) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 999902480764993548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1024123) (lf 101166881374256) (lf 1024123) (lf 1024123))) (node (node (lf 10403029131) (lf 1026932871938015237) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 1135009369000722486) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691792317210438467608) (lf 118756785979406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 123154228822112) (lf 5838921751) (lf 5838921751)) (node (lf 16980091061) (lf 1026922978078392378) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 7969822184643240591382) (lf 123709890896033) (lf 123709890896033)) (lf 3277149)) (node (node (lf 2214780943) (lf 927843783054671916) (lf 2214780943) (lf 2214780943)) (node (lf 15638077641) (lf 9298167939321234718810) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 8117414157129253093408) (lf 7584194605) (lf 7584194605)) (lf 102263641554988))) (node (node (node (lf 1597587) (lf 102263641554998) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 1080962874132054068) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553310987325458780586000) (lf 81373390077966) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980476092) (lf 127555160834096) (lf 16980476092) (lf 16980476092))) (node (node (lf 3154239499) (lf 113258758062158) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 1026940568519524406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122060489179290) (lf 8117288049742616723476) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408183) (lf 14899789894) (lf 3408183) (lf 3408183))) (node (node (lf 10268893333) (lf 131950455947366) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 8265123241897275113548) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 107762206408726) (lf 128108474179749) (lf 128108474179749)) (lf 3260777)) (node (node (lf 11476967587) (lf 1135019264605519916) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1080987063388258400) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 108862389141536) (lf 8523751535) (lf 8523751535)) (lf 125353251864620))) (node (node (node (lf 581639) (lf 138547391594550) (lf 581639) (lf 581639)) (node (lf 105015240155303) (lf 8855355988668131672116) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353737) (lf 8117288046444081840142) (lf 132506252353737) (lf 132506252353737)) (node (lf 3514795) (lf 122058542907452) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 119855827861590) (lf 3288473613) (lf 3288473613)) (node (lf 3825639449) (lf 138546921832502) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766861) (lf 8117459186528457113620) (lf 139103053766861) (lf 139103053766861)) (lf 3522881)) (node (node (lf 14698111123) (lf 138547391611004) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 112158642585676) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 8117288053041151606810) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539315)) (node (node (lf 1026919682161262724) (lf 1080983764853276716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793849541) (lf 846773493613166640) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 8117360116132747804708) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666437537838))) (node (node (node (lf 1384581) (lf 1080966174076698682) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 8412724202890844700724) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241853461) (lf 103363622961166) (lf 6241853461) (lf 6241853461)) (node (lf 3211535) (lf 127555966140476) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1080983764853276677) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844155546) (lf 1135009369000951866) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555800657) (lf 7231844335302459260950) (lf 53332555800657) (lf 53332555800657)) (lf 3375445)) (node (node (lf 12684894357) (lf 98962892029996) (lf 12684894357) (lf 12684894357)) (node (lf 5973286983) (lf 1008926169741606998) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 999917874867535898) (lf 909355) (lf 909355)) (lf 3473791)) (node (node (lf 3288670245) (lf 138546921832492) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 855771899526119436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 14899511332) (lf 958547) (lf 958547)) (lf 1135002772535476270)))) (node (node (node (node (lf 1138821) (lf 1080962874132037637) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 8265123225404600696878) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125265038) (lf 999906878811570188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 103365904662576) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 112159246565452) (lf 11476787339) (lf 11476787339)) (node (lf 3557187619) (lf 1026932871938015286) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 127552879132686) (lf 1794139) (lf 1794139)) (node (lf 3506477) (lf 118760409858116) (lf 3506477) (lf 3506477))) (node (node (lf 10201784454) (lf 125353251881060) (lf 10201784454) (lf 10201784454)) (node (lf 12819316910) (lf 9298239979323086733370) (lf 12819316910) (lf 12819316910)) (node (lf 1013431976714698912) (lf 8117414151631694954518) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490145)) (node (node (lf 157232310435854) (lf 1026922976333217836) (lf 157232310435854) (lf 157232310435854)) (node (lf 5302231115) (lf 9298185953719744233562) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 936853186835775520) (lf 8389501005) (lf 8389501005)) (lf 113258757996588))) (node (node (node (lf 106501) (lf 113258757996598) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 8043618184630142189620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 7674521152677973508110) (lf 123709085573325) (lf 123709085573325)) (node (lf 210015244730478) (lf 103366441533496) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 113811198697611) (lf 1026933973798649934) (lf 113811198697611) (lf 113811198697611)) (node (lf 103366442524836) (lf 1026943867054456886) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725987057755) (lf 6936768486617095995412) (lf 68725987057755) (lf 68725987057755)) (node (lf 3359035) (lf 999920077514702928) (lf 3359035) (lf 3359035))) (node (node (lf 10805780629) (lf 138547525812326) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 8117504223624242528278) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3441003)) (node (node (lf 55528894308389) (lf 1080977167783411756) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1080987064327864416) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 8117540257918819696672) (lf 7449927759) (lf 7449927759)) (lf 131950321729580))) (node (node (node (lf 1630343) (lf 918836587625283642) (lf 1630343) (lf 1630343)) (node (lf 131403519221903) (lf 8855364995867386429492) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 999890386271125518) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211529) (lf 107764756545596) (lf 3211529) (lf 3211529))) (node (node (lf 5436219409) (lf 138546787303429) (lf 5436219409) (lf 5436219409)) (node (lf 101716906541208) (lf 918836585410691130) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305037) (lf 118757188632596) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 981886983751221386) (lf 918829986595848236) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687948871) (lf 1135020364117229646) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241449) (lf 8117360110635189665818) (lf 15638241449) (lf 15638241449)) (lf 3219847)) (node (node (lf 56628003266595) (lf 1080987063388209196) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724033677) (lf 78074720927756) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 7231952429390097743908) (lf 132507192074417) (lf 132507192074417)) (lf 95666437799982))) (node (node (node (lf 1646737) (lf 1135009369000722439) (lf 1646737) (lf 1646737)) (node (lf 3288703017) (lf 8855464075059188760628) (lf 3288703017) (lf 3288703017)) (node (lf 12544308438262308438036) (lf 990896381156360206) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 3227925) (lf 122059079794758) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 1135026961187028999) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 981886980193992762) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323098192) (lf 8117288050842128351254) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3539285)) (node (node (lf 14832607393) (lf 102258474139692) (lf 14832607393) (lf 14832607393)) (node (lf 7047028805) (lf 1026943867054456918) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 14899429402) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 138547525812229)) (node (node (lf 7046832169) (lf 1080959575597170734) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758518798) (lf 87970325725196) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13651140117477859147826) (lf 96768163708966) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 98964972421172)))) (node (node (node (node (lf 1138823) (lf 1135006071070359604) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 9298167915131978907694) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 114358605185036) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020088513050675347548) (lf 12752126000) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9887797105876965343236) (lf 1135019264605519877) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 1008919572671742006) (lf 3959840803) (lf 3959840803)) (node (lf 104576584816600607743361050) (lf 7969669061156398088212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309873) (lf 127556503011396) (lf 3309873) (lf 3309873))) (node (node (lf 3825410071) (lf 1135032458745249797) (lf 3825410071) (lf 3825410071)) (node (lf 4094042145) (lf 9298086866831360507980) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 936853186164686870) (lf 843875) (lf 843875)) (lf 3424613)) (node (node (lf 270353) (lf 102263037575212) (lf 270353) (lf 270353)) (node (lf 6107521035) (lf 119855223980122) (lf 6107521035) (lf 6107521035)) (node (lf 16980517101) (lf 12751994912) (lf 16980517101) (lf 16980517101)) (lf 119852807585797))) (node (node (node (lf 1155205) (lf 125353251864630) (lf 1155205) (lf 1155205)) (node (lf 26941189349415) (lf 8855274923874838855732) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353743) (lf 855768601125404686) (lf 132506252353743) (lf 132506252353743)) (node (lf 210015244730478) (lf 12752191544) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 927837190414786694) (lf 1080977169327194190) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772698647) (lf 125351171489846) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 7231970434992514236436) (lf 6510321741) (lf 6510321741)) (node (lf 3506491) (lf 127557308317776) (lf 3506491) (lf 3506491))) (node (node (lf 14563942553) (lf 1135039055815114757) (lf 14563942553) (lf 14563942553)) (node (lf 125907571876035) (lf 8855446073854818779212) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208364209916567371846) (lf 118757322850326) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3408241)) (node (node (lf 88255274414894044026257412) (lf 123151745466412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458639373) (lf 1080989263351119972) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8560280130087163756576) (lf 7449731119) (lf 7449731119)) (lf 138546786959367))) (node (node (node (lf 79791760605869320014184452) (lf 981886982408585274) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 1080962874132316212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 712787) (lf 999895883829346318) (lf 712787) (lf 712787)) (node (lf 3326217) (lf 114361826410556) (lf 3326217) (lf 3326217))) (node (node (lf 14026940559) (lf 8926511190) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446215706) (lf 8265069188806141919290) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025195727) (lf 855768601662275606) (lf 123710025195727) (lf 123710025195727)) (lf 3539277)) (node (node (lf 14832378011) (lf 95665967710252) (lf 14832378011) (lf 14832378011)) (node (lf 927851487757353094) (lf 9298167932724164952142) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909421) (lf 999900282681229338) (lf 909421) (lf 909421)) (lf 3441021)) (node (node (lf 92370185240710) (lf 1080989262411497516) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960629957) (lf 7231799293808627335180) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057660081) (lf 103365099356196) (lf 132507057660081) (lf 132507057660081)) (lf 1008901983103090734))) (node (node (node (lf 7379454317793767374980) (lf 102263037575175) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 9298239976024551850036) (lf 7583703057) (lf 7583703057)) (node (lf 12617969311018801217558) (lf 999906878945787918) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3359007) (lf 122060287754328) (lf 3359007) (lf 3359007))) (node (node (lf 10182836929063844724740) (lf 1026943869269082208) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 8412724206189379584058) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212121) (lf 8117306065240637866006) (lf 123710025212121) (lf 123710025212121)) (lf 3227993)) (node (node (lf 846764701211852940) (lf 119852807667756) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13490512069) (lf 1135032458745249878) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 8117360113933724549152) (lf 1958091) (lf 1958091)) (lf 98959536521221)) (node (node (lf 12416524455) (lf 8043618181331607306286) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 6936768482219049484300) (lf 122609573945543) (lf 122609573945543)) (node (lf 958565) (lf 12752044070) (lf 958565) (lf 958565)) (lf 918833285130780679)))) (node (node (node (node (lf 1204363) (lf 98964973010996) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 1080959576537169966) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434513) (lf 14899314700) (lf 62127843434513) (lf 62127843434513)) (node (lf 114852565098911132447113276) (lf 118759067680816) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13758505101) (lf 112158642372613) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 125351037157430) (lf 31339638464533) (lf 31339638464533)) (node (lf 122060556427466) (lf 7231844334202947633172) (lf 122060556427466) (lf 122060556427466)) (node (lf 3473717) (lf 999917877820325958) (lf 3473717) (lf 3473717))) (node (node (lf 5972893717) (lf 125353252077668) (lf 5972893717) (lf 5972893717)) (node (lf 175925887369248) (lf 112157031841868) (lf 175925887369248) (lf 175925887369248)) (node (lf 107598678076773038304280612) (lf 12751912982) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408231)) (node (node (lf 123156108083344) (lf 1008918473160097836) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980235) (lf 1026943867188707424) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 999906880153747488) (lf 16980484301) (lf 16980484301)) (lf 123151745122309))) (node (node (node (lf 1105927) (lf 131950321729590) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013425166) (lf 918833285802065972) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178579145) (lf 84671925010446) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326211) (lf 118759604551736) (lf 3326211) (lf 3326211))) (node (node (lf 2214731791) (lf 113258154016773) (lf 2214731791) (lf 2214731791)) (node (lf 1396146124410372118) (lf 131948912361526) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 12839492374438441861196) (lf 122058542579732) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3408193) (lf 14899970140) (lf 3408193) (lf 3408193))) (node (node (lf 6107127827) (lf 131950321844336) (lf 6107127827) (lf 6107127827)) (node (lf 8412634141899923931268) (lf 9298185946023162839116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 14899396630) (lf 62129454243941) (lf 62129454243941)) (lf 3391859)) (node (node (lf 125906229469349) (lf 8456421420) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114897932) (lf 138546921832550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436039342) (lf 6936768495413189017636) (lf 131957436039342) (lf 131957436039342)) (lf 8456077319))) (node (node (node (lf 1384583) (lf 1026922978548154426) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 8412697181293080428596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241804309) (lf 101164599672846) (lf 6241804309) (lf 6241804309)) (node (lf 3260685) (lf 999920076172525628) (lf 3260685) (lf 3260685))) (node (node (lf 11879587985) (lf 1026940570734198874) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559963) (lf 927843786276061242) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269373646) (lf 999883789738131478) (lf 123160269373646) (lf 123160269373646)) (lf 3211601)) (node (node (lf 12684845197) (lf 98961818288172) (lf 12684845197) (lf 12684845197)) (node (lf 113263053914246) (lf 1135020364117360718) (lf 113263053914246) (lf 113263053914246)) (node (lf 892971) (lf 122058542628890) (lf 892971) (lf 892971)) (lf 3359103)) (node (node (lf 2751782949) (lf 138546787434540) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 8117261023746805940236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 108862657576996) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 95666572148782))) (node (node (node (lf 2885787659) (lf 981896877879017548) (lf 2885787659) (lf 2885787659)) (node (lf 97318457376912) (lf 102260353220662) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973401673) (lf 8117504219226196017166) (lf 5973401673) (lf 5973401673)) (node (lf 3195173) (lf 1818814) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 1080987064931844192) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 1008908579568877626) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 8117360108436166410262) (lf 123710025179297) (lf 123710025179297)) (lf 3440987)) (node (node (lf 990895282450497676) (lf 131948911968300) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14027399365) (lf 138546921832534) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7969822190140798730272) (lf 1941613) (lf 1941613)) (lf 8925921324)) (node (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 96766418878476) (lf 122609439695047) (lf 122609439695047)) (node (lf 1908921) (lf 14899527718) (lf 1908921) (lf 1908921)) (lf 981883683873701940))))) (node (node (node (node (node (lf 286731) (lf 1026919680013271092) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 9298077843139431333934) (lf 3154485291) (lf 3154485291)) (node (lf 8191291231262545068174) (lf 103363488743436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1040507) (lf 855787295105056816) (lf 1040507) (lf 1040507))) (node (node (lf 11476770955) (lf 1026932874152804428) (lf 11476770955) (lf 11476770955)) (node (lf 131953274978448) (lf 102263037575222) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101272265) (lf 999920073085517838) (lf 15101272265) (lf 15101272265)) (node (lf 3375405) (lf 108864805060676) (lf 3375405) (lf 3375405))) (node (node (lf 84023517546404981246148614) (lf 123153758814215) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 138551150198964) (lf 1080966172667330618) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 999900282412793878) (lf 123709622460577) (lf 123709622460577)) (lf 3318163)) (node (node (lf 1812127759) (lf 102260353220652) (lf 1812127759) (lf 1812127759)) (node (lf 15638143177) (lf 1008926171754922074) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 999902482107170848) (lf 8389501029) (lf 8389501029)) (lf 112155286667269))) (node (node (node (lf 1597603) (lf 112159112134710) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 1135006070465806388) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 5903633721598635327502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980345020) (lf 855787295641927736) (lf 16980345020) (lf 16980345020))) (node (node (lf 5301985295) (lf 981897977524863054) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025196665124454420) (lf 1080983764853276726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810525) (lf 999887088138846228) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567))) (node (node (lf 10805780631) (lf 138546787434501) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 8412697194487219961932) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 8117459187627968741398) (lf 130307497435301) (lf 130307497435301)) (lf 3309929)) (node (node (lf 93469629776035) (lf 112158642372652) (lf 93469629776035) (lf 93469629776035)) (node (lf 1679437) (lf 1135030259722010720) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 8117504229121800667168) (lf 7584211023) (lf 7584211023)) (lf 6845464581))) (node (node (node (lf 1171591) (lf 138546787041287) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 9298077846437966217268) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 999887087736193038) (lf 132506252353681) (lf 132506252353681)) (node (lf 3547567) (lf 12752224316) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 123154362794070) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 7600977394952135344186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 999907978860085268) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 12550627467) (lf 138547525828732) (lf 12550627467) (lf 12550627467)) (node (lf 56630687899719) (lf 9298239989218691383372) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960214593576) (lf 999887088541499418) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3252619)) (node (node (lf 1026919682362613892) (lf 1135026961187029036) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 112713566560397) (lf 11811971120) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 999895885305741348) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 837765197128482862))) (node (node (node (lf 1646725) (lf 1080966174210916410) (lf 1646725) (lf 1646725)) (node (lf 3288719401) (lf 8855446060660679245876) (lf 3288719401) (lf 3288719401)) (node (lf 5973254165) (lf 882809990099271694) (lf 5973254165) (lf 5973254165)) (node (lf 3244303) (lf 990899682912469060) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1080983766396960858) (lf 1812111379) (lf 1812111379)) (node (lf 103366643761306) (lf 102263037804602) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332555800609) (lf 7305631311597431685142) (lf 53332555800609) (lf 53332555800609)) (lf 3424597)) (node (node (lf 14832378005) (lf 1080962874132037676) (lf 14832378005) (lf 14832378005)) (node (lf 7047028807) (lf 1080983764853276758) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 999920073890824218) (lf 811083) (lf 811083)) (lf 3506559)) (node (node (lf 3825541157) (lf 7527082325669036064814) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 7231844329804901122060) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 6789194543922755797030) (lf 958515) (lf 958515)) (lf 1135002772669693998)))) (node (node (node (node (lf 1204357) (lf 1080962875541815348) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 9298140893534214635566) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092016033906830) (lf 107761535320076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329366109) (lf 882809992380973104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624270987) (lf 1080976068271767557) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 1080976068271767606) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191374922) (lf 5903633724897170210836) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3522861) (lf 999920076709396548) (lf 3522861) (lf 3522861))) (node (node (lf 10134634630) (lf 125353386098788) (lf 10134634630) (lf 10134634630)) (node (lf 1564846) (lf 1080966173606936634) (lf 1564846) (lf 1564846)) (node (lf 1013431976446263456) (lf 999902481436082198) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3514795)) (node (node (lf 157231907782670) (lf 102261426962476) (lf 157231907782670) (lf 157231907782670)) (node (lf 6107537483) (lf 1026940570264436826) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 972881983854805024) (lf 8389500973) (lf 8389500973)) (lf 5771722757))) (node (node (node (lf 172037) (lf 119855693643830) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 8264979113515059462196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595533) (lf 8117243010447808053262) (lf 132505178595533) (lf 132505178595533)) (node (lf 210015244730478) (lf 936853188446388280) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 783705509597364358) (lf 113256543404037) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103366442524820) (lf 1080987063388209206) (lf 103366442524820) (lf 103366442524820)) (node (lf 6241869901) (lf 7674638249566820237332) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 8560280156475442823248) (lf 3391803) (lf 3391803))) (node (node (lf 12416393365) (lf 8456552453) (lf 12416393365) (lf 12416393365)) (node (lf 6778560579) (lf 981896877409255500) (lf 6778560579) (lf 6778560579)) (node (lf 127558718357668) (lf 999913476552523798) (lf 127558718357668) (lf 127558718357668)) (lf 3457387)) (node (node (lf 55528894341157) (lf 1135020364117164076) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 1135030259856408672) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 999917875270189088) (lf 7449927727) (lf 7449927727)) (lf 131950455947308))) (node (node (node (lf 335877) (lf 927843786880041018) (lf 335877) (lf 335877)) (node (lf 105015105904783) (lf 9298086853637220974644) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609906966672) (lf 91268994875406) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227913) (lf 108864268189756) (lf 3227913) (lf 3227913))) (node (node (lf 9731956877) (lf 138547391594582) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 8855355991966666555450) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 999920073488171028) (lf 16980386013) (lf 16980386013)) (lf 3440973)) (node (node (lf 10805797013) (lf 1008901980485435436) (lf 10805797013) (lf 10805797013)) (node (lf 98530627489893313900199942) (lf 8265123242996786741326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 999895884634652698) (lf 16175145161) (lf 16175145161)) (lf 3375485)) (node (node (lf 56628540203047) (lf 1135030259721961516) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960662733) (lf 6051198665889813790732) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507191877809) (lf 101166076067876) (lf 132507191877809) (lf 132507191877809)) (lf 95666572017710))) (node (node (node (lf 1384601) (lf 1135009369739460666) (lf 1384601) (lf 1384601)) (node (lf 3288702993) (lf 9298185932829023305780) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 122058542530574) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 13289111622) (lf 3277077) (lf 3277077))) (node (node (lf 10403111059) (lf 1135026961925505114) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 8855419042361449857082) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323098144) (lf 999887088273063958) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424599)) (node (node (lf 12684796045) (lf 112155286749228) (lf 12684796045) (lf 12684796045)) (node (lf 5973352521) (lf 1080987063388209238) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 90170691190816) (lf 1958125) (lf 1958125)) (lf 9060728837)) (node (node (lf 7046897705) (lf 7527109347266800336942) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 999889286625263628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566565) (lf 8560118003799113007142) (lf 8389566565) (lf 8389566565)) (lf 837768495663366196)))) (node (node (node (node (lf 1204359) (lf 1135006070465789959) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 1008901982499110958) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 118756651761676) (lf 62127843434569) (lf 62127843434569)) (node (lf 14020088513050675347516) (lf 107763951239216) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9887797121270128132100) (lf 1135019265209892940) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959840787) (lf 1026933971449659446) (lf 3959840787) (lf 3959840787)) (node (lf 12765696388194831515674) (lf 999881590580625428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375413) (lf 8117504250012521594950) (lf 3375413) (lf 3375413))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 3825606689) (lf 927853681880711244) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 972881983183716374) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 794657) (lf 927853678659469356) (lf 794657) (lf 794657)) (node (lf 13893214411) (lf 9298239996915272777818) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 7674728328156437577760) (lf 16175177933) (lf 16175177933)) (lf 119855693643820))) (node (node (node (lf 1220741) (lf 6845546501) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 7231817309306648477710) (lf 123709085573265) (lf 123709085573265)) (node (lf 3162371) (lf 8117450199120411656248) (lf 3162371) (lf 3162371))) (node (node (lf 927837190347636870) (lf 1135020364117164037) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1396146674501828646) (lf 1080989262411497526) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 8389402717) (lf 7969840197942238478356) (lf 8389402717) (lf 8389402717)) (node (lf 3522875) (lf 999920078051573848) (lf 3522875) (lf 3522875))) (node (node (lf 14564139161) (lf 1135039056419192944) (lf 14564139161) (lf 14564139161)) (node (lf 125907840311491) (lf 9298167931624653324364) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208364209916567371814) (lf 999920073622388758) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3457393)) (node (node (lf 88255274414894044227608580) (lf 125351037157420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100344827939109294114947140) (lf 1135032458879664228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 120957017227296) (lf 16175194319) (lf 16175194319)) (lf 138547525812268))) (node (node (node (lf 1106053) (lf 1008908577555300357) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 1135006070466068532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 745555) (lf 96766553096206) (lf 745555) (lf 745555)) (node (lf 3178765) (lf 8117540273311982485564) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 9060728918) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 927843784665448506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123160269373646) (lf 7231817313704694988822) (lf 123160269373646) (lf 123160269373646)) (lf 3457359)) (node (node (lf 10403094669) (lf 98959670804524) (lf 10403094669) (lf 10403094669)) (node (lf 927851487757353094) (lf 1008919574685155406) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893027) (lf 999902481704517658) (lf 893027) (lf 893027)) (lf 3473789)) (node (node (lf 95668787273862) (lf 1135032458745249836) (lf 95668787273862) (lf 95668787273862)) (node (lf 121509793800333) (lf 7674521151578461880332) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789224625) (lf 12752027684) (lf 132506789224625) (lf 132506789224625)) (lf 1026916381478387758))) (node (node (node (lf 1138699) (lf 102263642112058) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 1080962875072053300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1540278906820018198) (lf 107761669537806) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3490079) (lf 14497071192) (lf 3490079) (lf 3490079))) (node (node (lf 12147925139) (lf 1026943869403299936) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1008908577958264890) (lf 4094074925) (lf 4094074925)) (node (lf 123710025212113) (lf 7305658333195195957270) (lf 123710025212113) (lf 123710025212113)) (lf 3277145)) (node (node (lf 990879889287708812) (lf 123151745204268) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14027399367) (lf 125352782102614) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 999895885037305888) (lf 1958059) (lf 1958059)) (lf 98964972404780)) (node (node (lf 15637749927) (lf 8264979110216524578862) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 7674638245168773726220) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564533) (lf 107763280150566) (lf 7852564533) (lf 7852564533)) (lf 918833289090400308)))) (node (node (node (node (lf 1335435) (lf 98964502642695) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1135002772065714222) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 5903624714399380570126) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020088509751603462204) (lf 999920075367219248) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 918813498284261508) (lf 112159112544332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 131948912230454) (lf 64325255864357) (lf 64325255864357)) (node (lf 122060556427418) (lf 7305631310497920057364) (lf 122060556427418) (lf 122060556427418)) (node (lf 3506485) (lf 118760544075846) (lf 3506485) (lf 3506485))) (node (node (lf 3825475609) (lf 125353386295396) (lf 3825475609) (lf 3825475609)) (node (lf 175925618933792) (lf 1080976068271849548) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678058756990325784612) (lf 7674728322658879438870) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424615)) (node (node (lf 2617548835) (lf 1026932871938015276) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 8855464099248444571744) (lf 13893198019) (lf 13893198019)) (node (lf 1135039063399366860) (lf 107762877497376) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 123154228576300))) (node (node (node (lf 122887) (lf 131948911968263) (lf 122887) (lf 122887)) (node (lf 11142328842320922066958) (lf 8043699249423435006004) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132506252353741) (lf 855771899660337166) (lf 132506252353741) (lf 132506252353741)) (node (lf 3416479) (lf 999920075904090168) (lf 3416479) (lf 3416479))) (node (node (lf 3288473615) (lf 113258154016775) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 138546787434550) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 12751896596) (lf 123709890977997) (lf 123709890977997)) (node (lf 3440961) (lf 127558113624156) (lf 3440961) (lf 3440961))) (node (node (lf 6107127819) (lf 131949851967495) (lf 6107127819) (lf 6107127819)) (node (lf 1026930679425286276) (lf 1026932873683042380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 855771900465643546) (lf 57731273498697) (lf 57731273498697)) (lf 3424627)) (node (node (lf 810740302977712260) (lf 1008926169741606956) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082885) (lf 1135039055949430896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 855780697229885476) (lf 1974385) (lf 1974385)) (lf 9060728876))) (node (node (node (lf 1646727) (lf 1026922978682372154) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 8855419039062914973748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5570600981) (lf 855787292823355406) (lf 5570600981) (lf 5570600981)) (node (lf 3293453) (lf 8560280145480326545468) (lf 3293453) (lf 3293453))) (node (node (lf 14027071633) (lf 1026940570868416602) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 981886979388653626) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212558) (lf 84672461881366) (lf 15034212558) (lf 15034212558)) (lf 3244369)) (node (node (lf 14832328845) (lf 981883680853491756) (lf 14832328845) (lf 14832328845)) (node (lf 1646665) (lf 9298239990318203011150) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 12751945754) (lf 909411) (lf 909411)) (lf 3383707)) (node (node (lf 3288670247) (lf 8456552492) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 6493974566855176880140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 114360215797796) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1080959577006932014))) (node (node (node (lf 5033271307) (lf 981896878013235276) (lf 5033271307) (lf 5033271307)) (node (lf 131953275027624) (lf 1008908577555300406) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973401625) (lf 999913476015652878) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 15570813032) (lf 3227941) (lf 3227941))) (node (node (lf 3691192343) (lf 1135030260326170720) (lf 3691192343) (lf 3691192343)) (node (lf 12685107381) (lf 1026922976467779642) (lf 12685107381) (lf 12685107381)) (node (lf 123710025113761) (lf 999895884366217238) (lf 123710025113761) (lf 123710025113761)) (lf 3473755)) (node (node (lf 990895282853150860) (lf 138546787041324) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14564270277) (lf 8412724223781565628506) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 999900283083882528) (lf 7584194661) (lf 7584194661)) (lf 9060139052)) (node (node (lf 12416589993) (lf 837765196658720814) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 6936804511016068513804) (lf 122609439694991) (lf 122609439694991)) (node (lf 1777849) (lf 855785096081768496) (lf 1777849) (lf 1777849)) (lf 1008905279020367877))))) (node (node (node (node (node (lf 548875) (lf 98962892029957) (lf 548875) (lf 548875)) (node (lf 3020251171) (lf 918829989951537198) (lf 3020251171) (lf 3020251171)) (node (lf 8781587041621250719886) (lf 990896381022142476) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007707) (lf 7231970450385677025328) (lf 1007707) (lf 1007707))) (node (node (lf 13624254603) (lf 1026932871938015239) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 112155958018102) (lf 3691421747) (lf 3691421747)) (node (lf 15101272217) (lf 120955809267726) (lf 15101272217) (lf 15101272217)) (node (lf 3440941) (lf 999913479639531588) (lf 3440941) (lf 3440941))) (node (node (lf 83573018345606) (lf 123154363039840) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819316910) (lf 1135009369001082938) (lf 12819316910) (lf 12819316910)) (node (lf 1013431976714764496) (lf 101165136543766) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375457)) (node (node (lf 157232310468630) (lf 981886979388424236) (lf 157232310468630) (lf 157232310468630)) (node (lf 8560262142083443769540) (lf 1026940568653824090) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 103364830920736) (lf 7315693645) (lf 7315693645)) (lf 112159112134700))) (node (node (node (lf 7158066364012550996100) (lf 112159246352438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 98964502659124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 855766402102116366) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104060407996) (lf 999902483717783608) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 81605370723237347941498886) (lf 1008919575289135182) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 1135026961187029046) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321755) (lf 6493992585651732906004) (lf 6510321755) (lf 6510321755)) (node (lf 3277113) (lf 999917878491414608) (lf 3277113) (lf 3277113))) (node (node (lf 12416393367) (lf 138547391594598) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 981896875798642764) (lf 13624729795) (lf 13624729795)) (node (lf 129757943210180) (lf 999907978994302998) (lf 129757943210180) (lf 129757943210180)) (lf 3359083)) (node (node (lf 1351717) (lf 1008919572671741996) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 123153758863456) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 999913477223612448) (lf 7584210991) (lf 7584210991)) (lf 8926314540))) (node (node (node (lf 1237127) (lf 8456159237) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 918833288486420532) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609906966728) (lf 87970459942926) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3383707) (lf 7969876248729490063420) (lf 3383707) (lf 3383707))) (node (node (lf 3288604689) (lf 125353386082390) (lf 3288604689) (lf 3288604689)) (node (lf 12416622761) (lf 918836584336949306) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 999913476418306068) (lf 16980353243) (lf 16980353243)) (lf 3227975)) (node (node (lf 14698111115) (lf 95661135872044) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990211) (lf 1080976069211586636) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145189) (lf 87971265249306) (lf 16175145189) (lf 16175145189)) (lf 3449251)) (node (node (lf 1368103) (lf 119855223881772) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 11812167728) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 96768029491236) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837765197262700590))) (node (node (node (lf 1253521) (lf 1135009369000722437) (lf 1253521) (lf 1253521)) (node (lf 62125695688745) (lf 9298167918430513791028) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241689621) (lf 936853185627815950) (lf 6241689621) (lf 6241689621)) (node (lf 3178773) (lf 122058945577028) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 1135026961187028997) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 8265123232001670463546) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332555735073) (lf 7674566193072293806102) (lf 53332555735073) (lf 53332555735073)) (lf 3473749)) (node (node (lf 12684894349) (lf 1135006070465789996) (lf 12684894349) (lf 12684894349)) (node (lf 5436416069) (lf 1135026961187029078) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 8560280126788628873242) (lf 811051) (lf 811051)) (lf 3539327)) (node (node (lf 7046766629) (lf 810743598894448686) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 7674566187574735667212) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 8117360117232259432486) (lf 811059) (lf 811059)) (lf 95666438127662)))) (node (node (node (node (lf 1335429) (lf 1080962875676033076) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 981880384734838830) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (node (lf 68727329235005) (lf 936853187909517360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1155085) (lf 1080976069681348684) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1135019264605519926) (lf 3691405347) (lf 3691405347)) (node (lf 12765696388745191374874) (lf 855766402504769556) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3457327) (lf 120959433146436) (lf 3457327) (lf 3457327))) (node (node (lf 1677910037) (lf 1080989263820882020) (lf 1677910037) (lf 1677910037)) (node (lf 4094107697) (lf 1135009369135480890) (lf 4094107697) (lf 4094107697)) (node (lf 1013430876934635680) (lf 103364159832086) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375461)) (node (node (lf 1318945) (lf 1080966172666970156) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 1080983764853375066) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 990896382364319776) (lf 7315497005) (lf 7315497005)) (lf 8926183468))) (node (node (node (lf 303109) (lf 123154362794038) (lf 303109) (lf 303109)) (node (lf 90673421238059478307602444) (lf 8412553066105004310580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085573321) (lf 999881590177972238) (lf 123709085573321) (lf 123709085573321)) (node (lf 25636626554) (lf 122058542874680) (lf 25636626554) (lf 25636626554))) (node (node (lf 927820697673220230) (lf 113258758193230) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101167217803412) (lf 1135030259721961526) (lf 101167217803412) (lf 101167217803412)) (node (lf 8389369947) (lf 96766955749396) (lf 8389369947) (lf 8389369947)) (node (lf 3440955) (lf 120960238452816) (lf 3440955) (lf 3440955))) (node (node (lf 14563877013) (lf 8926511206) (lf 14563877013) (lf 14563877013)) (node (lf 6778593349) (lf 8412724216084984234060) (lf 6778593349) (lf 6778593349)) (node (lf 129757741613220) (lf 114359276273686) (lf 129757741613220) (lf 129757741613220)) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 113258154016812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1135032458745266276) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 118757993938976) (lf 8523735119) (lf 8523735119)) (lf 138546786959365))) (node (node (node (lf 335889) (lf 102260353220613) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 927840487741177908) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609906933904) (lf 855780695753490446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260681) (lf 8117504244514963456060) (lf 3260681) (lf 3260681))) (node (node (lf 10805715087) (lf 138547525812310) (lf 10805715087) (lf 10805715087)) (node (lf 11585104750433446281258) (lf 9298077849736501100602) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980353229) (lf 120956211920916) (lf 16980353229) (lf 16980353229)) (lf 3457357)) (node (node (lf 10805797005) (lf 1026916379263352876) (lf 10805797005) (lf 10805797005)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145129) (lf 96767358402586) (lf 16175145129) (lf 16175145129)) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 123153758814252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 999880490532110348) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 8117414159328276348964) (lf 132507057856721) (lf 132507057856721)) (lf 981880385204600878))) (node (node (node (lf 1646745) (lf 102263037575173) (lf 1646745) (lf 1646745)) (node (lf 7583703085) (lf 1026919679543509044) (lf 7583703085) (lf 7583703085)) (node (lf 1540279456911474758) (lf 12751847438) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 3162391) (lf 990906279982235728) (lf 3162391) (lf 3162391))) (node (node (lf 84672462880915) (lf 119855223881733) (lf 84672462880915) (lf 84672462880915)) (node (lf 8389107771) (lf 9298140900131284402234) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323032608) (lf 87970996813846) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473751)) (node (node (lf 14832607381) (lf 113254932594732) (lf 14832607381) (lf 14832607381)) (node (lf 7047094345) (lf 1135030259721961558) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 855780696961450016) (lf 1941707) (lf 1941707)) (lf 95666437472300)) (node (node (lf 11342766245) (lf 7600896323561772761134) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 90169349013516) (lf 122609573945547) (lf 122609573945547)) (node (lf 1024117) (lf 101166210285606) (lf 1024117) (lf 1024117)) (lf 837768495797583924)))) (node (node (node (node (lf 1335431) (lf 1135006071204577332) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1026916381008625710) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 999920072951300108) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050675216444) (lf 108863462883376) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9887797121270329483268) (lf 1135019264605519879) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 1080977167783411766) (lf 1482805) (lf 1482805)) (node (lf 122610379350219) (lf 82473304375316) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391797) (lf 114362497499206) (lf 3391797) (lf 3391797))) (node (node (lf 2214797333) (lf 1135032458745249799) (lf 2214797333) (lf 2214797333)) (node (lf 175925887434800) (lf 981896874993303628) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731139018789) (lf 990896381693231126) (lf 57731139018789) (lf 57731139018789)) (lf 3506533)) (node (node (lf 15100813465) (lf 112155958018092) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 1080983765792981082) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 7969876233336327274528) (lf 16980484325) (lf 16980484325)) (lf 119852807585799))) (node (node (node (lf 1351813) (lf 8926314550) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013457958) (lf 837768495193604148) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595473) (lf 7674539167076483022862) (lf 132505178595473) (lf 132505178595473)) (node (lf 3195139) (lf 999907981276004408) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 1135020364721520718) (lf 1187857) (lf 1187857)) (node (lf 1396146674501828630) (lf 1135032458745249846) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 68725987057741) (lf 8117414150532183326740) (lf 68725987057741) (lf 68725987057741)) (node (lf 3350935) (lf 120960775323736) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576596) (lf 1135039056553410672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 1008918475173527628) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209366475784230) (lf 8560280124589605617686) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3482023)) (node (node (lf 125905424130211) (lf 131948912230444) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344237589254090412032012) (lf 1135039055815114854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 14899478560) (lf 16175194287) (lf 16175194287)) (lf 8456077317))) (node (node (node (lf 1187975) (lf 1008908580172857402) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 98964502921268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 855785093800067086) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 999917877149237308) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 1008926172358901850) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 8855364999165921312826) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269373646) (lf 7674539171474529533974) (lf 123160269373646) (lf 123160269373646)) (lf 3490127)) (node (node (lf 12684845205) (lf 837768490630152236) (lf 12684845205) (lf 12684845205)) (node (lf 109964519030918) (lf 8855464089352839921742) (lf 109964519030918) (lf 109964519030918)) (node (lf 1007725) (lf 103364428267546) (lf 1007725) (lf 1007725)) (lf 3506557)) (node (node (lf 95668720124038) (lf 125352782102572) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886822541) (lf 8117243009348296425484) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587536) (lf 107763145932836) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 95664357097477))) (node (node (node (lf 1006739467) (lf 927853682484691020) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849705) (lf 1135006070600597556) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 999907978457432078) (lf 1777753) (lf 1777753)) (node (lf 3522847) (lf 122060556189788) (lf 3522847) (lf 3522847))) (node (node (lf 12147957909) (lf 123152148201477) (lf 12147957909) (lf 12147957909)) (node (lf 8389107765) (lf 8855446063959214129210) (lf 8389107765) (lf 8389107765)) (node (lf 123710025212065) (lf 8117315072439892623382) (lf 123710025212065) (lf 123710025212065)) (lf 3359067)) (node (node (lf 990895282853200020) (lf 125351036895276) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14564270279) (lf 1135039055815114838) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 96767761055776) (lf 1663147) (lf 1663147)) (lf 98965106622508)) (node (node (lf 11879653541) (lf 8412553062806469427246) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 8117360102938608271372) (lf 122609573945487) (lf 122609573945487)) (node (lf 958517) (lf 8117504232420335550502) (lf 958517) (lf 958517)) (lf 98961818288133)))) (node (node (node (node (lf 1597579) (lf 98965107228724) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 1008905279020384308) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395921) (lf 855765302590472206) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127525053) (lf 120958090969136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1171471) (lf 112158642372615) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 138546787303478) (lf 33538661720085) (lf 33538661720085)) (node (lf 999920078253801626) (lf 7674566191972782178324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 999920076843614278) (lf 3522869) (lf 3522869))) (node (node (lf 5972959257) (lf 131948912361477) (lf 5972959257) (lf 5972959257)) (node (lf 1441184869865881632) (lf 1135019264605601868) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 8117450180428713984022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457383)) (node (node (lf 2885984291) (lf 112157031759916) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 9298185957018279116896) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 8117459193125526880288) (lf 1957999) (lf 1957999)) (lf 123154362794028))) (node (node (node (lf 188423) (lf 131950455947318) (lf 188423) (lf 188423)) (node (lf 105015240155307) (lf 8265060178308352278580) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556881) (lf 7231844330904412749838) (lf 123709085556881) (lf 123709085556881)) (node (lf 3449251) (lf 120958627840056) (lf 3449251) (lf 3449251))) (node (node (lf 5435957263) (lf 113258758389838) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 1135039055815114806) (lf 3825655861) (lf 3825655861)) (node (lf 139103322218715) (lf 8117450179329202356244) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473729) (lf 15571075176) (lf 3473729) (lf 3473729))) (node (node (lf 6107389979) (lf 131950456062064) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 1080976068271980620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 7231844337501482516506) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473779)) (node (node (lf 1026913085091496068) (lf 1026940568519524396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301387) (lf 104463671779350) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856913489) (lf 7231916400593078714404) (lf 62129856913489) (lf 62129856913489)) (lf 810743599364210734))) (node (node (node (lf 1187973) (lf 102263507697722) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 9298140896832749518900) (lf 1450033) (lf 1450033)) (node (lf 6241853509) (lf 8117414147233648443406) (lf 6241853509) (lf 6241853509)) (node (lf 3326221) (lf 120958896275516) (lf 3326221) (lf 3326221))) (node (node (lf 14027202705) (lf 119853613268997) (lf 14027202705) (lf 14027202705)) (node (lf 104466222637226) (lf 1008908577555529786) (lf 104466222637226) (lf 104466222637226)) (node (lf 14967062734) (lf 6789122477532624715798) (lf 14967062734) (lf 14967062734)) (lf 3260753)) (node (node (lf 14832607387) (lf 1008905279020367916) (lf 14832607387) (lf 14832607387)) (node (lf 4899528773) (lf 1080977168723214414) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 8117450182627737239578) (lf 1007727) (lf 1007727)) (lf 3408255)) (node (node (lf 3825541159) (lf 1135039055815114796) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 6789122472035066576908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367650955440) (lf 8117540260117842952228) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1080959577141149742))) (node (node (node (lf 1812062219) (lf 1008918473160097799) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026295952) (lf 1026922976333217846) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510288969) (lf 114358739402766) (lf 6510288969) (lf 6510288969)) (node (lf 3260709) (lf 7674737355146901635140) (lf 3260709) (lf 3260709))) (node (node (lf 5838675991) (lf 1135030260460388448) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 8855464078357723643962) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961617) (lf 96767089967126) (lf 123709890961617) (lf 123709890961617)) (lf 3490139)) (node (node (lf 2214813719) (lf 8456159276) (lf 2214813719) (lf 2214813719)) (node (lf 15638012101) (lf 1008926170144309338) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 101165807632416) (lf 8389533805) (lf 8389533805)) (lf 102258474057733)) (node (node (lf 15637815465) (lf 918829987267182638) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 999900281741705228) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638143161) (lf 999900284157624368) (lf 15638143161) (lf 15638143161)) (lf 1008905281503756340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98964972814388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 9298086850338686091310) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297806) (lf 12751831052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007675) (lf 999902483180912688) (lf 1007675) (lf 1007675))) (node (node (lf 10403045515) (lf 112157031759877) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1008918473160097846) (lf 3959857203) (lf 3959857203)) (node (lf 123159866572952) (lf 14899331086) (lf 123159866572952) (lf 123159866572952)) (node (lf 3457325) (lf 114362363281476) (lf 3457325) (lf 3457325))) (node (node (lf 83573018345606) (lf 125351171489797) (lf 83573018345606) (lf 83573018345606)) (node (lf 1564858) (lf 102263037935674) (lf 1564858) (lf 1564858)) (node (lf 1013431976714764448) (lf 855787293360226326) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408225)) (node (node (lf 157232310468622) (lf 1008908577555300396) (lf 157232310468622) (lf 157232310468622)) (node (lf 1663051) (lf 8855464095949909688410) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 882809991307231264) (lf 7315693613) (lf 7315693613)) (lf 113258623778860))) (node (node (node (lf 1089541) (lf 113258623778870) (lf 1089541) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 7527109350565335220276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553901350691461164236816) (lf 7231799294908138962958) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104060407996) (lf 8560136028093227171896) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 113811198713999) (lf 1026933973664432206) (lf 113811198713999) (lf 113811198713999)) (node (lf 846777897163456660) (lf 119855223881782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332555817037) (lf 6789140490831622602772) (lf 53332555817037) (lf 53332555817037)) (node (lf 3309881) (lf 118761215164496) (lf 3309881) (lf 3309881))) (node (node (lf 14563877015) (lf 138546787434503) (lf 14563877015) (lf 14563877015)) (node (lf 111063963566275) (lf 8855419052257054507084) (lf 111063963566275) (lf 111063963566275)) (node (lf 129757943210148) (lf 108861718052886) (lf 129757943210148) (lf 129757943210148)) (lf 3391851)) (node (node (lf 29140078338083) (lf 1026933971449659436) (lf 29140078338083) (lf 29140078338083)) (node (lf 51132458688581) (lf 9298240000213807661152) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735143) (lf 114359947362336) (lf 8523735143) (lf 8523735143)) (lf 9060532268))) (node (node (node (lf 1368199) (lf 8926511158) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 8265069185507607035956) (lf 131404458762415) (lf 131404458762415)) (node (lf 8265082710607389065360) (lf 90169483231246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 8117450201319434911804) (lf 3178761) (lf 3178761))) (node (node (lf 5436088337) (lf 131950455947350) (lf 5436088337) (lf 5436088337)) (node (lf 12416622745) (lf 8265060181606887161914) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 8117540251321749930004) (lf 139103322218701) (lf 139103322218701)) (lf 3342663)) (node (node (lf 14698373275) (lf 837765192095219756) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883331) (lf 1135019264740130892) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638241481) (lf 999889287564787738) (lf 15638241481) (lf 15638241481)) (lf 3187075)) (node (node (lf 56628003282983) (lf 1026943867054456876) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323589) (lf 855762003921321996) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074449) (lf 855785095276462116) (lf 132507192074449) (lf 132507192074449)) (lf 918829990421299246))) (node (node (node (lf 1384593) (lf 1135009369605242938) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 1008905281033994292) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711205956) (lf 972881982646845454) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 3195157) (lf 13154893892) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 1135026961791287386) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 8412697184591615311930) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 7969714098252183502870) (lf 53332287299617) (lf 53332287299617)) (lf 3490133)) (node (node (lf 14832377997) (lf 98964502642732) (lf 14832377997) (lf 14832377997)) (node (lf 5973286981) (lf 119855223881814) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 120956614574106) (lf 614443) (lf 614443)) (lf 9060139013)) (node (node (lf 3825606697) (lf 918829986595913774) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 8117288045344570212364) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987)) (lf 95666572345390)))) (node (node (node (node (lf 1597573) (lf 1135006070465789957) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1008901980888498222) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 999913475881435148) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792364093) (lf 122058542809136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9887652990688889487364) (lf 1080976069815566412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 112158642372662) (lf 3691405331) (lf 3691405331)) (node (lf 12765696388745191309338) (lf 7674521155976508391444) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3522863) (lf 14899773508) (lf 3522863) (lf 3522863))) (node (node (lf 2214797335) (lf 1080989263955099748) (lf 2214797335) (lf 2214797335)) (node (lf 4094107681) (lf 927853679196356684) (lf 4094107681) (lf 4094107681)) (node (lf 827491) (lf 882809990636142614) (lf 827491) (lf 827491)) (lf 3391845)) (node (node (lf 270361) (lf 1135009369000722476) (lf 270361) (lf 270361)) (node (lf 6107521091) (lf 1135026961187127386) (lf 6107521091) (lf 6107521091)) (node (lf 16175177957) (lf 122058542678048) (lf 16175177957) (lf 16175177957)) (lf 9060401196))) (node (node (node (lf 565253) (lf 125351036895237) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 837768493582991412) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 82472901722126) (lf 132505178595529) (lf 132505178595529)) (node (lf 210015244730478) (lf 1044939579503476792) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 7600842263877932630150) (lf 1080977169192976462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366241058964) (lf 123153758814262) (lf 103366241058964) (lf 103366241058964)) (node (lf 68725718605901) (lf 101165002326036) (lf 68725718605901) (lf 68725718605901)) (node (lf 3473723) (lf 14899871824) (lf 3473723) (lf 3473723))) (node (node (lf 12416458905) (lf 9060728934) (lf 12416458905) (lf 12416458905)) (node (lf 6778626117) (lf 1008918473562914892) (lf 6778626117) (lf 6778626117)) (node (lf 57731273252903) (lf 999917874599100438) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 88255274414891845003001860) (lf 119852807929900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140365) (lf 125352782119012) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 999920074293477408) (lf 8523735087) (lf 8523735087)) (lf 138547391594540))) (node (node (node (lf 335897) (lf 102263641784378) (lf 335897) (lf 335897)) (node (lf 131404458745999) (lf 1008905279020646452) (lf 131404458745999) (lf 131404458745999)) (node (lf 8855446076609772716176) (lf 8117360104038119899150) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293449) (lf 999913479102660668) (lf 3293449) (lf 3293449))) (node (node (lf 11879456911) (lf 8456421381) (lf 11879456911) (lf 11879456911)) (node (lf 11585104750433446281242) (lf 918836587021303866) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520908) (lf 14899380244) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3490125)) (node (node (lf 12684894363) (lf 1135002771930857516) (lf 12684894363) (lf 12684894363)) (node (lf 113812943986883) (lf 8855446074954330406990) (lf 113812943986883) (lf 113812943986883)) (node (lf 1080992018976014504) (lf 855785094605373466) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3416479)) (node (node (lf 783718705347707014) (lf 125351171489836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 855766401967898636) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856689) (lf 999902482375606308) (lf 132507057856689) (lf 132507057856689)) (lf 981880385338818606))) (node (node (node (lf 1646761) (lf 102263507894330) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 1080962874132447284) (lf 7583703081) (lf 7583703081)) (node (lf 1540279456911474710) (lf 8117450176030667472910) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 3211543) (lf 13960200272) (lf 3211543) (lf 3211543))) (node (node (lf 3556974613) (lf 119855828156506) (lf 3556974613) (lf 3556974613)) (node (lf 33539064504365) (lf 981886981804605498) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401054597152) (lf 6789140491931134230550) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490135)) (node (node (lf 14832607373) (lf 5771804716) (lf 14832607373) (lf 14832607373)) (node (lf 7047159881) (lf 123153758814294) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 7674638256163890004000) (lf 1941675) (lf 1941675)) (lf 95666571690028)) (node (node (lf 11879653543) (lf 837765193974366254) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 6789194529629104635916) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 103365233573926) (lf 8389566517) (lf 8389566517)) (lf 918833288956182580)))) (node (node (node (node (lf 1597575) (lf 98964502642693) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 9298239972726016966702) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 120955675049996) (lf 53331750412305) (lf 53331750412305)) (node (lf 14020088513050138345532) (lf 114361021104176) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 13758472331) (lf 1135019265344110668) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286613) (lf 123151745466422) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350171) (lf 855771900062990356) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424565) (lf 8117540278809540624454) (lf 3424565) (lf 3424565))) (node (node (lf 3825410069) (lf 1135032459483644004) (lf 3825410069) (lf 3825410069)) (node (lf 175925887434784) (lf 1008918473160179788) (lf 175925887434784) (lf 175925887434784)) (node (lf 107598678076773038304280644) (lf 122058542596118) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539301)) (node (node (lf 15100813457) (lf 981896874993221676) (lf 15100813457) (lf 15100813457)) (node (lf 14698520779) (lf 1135026961321525338) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 8117450185926272122912) (lf 15906676941) (lf 15906676941)) (lf 119855827861548))) (node (node (node (lf 1613957) (lf 131948911968261) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457934) (lf 7600977391653600460852) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085556937) (lf 8117261024846317568014) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 999913478834225208) (lf 3227907) (lf 3227907))) (node (node (lf 1140973581) (lf 1135020364855738446) (lf 1140973581) (lf 1140973581)) (node (lf 1396146674501730326) (lf 125352782102582) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 8389369933) (lf 103364025614356) (lf 8389369933) (lf 8389369933)) (node (lf 3375425) (lf 14899937368) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 131949851967493) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 8855464088253328293964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 120956346138646) (lf 1908841) (lf 1908841)) (lf 3359091)) (node (node (lf 125906229436579) (lf 138546787303468) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939107644646129676) (lf 131949851967590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040714415) (lf 8560036937906308562980) (lf 16040714415) (lf 16040714415)) (lf 8926511148))) (node (node (node (lf 1253511) (lf 1026922976333217797) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 8265123228703135580212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 999900281875922958) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 118759872987196) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 1026940568519524357) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 9298086856935755857978) (lf 105016045559979) (lf 105016045559979)) (node (lf 15034212570) (lf 8117261029244364079126) (lf 15034212570) (lf 15034212570)) (lf 3178833)) (node (node (lf 14832328853) (lf 918833285130780716) (lf 14832328853) (lf 14832328853)) (node (lf 113263121064070) (lf 9298185947122674466894) (lf 113263121064070) (lf 113263121064070)) (node (lf 893003) (lf 990896381961666586) (lf 893003) (lf 893003)) (lf 3539325)) (node (node (lf 1384489) (lf 131948912361516) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 82472767504396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 8117459195324550135844) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 95666437931054))) (node (node (node (lf 1812045835) (lf 112159246434380) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849681) (lf 918836583665713206) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510288983) (lf 108861181181966) (lf 6510288983) (lf 6510288983)) (node (lf 3178789) (lf 14765506652) (lf 3178789) (lf 3178789))) (node (node (lf 810731505810817156) (lf 123154362843232) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107757) (lf 9298167921729048674362) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179345) (lf 855780696290361366) (lf 123710025179345) (lf 123710025179345)) (lf 3391835)) (node (node (lf 990895282853200012) (lf 6845546540) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15638012103) (lf 131949851967574) (lf 15638012103) (lf 15638012103)) (node (lf 130857723052202) (lf 855785095008026656) (lf 130857723052202) (lf 130857723052202)) (lf 3624239109)) (node (node (lf 12416524453) (lf 8855274920576303972398) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 999895883695128588) (lf 131405666967695) (lf 131405666967695)) (node (lf 1908953) (lf 120957419880486) (lf 1908953) (lf 1908953)) (lf 981883683739484212)))) (node (node (node (node (lf 1335443) (lf 102263507337270) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 1026919677798301748) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 999880490666328078) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980476124) (lf 14899609648) (lf 16980476124) (lf 16980476124))) (node (node (lf 3154255887) (lf 112159246762060) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 1008926169741606966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960977551514) (lf 7969714097152671875092) (lf 120960977551514) (lf 120960977551514)) (node (lf 3359031) (lf 120959567364166) (lf 3359031) (lf 3359031))) (node (node (lf 5973155865) (lf 131950321729638) (lf 5973155865) (lf 5973155865)) (node (lf 1597507) (lf 112158642454604) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 999906879482658838) (lf 130307766132901) (lf 130307766132901)) (lf 3506535)) (node (node (lf 11208532131) (lf 1080976068271767596) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 1026943868799320160) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 999907979665391648) (lf 7584211047) (lf 7584211047)) (lf 125351036813317))) (node (node (node (lf 319495) (lf 138546787041285) (lf 319495) (lf 319495)) (node (lf 97318524510351) (lf 8412634130898297126964) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 7674566188674247294990) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 14899675192) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 119852807929861) (lf 2214731789) (lf 2214731789)) (node (lf 3825639465) (lf 131949851967542) (lf 3825639465) (lf 3825639465)) (node (lf 15101305051) (lf 107762072190996) (lf 15101305051) (lf 15101305051)) (lf 3506497)) (node (node (lf 12550627475) (lf 138546921832453) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 1135019264605732940) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282128667113555558440) (lf 7674566195271317061658) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506547)) (node (node (lf 8412526037914533249156) (lf 119853613269036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 891803993939427366) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 7674638258362913259556) (lf 62129454063665) (lf 62129454063665)) (lf 810743599498428462))) (node (node (node (lf 1253509) (lf 1080966172666970117) (lf 1253509) (lf 1253509)) (node (lf 3288719405) (lf 981883683269722164) (lf 3288719405) (lf 3288719405)) (node (lf 7852499033) (lf 999902480899211278) (lf 7852499033) (lf 7852499033)) (node (lf 3162383) (lf 14899707964) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 119855827959898) (lf 1204243) (lf 1204243)) (node (lf 104466222637210) (lf 102261427191866) (lf 104466222637210) (lf 104466222637210)) (node (lf 1843297) (lf 855771900197208086) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 10805747853) (lf 1026919677798285356) (lf 10805747853) (lf 10805747853)) (node (lf 5436416071) (lf 1135020364251758670) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 8117504225823265783834) (lf 909387) (lf 909387)) (lf 3441023)) (node (node (lf 7046766631) (lf 131949851967532) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 6936696424625011425292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085497268139327664) (lf 120957285662756) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1135002771930857477))) (node (node (node (lf 9597722763) (lf 1008918475777507404) (lf 9597722763) (lf 9597722763)) (node (lf 131953275027600) (lf 1080966172666970166) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510288921) (lf 999917874062229518) (lf 6510288921) (lf 6510288921)) (node (lf 3309861) (lf 999907982081310788) (lf 3309861) (lf 3309861))) (node (node (lf 5838659603) (lf 123153758814213) (lf 5838659603) (lf 5838659603)) (node (lf 16980091067) (lf 9298185936127558189114) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961569) (lf 855785094336938006) (lf 123709890961569) (lf 123709890961569)) (lf 3539291)) (node (node (lf 2214813711) (lf 918836583665713196) (lf 2214813711) (lf 2214813711)) (node (lf 14564335817) (lf 8855446081551400173658) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 855787294031314976) (lf 7584194637) (lf 7584194637)) (lf 102263507337260)) (node (node (lf 15637881001) (lf 8265060175009817395246) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491791) (lf 8117414146134136815628) (lf 131406606491791) (lf 131406606491791)) (node (lf 15571026104) (lf 8560118009296671146032) (lf 15571026104) (lf 15571026104)) (lf 1008905279020367879))))))
set_option maxRecDepth 524288 in
private def p28325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c443a28750a0330494038466d8e8e19b280bc48500e13fee0978ffa8e731d3c39c85e88ccf1d243335015895a2e0a809c051011e404632a8648a01f12dc590500da01a12942558b32a01b2e042588b28a0171214804c44300e11a8e3a286a2a00f17cc39dc7450e7617a234ac74f0d291bc63a186f08cbf1d1c32f50058b4e10141a086311ec214c2801c20705d63d1a376c46d0dda14c2800c4ab168d3ffe36c86558e9219527fec1311ff703640384ff9869222a27fbc8db11b201c27fac6790c913fce77286a09fe3192c3a186da8cf71d0c33d4fef9232246c0384fed9d8e0c527f5c13300e13fa610382f105a13f9e088811f08dd3f9676685ed0aae18427f1c2d11dfa124a7f0c605051604f477a848d1dfb1acc36186fe8c5b181c31646f589da3bf437a4fdf9d7e3f7606c81989fb7040437c84731fb31d143754fd78e161b527eac0dd00e13f4e36186b29fa31cd438e4fcf88ee3ada7e6c25f046d3f2e3a58fc98eb61d647874fc78e0e13aa7e2cf010e953d1e3038f469e27181c09e8ecb059e159c7894fc388aa122a7e0c0dd089e01bc14146458dea064c322870509d93efe3a787069e9314447a44fbd819e02b27ddc3490a613ee621584049f6f0bdc12f83189f6b0e4c1eb4fb386fa01c27d8cfaf05c5193632680509f5f15d424f46a78e061a9a7d6c45508dd3eae32286829f53164c2ea4fa78e5615a27bfc39d1efd3e9625e86229f47040469c4fa186923a827cfc6010c5918ee31d874c9f3b10442e24f538c0a0e2c2c48f529f3719143a586129f3308342bb4f7d9efa1baa7cbc6b706313e563ad86f49f27157c7874f91832613b27c7c6010b160bdc12f86171f1b0c647c5c74d0e9e1ae2384c6010eb21d74322863b0e961bdc7c546418c821c227c5c48f091a155c2f086109f1303ac0854f8788ee11ba13fc1fd04f109ee13f806704f53e1604e84069f0716247bc4f818b5e3c3a7bfc5b30aed3df63a2875e9ef70e7c1cd80249ef3180c3088f778d1e18ae30185a70c553dd628885349ee7162430dc5ed0c351c9632287250ad13dc62b4874b0eb61c9237ec6410df93dbe3a58f6d8c8a1d6459e4f6b8e9e1bda7b4c399072a00927b3cf0f0897112c37b4f658b021d64322872f1ec709b42e14f618e361d7a7afc4151cdd3d763a986cd8e6a1b327adc74d0e9e1cc26e3c1eb03ca371a7accec50e5d3d5e08084729eab114c255848a9ea71d7431d86f70eb219143a584af0c2217842454f518b423c3a7a7c26d0b893d362ca85269e7f0274202468f9e7e1d62321c6430d1d18fe301863e8e371d1438d4f4b8406098411a47278e4e15a27a4c3490a691bb638e87350dd918fe101863e9e7718c479d82348c7f18c43b0863f0d1a097c11a4f4785160b327a2c12702093d0e228846c8c53180c314463d8dea1d6c36446298e3618f43af86289e831bd479fc75b0e953cf639a868c9e771a3439a8760820f02cc058801900ca041a79cc0e701ed3cde02886a50c9b1cb4326435386420d4a79ac04703de09040e7404b809a012c03b808e9e6700cc09580709e4b0ddc7924f31833e06f2192c049064a0e4c1a84f2f85e23b8a796c5970b26153a1fcc3f9064a0d421acc3591e5a0d5c1aa83f106420f5a796c37106e60f5a1acc3f906b13cae1c985769e4b011c7924f29808e07c40384f27872e15da792c1d100460d52791c2af05913c860a5814f055d3c7e0af8165055d19e63a486789e3707b478d4f1d825e066278dc047033e074278cc5070a0a06540cb8f17886e01c278ac6010d521ac432286410e961bf4246848f0bc2155c30c4f138bce1242788c5950c413c3e30186309e1b0e040384f0b8e9619143548737059a15942f44f098aa615642f482cd1e0f1cec3a286ac9dd313447744f0580ca121a781c45108ee11b2780c75b0d513bfe77984e89dfb1d6c382444b8c761d72222c44500d2112a77dc6030b5e08243178ee705a13b6628785f30b0e3b6277cc6f508a60cbc32286e108cd3bc623b84e89dc30e5c24f4b8d85ee397a59ec6030b5a18a2537c5990c4d1aae35586fd0c8229ba355cbb70d563be45c68ee1176a180c7788b3d0c4d3bc62298ef0967b2edc3558ef9171a3b845da86030ade166459e838b094e123c09b813d05c62c0a77ccee11dee2ed2360c6430d813bde262862294df1d8c5374ef5827a0b52779cec50e093bc625184c5099a2e3459e838b09153bbe08081849ddb185c2ac82cc9dd70ccc0124ee9873a1262770c6031dc2180c4eb84b31d853b4e2f7858b05f2184a355cbb70c061aac5818ee90c8a1d2c17f8bb509660b9c76986169dd31d64537cedd176d1aae3018a6f176a1aac770c74b0c8a3b82355c2e70c063b743ae863b0d563ba42f182cd040e275a774c4b30c293b8e3018ee30c8a1d2c76b86ab0c761d743164ed7859e178c76b4ee78eba3b963a786aa9dc7180c770c7590c5929be3018a6f1dbf1aac31d875d1dbb180c3164a6f85ce0c044eb8a6f040e3b6e14382cc9db306ac28e4ed785a215643094ed58c061bd437b86450c761d2c3ae86110aa218a2769c58b13ad3b4630185af04063b3e31585690eba1c9e3a787269d9b181422984ad09153b2e302813d05a13b2612f85af062a18ac763c6b71d8b1d6c3ac4ec38b160bdc30b4ec18962119a1acc32506b13afe032806b0505) (ReplayFast.packedGroup 6 0x2fb60228f449077010c7de48378856326a3acc5931eed1cae2c990508e3b00cc79c435380920d4a375c0451f110fe602483f88d1b07b4798461783e63c920e7c047039d074602381d086ab01241aa435180920d421abc04906ad074e02381d2837b00d40de45b9898229ba057c043015d02ce02180b2821701140854109808a0422058c043016102ae02180aa815b010c056409b8062026a07bc03301ed04160228104837700d40dd41c3806a070a0dfc035037d070601a81c0867300dc19c4337806e0cda19ec03706790cee01b833a867f00dc19f45358c023b4a299c0432099147e3009034847700d469e42318b1e40920eacabd04620752119c1931f1d08c655c8a9b0c0227a40848abf0c6208c482f87610e6a1c74346856d0ad616ac288853506820d2454a8405013a08ec10189788463418455c89e90b56180455f86310ec21cd438e85110a6214cc0e390690ada15ac7dd8a95200a1cac3ac875b0e961c342bc82310ad208cc033906d01963cb42a78a8b0a3e12d44bc8617074f087410c8bec8467180441c80710156152403f8ab30bd6145c308832909460e9c1ec8a8a83ab2ae454d8abd0212075455f85b90c561d7c3a286eb046614dc2ff84751e8641840848ab9153616e4119852f20ce042455c8a9b0b7208cc0f483e3107620dc835830b1a3239bc07e818120ca364426f8198a0d70c2c73c83ff18d908ce83089e9157e144431587610e6a1c7429981c70b5614c483481c507c608ca0eacab9157a07548308109153627a455f85110c561d8439a871d0a66071c2d5853120d23eec0e28233907208c48358ab30a9201c4836830b04660334837c1931b2141b605a883b106e0c2c68c8e6f01fa416a835c62b0ec21cd439587590eb61c3428886010b0617ac28b8f790ad20ca425183a7070e0f5c5455069861639ea831c5891515075655e906303aa419e03381d320d1075655c89e90b5614443009067157e18c43b087350e3a14d41a0906903aa006c0558405073a0e4c5518f53151541a61858df0a0cf27a454d8ab906ae2a5405880a3069231da319c633000d4196064905aa0c7417c55e50618616384282fc5370bfe11d455c852f153627a43008abf0c621d7c3a286eb1e85417627c8486a0b70d7c80e49dd81560224045c08b0aed253e4ee826704da253a4eeca1704be277282ccd851ca2139c72b50579b0a38a41898e08a0ab05ec0ba8081013514ce2d38532a09b03441f79047811602b2822c043008e095281fc5870356089281ac6050c062e5a318c5ab0c61405e287851117593a4671f83131b6908ce63682331be137ce6f98e909f7f14347d5c483202d3276242850a993716cc1c984069837327460d83e5193534f602c8015037d33866628c1f07ca330a61ecc3d19c2060c69e4d419a8233a40c18c409eef16cc21585da9b9714442d58dca8e9b3efc3a64dcb839614ca677c60120691aa67d586a890bb17ac2c186138c02184a317c62f006e40946778f771b96217442c87a1040e20c47a386b30d861d9481dc62b121121763178dcb19de00dc8128f770c02160c2f586130e961d6c3548e831eee411c3d2900310b9372e3178cef1b953dde17b82ed0efd372e3008037204a21bc48c87b7108e0bb42c185eb1eee400a677d0330c5e33bc822904d006e409440185830bd63a0c40346878e6a1a1a677c62f052a017c03082c905ea17bc01b90252076002c02f8053020a00d46e588470f6e234415e81ab020233ba81dc91920761e826e5c5ef0b060bd474180350f4a372c81f50539ba232dc14c8e289b970af40d58dcaa0a300c401b843b07c1413e1c68ecca09b0b9c17b90490ee5412e2d985d6a09300cc01a82aea08f20c42f5903e8e2700cc01a87130fd1411601980350e262062821c5b308621022820cec7062d40fe41888350b063a0a30ac6010c293b6e1048edaa07b162c741503b8b1640e67418908a06f115424650359f96184a369c7350da53e6e0c983169eef3e6c3544e838c023ddc3094df39be614bc741469983561a62817c1ab205d40c63038209059918be01a90311ba600dc81289130c5e14dc3d7903110821a644088307206700cc01a871385f60aba34cc5870a1e17cc1798285057a146414f87130e6a1a62818c62f006e409448987af0356204401980350bf20ab2817c5f30a1e161c12f820305e6146411287110e8a1a1231fc25f0c7d40b614282bd056540ae2b985da9e0f3c1c2f4502983962102808d01100a1409e11f824505c9408e0289011012937562d984310ba923ee02e806104f1232e1978dd4916b064c6cd462f8c5e250236acf010d6d18be31788b50b6617542068431085623ec44989251196169c78787590eb61c142588ef08c7f080c11a463d8c7a0eca317c5ad0c0600dc81289130a1e18bc2da89250fc218c43b087350e3a18fc42081cb0a6918be31788fb0b5a180c2ea840d0876224c1c4863f07ce1b5438587630c6118fe4928349119518be1f184df0c7e16d42ea805d00c618bc223463f8f5e24943f085ad1082072c31f462f885622d43178397204540962a28524a04723ec02f805d03321364473c1931b6918be2d68603006200dc1ef862f09461d743a786f70986239c229838d0915408639a8712a03f169c298464b8e86192c028501d884a3fc67f880509feb01447fa81aca037)) (q (ReplayFast.packedGroup 6 0x169c78787611fa21b4c3018511152a13741a48389097a3dd41f587230c46071404e80a3040e27a453f825505fa3afc38fc1fb05911c661c684550e321c7c7b58fd70dde124c1f5818308e53de612b825904160742748c46d1fb21be264ec20d05b91d06844848e8c531acc69e454f810e02ca298ce911c3d075655c81d51ef21d0454d862900d612142ff8eb7157e14dc2a785a70c56421c3b08abd1fa214c42358d3902463274283842915163d4c25f8aa29f7b16147de4f8f89563f8c3904f558eba3dac39047419ef218a454d84d11546115455c8abf0c56075403584850e8217fc2a79087157a3d4c7c78a8b08523d54091830b211734642358e72a1133d0430c50878b4e3d9c78c50758b161862835c4c90a1918a655c8f7903aa12142ff8abf0b4e14dc54d8511152a18a47dd4f7983aa2aac54d8f7908ee3adc09888e69ef32a6c555906b157e135c1ce8f79157a131482d861f15161654559833f09620cbc7464f79957218ac3b186410eba18ec3af86e308ee114477884b30bda10347bc846720c215e41948a8b09860f5a3a7cf6b0c761d3a835ca9b1556075455c8a9506ae0d240c984771b4204c474d4ec1865e11dc22885f11d81411e081866d0c713f3e259900483ab2ae441e883903aa3f3c8358abf15363e8431585b720ea2a8c1ce84510e820d042009047086601c283ac62b0eba3dac22a874106821c8483a5063894612ec83186109f1f16dc3ae8ee51ea62a2c1c985970aee08347c78d3d14fd41ae7e78ab920d6134454d8abf152a18ac1a484510e8141ae7e781d515722a8c55f906b15353c662ca8f190c3d41ae315875d1ed641ac842cabd20ff41fc09e8a7f21070bfc840c4cb0c4541fe22a84930e7a0e2c2518a8b20fb166430f506b8eba18ec7b5906aa0f7021c41d5079810e02b283bc4990ada187a83aca8b08520e4c200506b895a17b4766873d0aae04dc09e861914fe0b9c7c782e28e831d843af8fd11fb21d04236853708ea17fa7e7d06b1f9d41ce253838b0e693f3e54d8aab090e3f3a838c75d0c763dac254874e9f432a5455c8a9b06ae3e82836c4a7206941ae8368abd09ae416c54584c50c3e15e42ca906b156541b65558ab9157e135c315875d0c7641b4837ca8b096a1ccc4bc4f8f841a3e3c4bc506d95362aac24384770966130c75a506b95362aac243847708a212c42ff8537065e17c4834c51720cf119c3738714a0cb131430f5061896a417e2c48610a0b71664260861ea04b3d043084f2d81a202c2784c4cd14dd07560ea840d13d22ae47968abf0c62409454a8f091e49411e2148a8b073a411c19f8ab31e970cbc7474f0988522a2c3ae8f6b09a23c22796c1d5155627a455c905b157a2afc318875d1ed63cb42cc844f01b63d2a82dc1d5155610344f48ab915362afc31887630c823bc62598ef0a0a31664826c4cd0c3d411e2a485ff09fa126281bc455095e40d61c5848aa04b18c43b086d30b56028c1f483491535408e25d8498a03f12fc24c500b9ad205f469c5005832613aa7fdc1f503853fa62298fe5871a122a7f1c4670dc61be27e1c0eb02093ef619785169f4f160c30c4f8f85e229fa7c4c1f50375075613d81d49eef033c0584f558eba18ec7b584d10a1a2a8c251874e9e970c2c8374f458c763dac79dc4d115463ce6256874e9e63080c391409f813e3cc2201c57108053bee190835483ab27a455f8ab90c621d747b5883d03aa1444796856d0af2166454589791da20e2c55184c50c46127c17381371df60bfc53f4f318c6618e2796c61f1e32131426b8f25861639e278cc4c7097a2a2c784caa30e430e2c3904ef58082416a776c02920453b6e3038fe29daf180c79d4ec989923c62761c6011dd9277602189dc8ddb1444376475b8882402a3a7c6011fc915562aa8f088e93180476b47478c063b221acc04906b11d163038ef48c63180c31847438c0e3b6a3a0c511203d1cfe0fd8ffa8e7b180c81b47378c0e3fa239ac6051f851cce3008ec28e5b16947a54107808a041a390c6051ea91c3e06a828285a3181c16845178a1e145a078c02b01e114c62888530836300b40d841af805a06ba0d6c02d0359024e0148092811f00a404740918052024204ac0290129040e01e8102814b00ec05241cd807e07320d9c02d03650d36020834c869701041a5470b8e9e1c3a327c75b0c9d1a7e3ad869e8ce31d6c338467d8e5a19f232cc72d0cb11b7639687208d8b1cb436e46378e8618da334c7430cd11b0e3a186c48d3b1b0c34e468b8d861a2a33ac6c30ce91bbe38586ee8dcf1c2c37346cf8e161b3a339c70b0ce51c8e39a8fa68e231cd439946978e8a1a5a371c7450dc51b7e3a287108d6b1ad436f46c78d6a1b1a381c7030e451a4638186908cff1c0c33f46358e9218d2319c7470c651a063a386808bd31d042f447298e7e17a2328c73d0bd1193e39b85e88ad31ca42b440518ca20142324c64f00a1191e32480508c73191c02840078c72001a31bc637000d18d631a80068d671acc3618ed38eca3c3a69ec13d059e179c30182d10ace158437bcf0f0eba1d3c37b8492859b181c16642d58c0e0b52167c607059d0b4e30382d28c23180430846198c021862247c605091d124e302849289171814245448d8c0a1232248c6050921146628785188a37143c28d451d8a1e147264dc043208d) (ReplayFast.packedGroup 6 0xbd43095155863a170c38886bca2a70efc1e78576a2a3078c016803d0222193289bc01700e119467e886508cff032c89b400181e20004047465b8cfe196a8a7c521067545361f88350a2970004048514980ea02928a3c07f019602b28a2cfc90d6d3b3e3038ecf0bcb17948a1cf0f1dcf3b9c1665141850a0af414f513f89523cc289ec5ed096618527d9c0371f6544ee290833e946728cc1758964a2730bcc174898ea26f01fc04d5135814e0c225bec4b3095a2df2899c98705ee2bda88ac2ed222944c617b8982a25f0934185512d8c921c0c2a1512b8b1644a62f68612a24f01fc0554efb86e23bea892c19b0359448e19d83d6a24309140678278a23f2b8488ac2eb136d444e17b82ed05ea2552871c03700620f6a7ebc4a3222a131426184bf1fae2e9c5d4911316613f5e88a84c3098a125c2518fd7213e438c86a8b74a1c7128c2f690e3223b1d2c7628f9ea1ab064c854509d9de613b27ebd115098a43542518bbb03263f5c32084eb08ee2dda16fc2e3213a0b7a88dc10103120a261f28472834f0a240d382a2a233048c0845117819a02c288ad0d5222a2e4c26584d6a22b43545ca84a309ae132459391138bda44462c490dc8cdf03c4333866e9877060c61d510f85fa18842b782e2a21b0a14863510b841a43a27ebc75520fe2e5425f84c317523f5c5a250758bda41d2884c47709d543b62c290eca20f19643355101850e0ba416750d5a1aa132c880510587160eda877c101056943568778bbb21de440484290d4a1df122476a90ee856b0af414282b4a183080c86050e1841a438464e4f15827a3c52881cad5081e2b2a880c48909ad43fe84a898c9e2b0bb478a4ed78b5e3b5a87ec1ab0be6146287dc56705a943e609e90dea1ab43545ba50f78bda185287ac0bf012943ce09e82d2a1e306ac14f50ef8946135c2648b450bda4092876c32f0a39427e17d909f21c943ae2f68610a1d30bec16e50e79482103c52450e585f60b7a871d0610c2a0bd452050e182ba0b9286fc4530919437630890db8d1e3b7278ac28b1e2943662cb8524a1af158c24550c98bde162c86450d588aa128c245838b09922d0a869c5a7218e1d7c78750d18b124222867c101069211ca866c12102093f8609e8fe1091a15847b350cb839608d2864c2f90c31431e288873a9e631c2476e45b18b623cc2862c5ef0c29430e10382f11e8d430605185b1046d1bbe377846e9f0f04042288f869f5b04047d650bf85160b3a78acf15059d42f60938108a1771a742f450b983e2074a85bc147060d42d6032844e9a5f34bc0c08c7ea167048c08250258b12409439050b18aae1842857c1471f6142b60a390a285a30bac10382d0a15716dc2bb50a988ee429e76e8ef309d5429616c8306a1470e5c261849ea14317b423b86150e9a13aa84fc2e3213b08341854ff19fe2108a84dc5830bd6184284cc08901653b562298ed4a0470e5c8115097885212ec28450718bda11dc83884eaa12b162c17b8612a1273f2c30850858dfa41fe3b18edc9f2717d439d4ed58bda12b43a7c74f1daa122c3ae8f929efb3df423746c38d861b6a838c7070e0a18ec76290638c2215447874fe39d8a3e4c2454da18dce1d5255cc17d08dd2a8e20783890e53161423b85f108a212c4197846707661b3437246ef8dde1ca2263c4c720f92a6e0cb850c952b05f468c49e98996187a21bcda71b420f9462241d593d22a8c54a81d5085a10dc2418fe2952b2a5455189e9086e075455c8a9b06923a841ba9062a0df118c667506386e63f8e25f8504954727a45518ab915362afc315875d1e723dac8424f3b9ed6122a4f4c9e9155610dc55c8abf0c561d7431d90711e76130c8374fd78bda418279dc4b31d7127a65518aab15722afc54d8fd70c5510de55c8437157a2a6c79d89e909a22afc551862b0eba3dac83f49e995722a542d48f3b153610dc55e81d50a22120c55f84dd20b618ac25e8a8b0ec2187c7e8856b0ade15e47dd853713d217fa7e7c5950c3d3cee5558437157a0754036806909ae131431181990326364417f8306886f3f3c55c8abf0c561d747b5863b1e762ae454d8fcf157e18ac3b08fd10b4e07542418511152a13741a48fbb0a6e17fc15d8ab9157e18ac3b286c10eba18ec24185ed20c6424c25b8a8b086e14340c68fe2a127184474f85790b120d64545509193ba1012847cdad1b4211ac6764fcf95722aac54d8477157e18ac3b186411f9d0cd62cb83350a493e8630182871e1e1ce43ae4f8f8dfa1ca27a5c5950a493d161978f8e9e33021c05541d583aa3d1455c8a9b157e18ac3ae8f6b1f422af478c8ab320fe2a8c82d833f1e962a2a7d0cab90c561d7431d8fa11e722a8c1ce85ed20c6126279cc75d0c763dac79c508d81d6421e092810483ab2aac7a281d515722a6c55f862b0eca1b047eb8aa3210e41c655e84c520b63ae42588a8a9faf1d747b5907120e62af48288a8a9e8b42340ea8ab915362afc315875d0c763d1455184d1152a0d5c1a48fd7157a12f482d861f151615ac2b7857913d13f5e7eb8e6b1c960c1c17d89790a6a28827a2c75d1ed62afc54d848909ba42147a2875ca11b075415d8ab915562afc31587650d82135c8438abd098a188c1738f9aa10f0aec0c98fe3862e3f5e17b89789f8f12a423b8f758e9e3f1a53fc2fb05c527a64bc8abf1536))) (q (q (ReplayFast.packedGroup 6 0x12fc95642598b4a0962956d2ab238e126a955c3a109313c5e21e8f16a55303cc0ba52a185d215ec95092a78d524632902c5a105e609b490252a585e6097c101903ea5470bb4104885d1f8a3d1a950c1ab040e467294fc2ed0c261d2c7808f470ac233ba940c74b0ac24a0294ed0db0c254a6e25f90aea53314d43478f80a52f1a2c3ab52958bfe140c2ee5009888240228c6c28705de4632949c57d21254a462be8ceea26f00dc89b409383b2024a7bac4a51ee94a3e1b98356a14312cc85050d38c06434a12cc57d04b1464e2d691928bcb156c2f24f458be23d12946c28b231949d60899274a4cb00d4932525f86f2497a116c117045947860ec91e0a12f134484b527781aa49da945c3f51e594956180925482430484907528989ee4822892c1d92249102609584089f7716a47dd514d86e645328a4c0b72291462e0fa81bc80ff032c03f41ed83da462a0e8c03b03a147061b891c0a3b7032c8ed435386e20d4a346c0350d194a1e3598f46a50b3da409f82e2a5071ac437e8490a5033c04166527f872e130c24e527d899a3f3a93dc5510ab2450a7f5c1fb1fd549e619c801d013549de0fa828285671ce435082b2a4eb11ac072810280ff01fc8a385b7015549ce01e81130c9549c6037806904f216d4141526f8b660a02002c005014949b606883f520f149ae2d985d90ada101a934c5b7080944ee1be913aa26f10ec2219137066d499e08f864aa4cb0cd43465263819e3c62930c655246d497e01b80d7079201c400b8338a47b035c91e4f0d83fa3c3292ec0230379496e1fa80d1088d49662d9839324af164c2bb4ff38b120e2c25783b285730a2c15c8ff3059949562668626a4a7164c1c9883724a347fc927c0cf13b9096613385c284a309642b98250846f169411b524d8b2a189a925c56f0c4d3b4e77786751da54926810851ca2ff15ec8bf4ef39ea23bcc2775247819a41e2922c12324873f0c24f4ea59dba3bbc33987629d3331fc75283e51d31490619b92210646100291fc655243548f61e4809aa4770ebc91bc075246d48e60358067033148de05b8090a46b0dd4038523389f606621f9c37307e60d42918c3fd228d1bce32686f3090148be3638050a44f0344913522d86ea4176098905ca457195c048922987460cda808c0770186404490e522787e602b20e7c01f039d48961be833aa4470ddc1aa522186420dc419b521f86f6121a90ec0c3075a024290dc07701210d2e1af834aa43307fc0385217826203340cc52158ada102a909c5450b1e175a908c3e30841483e0738104a41b002c0098070a41700240088070a2970c8c19c40858db61b643348655229603c2041c083010a15da904c37f024e121a8a7c37d229d46f60f691bca40f019c037809b003a0cda1fbc3ef07ee15da902c2bd24073fb4787500da4064032800d001172d403e2c78dd4a01b4034259900ea40712b48065201899e057478851ff847e09242bb465b81ae0efc042809a8127024c32d9124845b038c14c80f08447088c2ac822ca3fb01a4033833b037f008c0df51fb87f6326a8fcc0eb17d947de1fe83509e0b01a478251f583b2066c0d751f383fe07dc29351f187fa41e28f7c44d088e47b62c983dea3d70dc41fe83529e1b037478651e98d6e479e7628edca3cb0eb40618094a3c70a5c08b80f0a3c30a7489251278196449a8efc0bf23bb01dc0474ff583363fd2000c64b0c8e195c3338000a3b701fc05751d99e021a4a834c585065e41a28ebc3f5228d475622a848ca3a71c0c32451d186f2035c1e4844ea39f1d7477282cea39b035c22351cb8dfe3f4c16751c98702174c06e844ca38f05140a08024a38b400c8e1c6d50631074601e81d1185d095e2b5856f04ad4706190833a83a3010463b81d1024e0dd4082802106a946fe1ce840683a300fc625804118ee185c0e881f1824a17fa0e8c1050c2e007c2ff81f103a11c76090871ca37b067c0dd51bb84220b726e7c52d03f21492600cc011b9e086c70351b9828e130c7d851b78ba2172c2bb51b5872e12ec24e51b388aa124a8d8c59105fa18828d7c49321a31bf43b18b3ca06f40dc25790d08bbf06ac8cd45dd8bbe15ac2ee51ad8b2610ec2ea4fbb8a223eea8d5c4a9235318447a08fe49eb742547ad8f62a0df04940844e8f9d1e41bc75b51a7873a10028d2c5390b3e3d8a8d1c1f504f146860808d06a33f3c3c2b082cca33b09b41124f638b023d8a8cdd141050a42ea38ad0210df51b3e3678714a33307e40e1519786fa0cfa8cac5a11d9d464e1a48b3d0ec21b4c1f351918b1e151429382a50bfd463e1368314a31b081c166518b833e073a8c4c4291f691c2e3858730a30f0e0422651858262460e06d8198a30303cc155517f8a72145a8becf591e1d43ae25990ea97431aac5d0517ba2f6129425989c2a2f726ec25689caa2eb45d431c43e18ad615c41ed43d987c215b41ec517984220b8a8bbc0c70db610841f191469e570cec19b85971e5545d634081cd045e02aa8b9c029018618e28b8c381089e1a462e685c70aed102615280f68807100c20442738c921a44139516f89ce3ada8b6c1931b4d45ae06e844ea2d301bc0358486a2cf04c40cc515f89be457a8b2c6570121458e1bb8356a2c315ac2b883dca2bf01b40cc515d9e021adc18b515b8b7e3af28acc06f00ce11328abc57d0bde) (ReplayFast.packedGroup 6 0x1aa416653d180ca111a9e7c4b1168d4f3603284489b17167c2e04c679b16060463353cb865214dc7a553c99dca40c2626c57f18994f1e0c984eea78b406c308429f85d20a7a87dcee51ed643ea9e1c5b308094f0620d857f0b894efe2d085c0a77b15fc4d050fba1f6124a316c28b0c0e1294229862c946f106c51b45e58bca2cf29ddc101136d4ee60808b64873f19fc972839f080d4ede76f8d3ca76b3f4c3b286b10dfa1154787855f09254ece2ba8254a7631adc7cd4a078b5e281a948c28b25214ebe2b685710bad281e2d68a06a75b02640bd52cf81d24b3a6e5c43b0bb9194628886511b953da62cb8f69004a0ccc1eb52d58b1e4b529d5d27b19dd418e2299062a743080c1308226a6cf16cc9b350c380264e82849c2f121863f1430c5063895a418c2a9855b21254ea62b6849ea74f12dc9b753a58dd6428a871c593006e00c49a990e2a74715f430853a180ae03da917c1fb1e650d2e917834aa50f081c94350d78ea21d2c39d8f9521ad3dbe7b7905e9ef309440f98f78a6df1684949462d8c5a4dbc3af855b0e754e7e10382f127263f141664ef785fe3bda831c6010e721cec3ae8f678ea2418a39ecf670e794dbe3028f0f0ebe4dbc3ae51d9850e081c0d582d323b20a8a8a1c5af0412450a9cec5af26f94e6e1808626a73316042bf8998a72f1cec37c848aa72b3c04386533786021882858cf6b0c7642c499b539385e244aa9c8c17502f602040a4538f819a02b29c4d38914794e3625b905ea717034478c538994c6104452353879f921a0a9c2c5910c3d4e0e7e28736a6ff16349bf52d5a68a4b529c0c49902ba1282865c20304be432a9bfc5ad07123b3a7aacf551db90f561ea8d6ca183097c860537d9ece1c829bdc45326f304f49bbd08509194dd68cb833f06f217529b9cccd1d6a118c7465133a6ca44ca9b8c14705bd4dbe39d929f9ed6435a2b2c6030ac94a4693d929e9e9f16047a7519f828e49fa2f4c5a1252117962258fe48acb15942f4873b1fa61d7c8cf45658aca17929b6d36d14ca0bcc4e5536d85ea0bdc4ae4f998b6a3e629b5ce571c92118c65b53698b160bdc67741ef83de09e29b3d2530eb14d96176936385d6272a9b0c2ff0b714d7e0a390e4a6b716649ad535d85f646e29adc4cd26b30bfc31253579f9e0cea8f7c4510aa9438e0318037006201748f790e2a5db164c21592ec9dfb3bf486f535598d234540c08d8ca6a710ac1c983daa6a30de419f52f184ba4bc287cc4a51fd1401625290f920094d3e3838f6b21bd43e63838f6b21f14b5e13392d6a69b0dec19f534b8b2a14b2941c20705d64a0a9a3c267268d4d2609e92e0a68f16942e25345806e00d429652f183260c6a96ad2d525e13d162298f44a68710ec2c984bb26830e5c1ee533f828e083453f52ff8b16425412f820325fe1d4a99ecf0123194cee2da830a9e1712dc2568b2a8aab0bb4300828b0aaa3c2c30950258bda12b481250c788a2431a24ec39d09394cce1b69332a67312140825337895a123a99ac4ad21bd4cce0618fff01210a26080828903154cc61b6864aa65f16dc203532d84064672995c30b21d14ca61b684209f170af47c5532785ee264211cc03f007608e2992c2f713454c8e7ca8720a6430bdc4e2531f9f8a425298ec18319054c6e17685ed095a3c4e78986149e6f3cdc1614f138e963c047ca82ed1e254c6630993050e953c4e2568f12a62f1d4430a5315826e1232989c1cb0e593ffe7ff8420a31f0bec94d4f8ba12a3e2c8c7531181c603c2987c02b005e11a28c7c2f7231d4c3609e8cf69d97081c765530b873a134424e46e7827a4b8477e91008d371b9c34d53098c0e0a2c78390028b7b0cbc2f8850f071612ac2bf90210d9a1c8c7de85bd07654c1e2318da88d9f1b3c88253059f2a3c0478951058956441297ec5a325f94c0e2db839d0aed4c0619d83d8a4ab166492a52ff8d0e08a297ec4110b814bee33f8172a5f303a407b52f786f60cda970c4ab25c11c661a487191f75471613691c4a5eb451c0bb515d84da0c6285fd15d217d4bce04c809701554a0e229813d09560e2c9418eca874b0e942e252f18a5a149c1be8336a5df10a4976c39307b94bae01081489e4f164c79352df89564b7a974cc4f030233e2973c06b00ca09e2972c0d501354b8e0fd827898bf0c44685818118bd3e760be8cfe99ef114c1c68492989b168c7ce43d5989a060467b43c387860f542bb42b38a22072c15952df8be20cbc96f92e188a60e2c2484e239c4637ec1888d768c9f193c38652df8e2a147296ec0f505554b6e2b5857107ad0c8e191833ca5b30dec19d524ba4960b8a96bc5a50b8536060bd80d520a9317662e8d8103023422775c5970a4a3bac29352d5836e0092960cdcf25820cda969c323066d4b4602886b508414b260be8d7092a34b244a889dea59f04b407b52cd83ea4ae2385c57b0a72469438590fca59710341ec50918ae615d484852c984da097c50c52c781ba0a0a4a8c26712a14b16129883b04b54b0e00e80aca583373c037837d0376149a95fc58104514af61ec83dd006e3da295dc60508a61ce295cc0cf05053bae0db8eea9b9f14b46e781ba9e773c3c22a8f3b0eb91c967b187250e5d4ade6e9821f180d4ad629b85c2a5673b147808f0f0ac23d1a1fcc3f9093d4ac62b08f0e8a33160c2f58518a55f)) (q (ReplayFast.packedGroup 6 0x3a9a90ac25f04da1f6a821c54b0a9a01c2236d04328d2215423680550092010c02d84c7242a212ca36844909fa4e1290ac40309fa187c2b59214a8d73aa464183e51d39410e821846d28d22154a358043009251bc2148402a08721aca34885508da012402188492086212c20184fd096e3ae2a38cc851a6e06046d95043a086218c424805500b60f8c224841128d221542368043008a31ec6958181283d410ea35846d28d221540218049208651be425946d9d5e3a841f28c86a8d7010c236946910aa011420693fb283d51a626f885aa80f06640c98d409f7316cc024804307263ee255cc4b310a911b6236885b80ae016c24348518b264132236c4f709e251a44258ab910a221cc427847508a2216c435898b069211b47ec9406a8c714e44c5485b8092005c02d905b1f9e187c424833710b616441978863082239f41a4898a95732ae42789462a8d32ae427884d110a2518e25684ab10d641f44244ab989f213c423a946310961344427885108aa2ae44c5546389ee13c4a31884f02022082a33c1811b3a51961f28da2a8c7012402180451a4634a4a30c3e518552ae6009801100860114268814910a221cc6a085a71e1e1cf43af8fd91571517e2d9856d07da17527e6c37506fe10021a8c02106a13e0e1018fcc923f17b448f48af916222bc012491f911a3e0c48f545d828e12fc985545b871e124aa2cc46b1a71515e1888e42a46b012491a544187260f24723c321080932d60c98daa80a3391c65a84631ca50016028864b0d8e198c002834ca0bf12bc82f53b5a8821d82958c17f18d50b5622a93b521f60b543ae92b0a65f0e4c997541da83a1d82a2ac5e30c250ae608082b8a8a711442b25451898a513e18086229f27114c7c94f718b021c921dcc50f0b063dc442e43b58772155c1da544da71a406c8764ee7840e0bc46778f0f0bc63b9aa25c57d0c2551262c89336a88f07e40de4fb78b5e45147db4d07872a2c1a62dcc5b1afe060468354459a1a06046304f498b523d223a7c4550e9d510e34b9140a8834084876448fa10a123a9d5c20705d60b32940c5e70bc20bb493d93ab2502184aa1ec03500660ab2722c41b0afe4d1a659ccb308ca39129f0c39327c1341662c8d05030235f27fac03f1fe93f16a1e84928e6f0bc439b8fc510b950fe0648272a87b1bfc33a818a8b63143c2d85439a8720f5aa1dc583235150e60b783daa84f509c7de54378baa175c06e8446a86b15d41eb542fa85e13b2a19ce130a2a3712a18c0cf048607baa17c74d213550b61788ceea85712b484d542985da33baa13d01b271950961a094238b661002a10c22b01820892a0fceaf0a0636d27f1cf951fc5434686890f8a83b40847de45b18b0e16c2a0dc137213d50662d685af13d909fe7d492ed0eb2035413f54178b0643aaa0ac4a109ea127a10ac5670429504e080832f1a39413e82784ad211141ae21d906aa5e710ac1c985b3106e100497991c126a51c8e22887229e8f114c19784ab08d119be070810d0cdd1c8e23b84668a830e2c25584530b0a0cbc301850f15d21c847a286fb0df2408436687230dc63ef41db83b30b4e11a40f2836d018604642a046cf865e1b3c8764f078c060a2c7838f469e73168479c463d8af61294197838b0e42106c31e51a988a612b48d44ef18e9a3bc2377c60705160404377541181ba1122a07c5391b1546ae22991aaa81b0e7425054078ebe3e7a9c1c13723a54b9e2be90eaa3a74b847a0938ca36b4e0c9c950b18ae643a284bc5cf0aed3b8625690b0960f164c7cc4b0589763b82581c2ed1e1e1a3c89e4afba5ce3f72579c2eb276d2b7e145873895a7115409e8492959315142ee4a2f83562ba210ac215076d15068e9854093172b4c582898b0b222b7c4f48af293172b7c5798ad3160a2c1c58185a11e1e1d84810909715f6131c56493db21da262c0d58a2ea12f2b7c5798ad327b22c1256fcad3160a414456f4b8d8326429a56fc19315922e3423b8ade971b12c427587051d8a3b745834ae98e421c548764ad3960e2ba45698af3096641c456f4ae995a6064c5794ad38bda2c1c76a8ae9171a134456985ad212d2e365838b8d15a616b42f69097a6d2262a5c6d40715922c1c76a8ae9236a425c0a78b8d1315502e2a285d4a80f4e343a58f95280e1c84574540986ea0d52a03d38d0eaa19043a58ec5096e501c569901f15e6064c8848adea03f0e74268901ea80f2cf45835405a3ce1c12a01c0d90505500600c8104a7ff021c0a453fd87ca34b290cc38124314fee64381811a7141962c89064a7f309b462653f784164c0a79ccf391e1d49be26b84009feb07647fa524f819e493c93780b0a7eb386465684631c254fce1c9842b07ad3e3e302907308aa3e3a9f8c50b02c614127d4c42b0b663ea29f7c20d21553f9622a8fe4a7db146480d909aa7d71c4435753e785da4f9a98fd31f20054fa61c58722a7cf3b9431d8f470ab2184a871c72b21c543b62f890eca71b17b49c653538b264d4a7dec5f11f7943f62c390fca7cb0bfc0a382e2a2eb00fc8ba50d788a612b486b86190aa6155c39d86f91d994f8e21d83dd07b245841ca922523594f862158400a7bf10341ee50938b16424a9e6c06d27994f7612081eea7b70c0484053d989963f3a238c041007a11c29ebc45308a22d9a9eac595268932fe22e8cbea7a7) (ReplayFast.packedGroup 6 0x52f43084793806600d4441885d05ce0aba3c6cf810ebe1a8c2d787930b061e340e5902c8f2717b4983478d806e08c448447878bda003476a87cd0b5e4da43c94779850a370a2cdc4ad0bda1624844872088b70cbc25b901a87bf1ebc9ea87a0801b0f7c00688d108b617c42f6872b0ef25304a6194c9287a0aec2cd4779801a1cac46894bf250e4acc2d3872f111a2422395c2e7209118b676f90028a5b1d9476e445b87be14b400688d120920b9c22d90330602219c94385a71249166e1368fed1ea1116e006830110810f7e00688d107be1ebc2f6904905ce17a42cd8dce87db0bb494843df91a200343bc86030c124f54a6187a10efe143c2f8828b07be0fb43d48f510ebe1cec228878c87bf0034a61877f0ef21e1c9ea87a10be2234431684cb0f350036468800d0a1e17c41ef845b0e561dcc3d78779050a13143c992bb0eba18ac3d24787898a1e4a395c00d07be23443b982f50b3752943d2445b87be00342f8805f006600dc030845b0b061cac2cd8773065e513425b8cbd05320b24719472b801a0f7c22d872b0f5214e43d2472b8b0617c446894270ee60bd430987530e22166c01880370f0a1ea41ec840d277d166e01880370f0a4d4c39590e30f0e1e6c1cb91ab0f2515962d085c288b70f7c3d283df07da23442d383df001a00c401b862b0ec2408438887a90af614e47de85c1081a0f643c243eda70a1eba1efc00d07be0bcc1f681ab0be2143c02f8031006e0184164845b0aca208c2c99353104e47b4415943b209a21022b2c035006e232a22dc8d10c0600cc01a803708b50fb61ef800d03560fb42b2445b857a466c653845b1b9115960d582f30be2234441c91411dba3b1434943ed80ba00d403085bb29890f7e006805d00c21594408859b0506202c13688590fde4fb426385990fee1ff425284cd00ba00c401b806307b20f7c1f68e1a90b300dc3f4c32f1c25166e2b288110b22188417388d10fd2201c2d392870fd5159600685f10a5b234486d9094801b234401a8037001a200c9ea82310a56204440585370ee617b42d08f5a801b00343d085f511a200d401b93d5046214b42bc87af13ae4c1a006c8d10b3600349ea94c9240a2102006c91f0e623b948c6859b12262164006908311e100362cd8913123e1cc4772918d10b2003449688d8801b166c489891f0e623dac17984530aca41b400688830b32229a48fc59b05e6234402f805d00c2018c4468913123e40e444193ed1fee159400688a70dfa1d8c81d48a780be018c030805d27da3fdc26388f1094a114c87c848b114e0e1c855456591a2114c2fa82870ac940e62cd888d1226247c468805f00ba0184031861f098a3fdc2299039099623c281cd08520d9247e2bc85910b32220c468805d006200dc0308283121a168413685c51c260eb45fc488d91a200d401b93d50a56532429b94ca8b3700d401b85350ea61c44a6690390a5a165c30488d1006a00dc2cd891f0a5612dc29b94cb1119533601b82312071247e30488d1006a00dc2cd852b0a6e247ca65c5a11ec50fb61f6844ca037432480d8ed88a8317c42a0503985ee23442c585ef2071532601b8913046224ca6e7c0370f4208c43d4400d801a00dc2b7820d1b9e2162a63c5a128fb3d8c7ac8f50a3db00c401b8397098647b2294c58f0a514fb62cc8031006e4fb23f5c2ff0fd54fb61cb84c107bd4c1e17a8ceea3df0e2c2578f3aa08f00f4823500783564fb26e1c50f200d351610e8dc299db1bd48394ceb830633aa66fcc4519da060c6a24c3b9a7630ec66f51cb8bda47ba246d1cb091946a62f6857d235132866cb930719412346468890192021edc9ea89191032017401a8061035651f449c94c5850609b46e2547da7aa246401a80370b22187c26688cb113524b610693e491a3240440c85f5128218043db82f9125a246428781ab11a211448cd8846925b20643db85f5006a00dc118852b127214dca3e892ca38b0bac8e2490180ba018403194c51282513c3db93db266e13344808591113624e4141844f04da106c70b54c5908e17b43db931f206621baa61c2fd20913d0e1a48f42a98321649ea8866a97f20c49ea8840a97b160c2c587a0a0d317c483454bb8b2e4d12a5cc32f1db13ffe91b83e51ffd50b62c5942ca96f064c85054b59d0a0f9473f42d585160b52a59c245015552c61af864ca95f0d8c326549d819e527291fd23f0c8d3ece2dd828283ff07fc7d954ada13e0c1aa55d3b717013cce0ff8f32a95313e48b354a782460662933c36124cd11a62288468a94b160c2f58e82a78b17ac2c193c496fb2df45d184a5171d528e0738beca94301dc060808ea93f01d4047549d848a3c62a4dc3af0129526627b8486a92f030c3235495807e077c32340038006023a892c21f224907360ee82b10399524e2f985ef13a5275e2d085a713ad5246036806f0591523e23586f2a8f32ec4a3c8a72a72b4e548c6548d899a0f7aa45c2f505da28d2993c2ed264d52262fe850ca90f444ca42c9e105d62c328c2c50323090c760c9831ca907425494b92a4a90306ac4f053c5a78a145aa3fc41b139951f62cf8f5aa8f7054417154798356277a9e9c207050e0c4c9e9903ea67b4cf434954778ade15cc2eb547581b24b8a6f0cde11c3e086c60c54739e8244f2a37c2671c21139e6d98eb509ce3ab2a34c4e509c6)))) (q (q (q (ReplayFast.packedGroup 6 0x136c02b80550f091f1e3cd877f0092011425a87c709b6228474e8d3308d62e323e3c77f0f3612d43a1c4db0e851f0e3b983970f7b051c24f477f8f361ef43db88b700ae01540cc819309b61dfa3dec79b0f7a015c02a8043008a3f3c3e18935082a34b463e81990302369a3e1c01500b206ec01b47c1850641123decfcf116d1e163a1878503321dfa3cdc8a509b61e6a3dbc59527351ebe5e883af1a351ea62dc815926811e6e3cd87a10efd1e6e3d48043008a30b40248c7500ae016c461848708d63a623b9c043008a13643b9879b11aa22943d0877f167a1d747b587a9185a05f467b47a9809201140c08d2507ca34aa3d0c05700aa06623c2c043008a1e123cdc05700aa06643cd88a303261dfa3cdc193094a36ba3c2c4e518f60604695477f8092010c6d28c4307ca367a3b9c4d9120a23bc45e84a50e870124021946a8e2b1c8438a8fbc8e831f5c9734731a3fe493a395c0cd1e39169610e94a08a5714cc05880ad089a111c04485b524ad14a600492188a2b00a491f43e7805202dc31c434b808211fc23b834a8773002478685d31d7d0ea60c9909d1ea1096610f8092846b0d941b68e8080c70e242d183e680c31604996405f9b220c4c718405d8836104456840378b1e151429340358012011480c400d9cda30141d68e62801717b4256874080130ee41d482590016003401a80370fca21bc176805d07461edc12f85151232002429589390a6e169411a8f5b0e62178c9e4405d8016017c02e806100c6226ca5d8fef0a2b0ea41dc800b10de00343f292a3108d0ee6819825887531454005894084b3002c1d489390a2a250400687e50772455c3a9871104b214dc01a80370a5214ac48c462f82ba3872294c00b001a1f9428a894122ae1d4c34392a50f6d0ee60058818875314a428a872b1022180400687bd006e08c4401862f100e17ac2c985cf0b561fbc3b9820304be0bdc97f83b90752384a294c72b0a5200343de88fb0ee6097c71045298e5600343de8035006e14dc294880311f61dcc12f94328a5300d401b85288e5714540058941006e08c4005800d00be017403080630fca3fbc3db85ef29051c9e7048bf9043e3712392c5f321e11456005890087bf16444f4423983963d22019d4b518e100c62d9843109a2469a013cfd30eca3d42005c03105961cac3a18267001a01740308027050208e49ea85af001600d401b83051b76382c019872f07be1e8439394be87bf15ec28a92d680671cac2d78fc880631cac3a18267001a01740308027050208e42d7800b006a00dc01894c329821dfc1828dbb1c163e0428a8f64806300c4395874304ce003402e8061004e0a0411c85af001600dc1ef87730efe1c9401984c70fd21e12019c79b05fe15ec0198035006e36e46548e05053214540c991548e4b0174019803500c60b9c784878521021e6c227841b19560a746df40318e561d0c1338239001a0174030802705021c9417382f31e1242043f7805d006200d403187fd089e106c5f9821f1b7d1c963a185810e56080c133800d00ba01840138281047216bc3018031006a00dc3d48db917e238145e087af03561454392838707521fbc2cc948c8f5f08e4006805d00c2009c140872b0e86099c3d48033195200d46dc93d50b5e200c14c92028f5308e400587af0f520bfca6047af8fd608e23d4c7430e564a943b6c7cd0d051d0e006805d00c2009c140823927aa1cac01a8037121a1d0c43094c310161ea4817921528651d0e013872b0b5e1ea441c872785d64a1a11cc239004e003402e803500c21c9c1408dc48e4f002c013893304ce1caa11cc00b004e24cc395826700161c9c40882390f5d1c9e006805d00c2009c140872b001624cca379033060908e6005802712661cac2d78603001a0174018803700c2080c2c081ab04fa244c7098bf9178608d4a5d873111260ea43934235806a00dc9a2852b0af24ad2110c2872285009e005872b0e861db410185af04be3b743b08f3d046a1f0411c8f83001a23ec0198031004e00d401b878d05ce37146568e1317f22f0c3a381e3044202dc03a81171da20ea404886570cf6192c19691f48f8340a449247438e561db417985bb00163b743b0875d0d0e3b949528743298253243d2c2ff0f191db63b6800b0f1a1eba3b6c00b0f5e0c043b982e70e561e94315875d1dca1d0c17f877e8e57002c00687e10e561db43c6c5910c411db6005800d0fc20c043c6472b8f1a1cac006800b0fc21f6c2d0876d0f860bf43e047c3a0921e323e0c7c1250e1f0a3c6c00d0f7a1e34179876c8f1b003400587e127aa1f4c01b878d1c920cbc78487c68f1b003400587e105fe00343de800b0fc24f543e985f30f860a1ca2987c88e2711946e0400b8bda1c4c3c6826700161c4c2be85a1006200dc7c0876126de1c4425192cb0b89014e2f693688017014c38985a10bda17a494982e7094612b4824800b10f11f5e3a587cd9d8a3d423c9c5ed26dd014e389800f8bda4e9a005c2e7006600c40bc814722250026029800b0012003c96a47878bda413a389c7930f0e17b400687c10b5e00dc1188831106a160ca52942905ea1c4c40f479390721e1e00687870fb616bc2f693690f511e1e3c3878d8bda00343eb85a726d21db23c3c787006e3e043ae863b271a1e3411887cd0f261fba3e6c037046217b41cb90e30946) (ReplayFast.packedGroup 6 0x1fa45c58b2b16ce504c55347e98bda4cd437f86fd0cea1d540c286190fd21ea499247e996e6040455b47e5968e2e5c5748bb28fc747a418d47db80121f6c82182c705551f6e2a28015288e3c820f9c1cb03e51f66601821b1ba11f5e2f58fa683e73d247b08b3c83a7074c85c81f30bfd1f46004837f1fa91f2e1e492068f93180486b4061808201823e3c6051f251f1602092668f870bac9e94559805a3fd210ac5590429018e20880628e3317c47a345a98b521c62367c5850d9d1efe2f68ee08e5b0bbc39647a98b0a4b7a07fc10d01fd1e7607191e28f37033ca59445788ae516a3c2c03d1a711dfe095812d0bfd1dce2c993e28ed717b4831476985f64dc23a3c56f21211cde2d99252853f0a1c14f472d8be64762318c581233916f630285bc8c4f110489b429b896641c2110c009070607f47fe40ff81c203c204fc0e92199018606394b08073010c024873708061d0c04f84d7073a101493485730b6600e447c87dd118e2e84318875f0eba1b8c772863b00c224d49f2939b10c620348c687aa80c312cc2f69061111e0f5c194872280731cdc04f80490086100c26b839d080a16742b992690e8600e407f87d111ee018447e87bd10aa50b43ce40618c621d84810829b11e61edc926880105ce0884030429b8a7245fc19483d71f7a21fa07fc7370092010c20184d7073a189c04f9269080a167414d862b0ec21d7431d92e70ebe3f643888f3d0ed623343f187b31e06160413080ff0e59189e02180490e6e1d0c04f840309ae0e7420285730b3a00e414d862b0eba18ec97387630c821444313841b09621f6a313c877112e4f949cd845110923e843f9429b813e3d443ae863b05364b9c494429b813e1cdc02480430806135c1ce8f510ec21c4493487d91c8a1dac44440398e6e027c02480430806135c1ce84050ae649a43a185e3007223dc3ec8f510eba18ec97389290c4e0b9c8a193e5131500e639b809f0092010c20184d7073a10142b992690e8600e43e8829b0bda23f214dc5e30c4e0b9c8a18061a7ca215201cc737013e0124021840309ae0e74202859d24d23d443b0871100721f2c0308877083615fc2e282610f1d018604f8f510eba18ec3b592e7119900e602480430e6e100c04f84d7073a10142b992690e861dcc7a8875d0c764b9c7a8875d1dca00e43f193e527361f143df918d0edd00e67a887610d0e178c01c862727ca4e6c17391430f021fb43a3829b00c100e644b8769083600e23b9c04900861cdc201809f1ea21d84388868709ae0e74202859d24d21d0c1ee808d0ed61d043f187b30b02080c13082270b86069429b85390a4e245a3b5c7370092010c20184d7073a1d0c1ee92690b72010c022936102b20594184819318750d1e1d68bd8868734dc0c18c8484fb05fc61541c98b4e4df20e3c2ff249903fe29785c28143129425988ea813f2414050894309661cdc3b985b30092010c2b88743013e227c1ee85b7008a03fc69b8c851b66060c0a68d6681ff24f43f380550086011402c87bb04fa098497440a18092010c39b840309ae1dcc2b8809f113e1e6c24f409f8e6e1dcc49785b3127a16dc3f3876b120a106c4698039896201240238039008601146948df51d2631e407e80ff0392071c1a183470142027a3b9c9050086012439b8743080a0e4c1ce889f11de129c3b9902512851dce312890500ae015400980110086011417f8149280d1d0e2b5856d08091cde39b87430efe227a3a1c7370ee60e5c24f879b12861e143a1479b8b321ea23a1c7370e8622f23c2c4b312091dfe45e8905081e12c43e147378f361f1c3bf8773002e016c3f284150f0a0e5c3e4849f0e6e1f5c3f587e906760f5c259859312691fa602187e88fd71e6c3e387e50ee61dfc20a87850f920e5c00b805b09ca2cf43ae863b0fd6164c89147eb926a426c48747d78fde13943eb4737826e05340a393410b2624d448788630e6e1eaa3ebc0490086011461183e519c51e163cd87c70fca1f5c3c287eb0fdf0124021804528c2348a3f5c4150fd6223a3c2c7d70f361f1c3f28415111e1e143f5d3850966225a3c2c05700aa010c3c28199032631023f4c78518811f9602d877f002e1fac19c87c70fd21e6c3e18b3d0ec619043f2845d278d1f9602b8055008a346c0c087e48fd71fa43e387c30efe1dcc00b804500b60e5c24f87eb08ca0cec1ec8d1b029a06046c947eb8ee60e5c24f801700b64c040248043008a054c0a68c8f0302306a3f4c0430fd11f5e3cd87c70efe005c021805b0746103c19c87d70fd3136c63d47d7881e01143eb87a1032633923ebc40f0f860e8c02b805503021f843eb83b10fcb06646c947e180aa004404d47d780ae01540cc8be48f87010c02287c28f8f1dfc3cd801700b622a43e388b70f9221d419c84b100ae01543f081990fad1f8619788a88fb7010c0228d2918f2060427647d7808601146cb8c6f030234723e9cbe71b460eb46cb47c98ee6005c02d83970b32448a3e3c7c70eba18eca0b47c78c5622b23e1cd2918f21e1602b805500921f223bfc77f0f8616243cd84b50f0a015c02a8049008601143e3840f1a5231e43e4c19928cd1f1e425878905e2436c30d47c38f0a1dfc3b987c3109621d41cb849f026e46d43c447c38f361dfc259805700aa0664024804303263674a328c408f0b1e6c3e187c710ea)) (q (ReplayFast.packedGroup 6 0x41949c2878d137a1334180899b0dce257a42ad3db12bd1d36276874d0c35213692a899a909709eca37484982a235d2226d49122b21134423c06505912116142860508aa0ad608087390d420ad241fc53921f920ce4ef947f134520c6197906721d90e962d0820704da0bac7e487771d9e1cbc1d2482f8bea0a1ca29480980da42d2402cbe91b360eb46d34733886a09dc05387430bb51a3e34787328feb0a1c6e147df81c2478a3eac0b723b91f0e01480c10c991e8e089836108d612023cfc0c324351e2e8208edc8ab7157c2ad93968f0704b490f477d83ea0aa23bbc2070b4209b49c392be8107020c04d47718702113a14fc5f303561f0c99e829e8e933bec20247178c0a4fa228dc3c9012e20c2113c395064d088e11182271daa1ed417b851a8da32f5c609846b18191a0e0fb82c888d3110c54d426185da3c3c3ae8ee50c7618542f18ec2844f088c11382610d0617b4017802b0da243dc3a886e3261e11a44269281119d1b462f6802f00561c5c23486e30da11c5e45f918f0fe909862f682f50da200b401582608da31d4487b42278d06089c36885ed11da40f43c846d1844e1b4438b87490bda1dc4014802d0b16081c84a929704551dc625b87828e931dc4315875d1dca18ec3a4813721451dc62f68511119e1ed4228930910891c5e2f687171d0621b238bc58b0ef91b46113918f0bda12dc36887710b163a0c40b46d18bda1804288802d0da21e2c228919b0eed1b462f68029005a162c89587530d0e08ac2b09369215a2262341c2e705ee0bb43c8929b0ef9146e2f684ad0bce368483a4223844e146c11184c7005a27a42ca87830f3e43b43868ec50c561ed2111c3df098e1a0c445826d04461b2e17390808447131c014802d005e088c34286df100a4f644404683805200b4017858d0d0612ac88286cb0da21b8c34585e70bea42041738223045609b4103885f05fa2022341d081005200b417386830f4643b438b868b044609b44708ef710bd1e8e265861f0ade3f3c46b93e510ad1a0e173858d005200b4103822b0d0a1a0c36f8f0121da400c9ec882e8a37089c3d1802f0faa1d843ae90211e7a146c498880512223b943ef88e5107e1eb4801945d10c91f7e7b58721112220fc1c985971dca1eb498990030fbe4fbc43248058be245fa28dc02d005e1b3c2d989110be243b428d88910a6e46b23eac62b127d1e8e11388b3119220fc3d18b3d127d1e8e22883490ebe3f647ab476d82023df478746e9a76649a2367c545201d1a6e15d85fe844f1a6c46e822712463bdc4c584c5005a24ac3678805273616443d1891d040e0bac3b686308d9f24ac34d88dd044e248c77b898b05d21e8c34ec207050e00a4016918d0d5e1a1c93d822a8d37089c491869b094a12ac47a84c7110d1a6e36788050d36241c2f98227124620cc44384cd0b321f544c58287005a00ac229930f0dd21a7415182e70c491a6e11389231066221c26687d513161b3c4028287005a00ac92682e708a617d4987869b054520ce3678805005200bc1c58833076e1b2c37184530bea4c3a419c58d0f451b3e1138923005200bc92a8301110e1b3c483924d099623d441983b508361e3448e4833844e248c92a88870d934c8c36446cf844e248c92a8887005200b436747d5844e248c17f8029005e1e8c3ea880508a617d498786e50d9a3c24443838b0b1a0eda3eac22712460bfc113892324aa221c014802d1e221b3c48345e788a64c3a113c7a305ee179c40287a30b16089c4558029005a44ac3a986870456081c101898b0faa4cfc3c388dc8bcf17b43d1802d00560be429a87510d2e0a8c142883284c31b8c34b930f0bce0a8a113c029005e098411388870b12211c42588dc908f089c443858904c200a4016802f0bda211c30c87530d9a1a1c1db856710b1089e113858b0f45089e2f68855044e24742d9884911ba3c9c1008261005200b430c87530d0e216611587a290ab212442388dc909309842f684ad08a64c3c3719316908f128c2598ee911e9089e4238887271a1d4c3668847110e089c46e8029005e12dc1da841b203e23d2423c57d108e262c3d18029005a0bc442a48478f4621243a985ed28964e8c42384ad11b921262f6868720420e4c2be802f005a1474483859727de1f543d18029005a4e82130c2f70f45089e2dd8849131615f4014802d005e12bc1c583b70d921b443668f950d161d4c894905f05ce1784248813705c61e8c100820d044e09843ea4849909224742be8029005a1e8c42ac20704561a1c3a9912a909712bc1c5861b1eba0eda424c2f10f45211e17c82f1100a4d744c54841a3c20a7433e88398cd603fa004c009208520d60049234906300247b4482b80124aba413c0091dd5208e0048d80903f002478b481980124ab2408c0092011202e0049284900f00247f548038012471a3fec0091e191fde00490548fe700247df47ef80123eaa3f5c0091ff91cfe004873e8eb700243ad47e980123dea3f2c0091e511f8e0048ec8804b00240124071801201c2313c14b0c4d1f6e1d68bd48c4f053c31380d9019a4cec185830705b60abc78d82548c4f053c3ed878d031a0abc15582c71e3a05440048307028e423415d81f7034a17ec3f190090c4e005411881bc8fc74cec8d681370bba1754282825d293a15e42c784dd0e8648843f187e51e16) (ReplayFast.packedGroup 6 0x451c0b94c2782fe31b25e0cc3d178205fc0be8c26987f38746568c3b88ca384a619ccdf186630e40c08cda986f0dfc2274c3382fe05f46174c0d99f24b246a44a9b99ca30fc0c18d3e84fb2a6c6a640f9981a03e413e8d409863358c0be8d32985b0c3c6fe4c2b8bda424a612c2d90fed308e14a8302983b0e741c984ce8103020404d4c1b892e133a5efc03d1a452f76513841b14552f6e5ef8bdb061a2f72609c37b25a5303607c8cd686d30da47554c0b9e0a459a600c1fd10ed2fee1898bfa97ef383c1898d8e97e7143c2888bae97e307f495c4149a41a482c0a447e98fd210121b4c36906c639f25f2c57d0b024ef24c4c98917c92fbe0c08c64946f16ec9c48415146d2626062898897cb262406480c117c92f2e015802d00522f2a5f5c01d25d52f661c98404846b0d7c11a4bd18ade50d25e0cc330302334a1cdc40708060e6c1aa4b03807a2c0a597c17d1ab12cb600e835487cf0f9c32f91489607010401f8cf290c3218459649d3807a274a568c0cd294d2b0e6ba8c53030233f254dcd7502fa33f24ebcc6d1b22060468c49d59256096a4e9c03b1845274606180b718f92536063894c939f2fbc1878bf091af235c6f449c79822527c63e49bda3ca023c03a8c7290ef010c43b49b3a416026a46bc36d2929234646888d6934f1fa493449a59aea38241878e0085870ac4161499b93363ac41b18e9493370db41af8ea2854f07d40fd82a69313262405f80c717e526265ed80c31add25d663e81811a59244e6518913183d257e02180cb00e1253605c8c7c9213242460e494183ea07ec156490786f2241a49fc195032e01c249cc4e51c2d241e06b890692670c1c02f493184ba415c188830d1af9244608a8910841f083c045825486e301241b88070925b060466a492b9e360aba492c1e11dd9248e10d8094923f086c0e2491d81c2040a000c21d0001246610e949e92270604649491182320434673490d821e04746484909830232323b7c26d04ce1dba483d20b2479240602094ae91f709340f648f98b264fca47bc8dd0cad23d6098921e91e70e8c26748f186ca4042476cd7b1ae60c346c148e591ca23b40f481db1bd523b64728de303be37fa472c1dd03d6079c6f348e19bda076c700400580760f941af800491bb07ac99848d988a64dda46bccd11a76060461848d1987605fc0be8c2491272344449817d185923466a188931885230e46188d1182e0eac60548d1875a0ebc74648cf98a635340c18cfc91873a1c60883b11d591f664cb88c320091c9e62983e51c290e9e39383a70fb1232e20a86f490bf129442f46a98d5218c2464c379089d0bc622a8e911fc90b3617882070b16515416648c388ee265216ac57f0e221b341d993cb0b8106ce09e82d48363141c282812f01b614a2026c4ad266a3d0483a400381fe19ac32c867d036606c40268002917f0de48b548b3834206ea000c02b000122ae06691f707fa4b0a1c0c0dd0ba60e0422448a78a421a3244dc131090d11be7f38317021e0474237489382fe33aa447c4771dfe3d42446c5b724dd222e25e849a910f1144867488389624dca07cc0f91a8205f40c08c369103364c1d88be490f3103c4d444bb883612ea43bc0cf00e121be290919890cf1c1427548618a722cba42fc13d1dfa43ca328c2850ca110ce2f88ef925c110b6219842d00e121562b6856b0086012420547458be217d4536421998021d1410c821f17ed1d166a28bea8d3745bc757460b8516081c3a244bb8822269202ec05d22062bd202ec05d158e105456143a98a6e1a6a129c24b0a6615da0e2c253137a07144e98ed513a9094e42a8989028e0ea20e2c1c510aa26241d482d904a50bf617e924a875321544c484bb13a60ea484189c68bc3155c2f0860b091512ee4ea84bb1daa26f242bcf531db912ee42a898910ae0ea44e38855131227542f6885f05ce3ec425184bb2222266a42fc5ed0752271c42a898913aa51744d385ad19de1624851899a90b316cc8df48579dee274a42ac2cb060e0712426c5ed2851212e25f81470f7f3ebc172444d827a44fa1d4c85913a9094e1298f091335094e3c6908113a2271c20d84b1138e27441d489d4838b11344e989d512ea07144e8825312be524c1f6898905ea0a143df876b13791efe4ea814721464a742c4899a889b07144e8844d10ae2622226c1c50f4a2742129c9d504a64d7c872910b137a04dc4a68edd0eba4e743df899b24aa274a129c9d51312215c4e982518bda0fb20e2c975038a274c4ea8f510eba18ec8ab895f04a226249af90e5137a04dc3df42518bda4f9a0e2c1c513aa3d443af88550d4625d487789b2838b27544ba8f510eca1b044e381c5131209444af82e9057a3e6a128c9c7131209444e9825313aa49544cd83e988360ea2129c4b1109909464ea85a1160507164e389d51ea21d7431d81c504a24b9c4e9425193aa168477b9255137a4df44cd41c593aa25d47a8875f0d4616ec4af902d057a11340e2894d04f6099c6fd41c5838a271c4ea8f510eca1b043b086d30b4216ec12989a7082a38ac8ac92c704a20fa406891871c5d0fa60e28251013a0fa429789ce889b25d44ea8f510ebe1a8c4af902d038a0af44e387650d8216ec226825310962532129c20d0b6e4bc4129444d938e16ec4d3844d1ebd21664d98edd0ebe3f647c3897490af))) (q (q (ReplayFast.packedGroup 6 0x30b68e78f0e91db30b447643e780760f9a2b8c56d0ae21752712d45f27852cbe5978d8e985b30b471283131c0d3d1e4868911193d3d060ee81e71bd13cfe63c80b71889202640491829c4f079c0f48e269aaf07dc0dd4c6998d234540c18d568d371a6c6da4f299a4a3bec9a94f178342462a786c37925a501f603b807d17913bfe8bc821301da00922d2c5a51ad138fe29985d10b9649422d2ce1f1832333c72f8e3f0f3a441c2d243779dd20ddc9354ee98b660e6a6acc0db1e3931ae6358d590306345a6d1c4b30962225a6b0c5931b45336673784e11ced31fe11e830887e7489c00e83f2985b0c446164c4998fe05fc6b0403f807e00ec6244b2f9dd22cbc66c477181ba174c3b84efd8ade15cc2ec4ef988ee294a6b6cd6d1afd2feea2b8e10939f273c1888bfa9dd7397c1888e1e9dd305f468b4cb198d6345c0c08d8e86ef0ddc20140519962014225dc99909762722659c28521a532c6659845d08c232c20dfc33f067a01bc0df4cc988ca332274bc36f06c63a5a66ec113023e3372680c11b021e3402773ceb51a6e11ac74f4ee188aa3a0267cc5992681103e67c840e9da34eec4bd4ecf89664f3a54ec47715393b2606b808099cf04446734d838b16360a761c2150b7936762d0937c8def168437b40978c46025a45fc3f5117e0952674cce91b3a11ac6d447f58c0e1fd2758c5a10e793aae20d84b1111d37b607b87f68937127c24d839d09b5025e04b90af1bda44cc1838e429c1733e45d4473988be1ce26f6c097215e37b40c98db30966064c6d68477223d37b67058e5c89cf37b42734e459c8a3ae2347c68f1f3d3a8e2d38e9d8b163b9a677c5ed19dd3a567cf875d0c7644aa748c75d059b3b9431d82cc9d0f0e7424f4da1858e368273ec3071ced398e21f843900e137fe03693d09adb388c1868d6c9bdb51a46d684e11b4d025e04b8e2c8b63035c04140979bfe16c404b8e6317562e9c2d08f0f0ec21c448068bab13964db4a6585370bfe0b141638ba30a722e742cb83350a4e01c415293ac812f025c2d8c2f722f5025e731900d16da2eac5c084551bda147c9b689cb1cfa2d441c68b3d0ec21d747b58493026e05dc0ba8a7f012e03cc07a820d1b4a284441385b1173939f62c985b3072610ac47c93ef1cfa2842740c38d235d39f676e85af0ec23cf47c18efb1e7d398e26b8e459b6a138c75b4e3385e627826f6cded1c59383e26b8eb29bdb383c6f68e33094a2bb2719cded1c160bac8bd4e0f9bda12cc72e8e0f05ee261470782f71daa2642707c4b305da38ca705ce5709c636126f6ce0f1c66383c7058ded15ed382e80a8e0b095a4a042f68555153d36962a58da49c67135c72c4e2d89ae3ae2707d36515f22bdc705ced515c938161838e789bff135c72f4dfda2a6176a207cb45081e2d72295c0d10a5534ce699931d1ac536367508ebd0a5e37e25fac5b51ef2175a5f3cd8d1a2a05f46ab440b8b66102a1b4c3691ae203045f34369818a02fc5fa4235846a0da26fdc37f24b537d61c1837f0bb937b6a558baa87c3164c1f0476b850a1daa6f5c0430092100a641cc8302fe358a6f3c1930f152f662d98bd89bc709d413b80709b9f470c9d54dc9a3ce3e5a6e1c4cf201a03e26dfc287195536e60c98db89b7715b42b885da9b7312cc85345e18c36178430a4da58b261514004843f01320e526d1d1610bb10f861f085da9b430b140384d9fa8e643e23c5c2bd0f15364e7f187049b07160c0e24d818b5a1acc8c64d7d872647fc9974853a5ca05ca3fdc0cf193647fa1cac39507b91e669588d588d3b23fc42987990d3a1fea6b9cdb5190e05fc6b4424984923dda6a2cc3318862a5267ccd4519f210545894a91857a2a421cac395260135be75c8eaf09ca36d211ec23d048e15da6a4cdaf1a6606046414d45883633e26a0cc6d1a32060c6ad4cab827a32aa69fd0791a774fec6da4d0586be3412695c0c32935248e060892291b3129446c4893826e224a219c4ab08651cce2da8732874b15fc1d2469d85e61a7248ec10d1239243608a890c9a4b16cc9f04d1b82463f7228ac0bf0a2934160618ffe901715d44054cf996a6104459a4c29990a36cc0bf8d66926738446148e6e859f0c1c4998e10804f009c1674bdf80822f7a050c0a111fa12b446a4cf386f6490202fc05f1c21282650484a50966282a504ca09095a2842675d05106053396757915b1c3d31be7e7837b18de4d32627cd391ad2060c6434c0f817203146274be397c63aa460a83ad1d152fde5fb8e2c91033d447ac85648fa722043e94be397c630241d58c0e97c70ebc1d88e8491032f8c4404ce3828e135a66fd17d0b8915ee2bd858103891d261c991610e920f6266dcc311b5d335e8058db499ab36cc5f483b11b35334e2fe893099a3094c4ee4cbd8182030c70b4cab88a61232654c15d1865002e1c5800a994f045408d8cae9947224c6b44be3875e0eac5f14c93a88a3612291c8b30a4615da648cbe91b660ebc6d349a5934a3412647c2d913ad3236126854e98f704cc2434c79817202fc5e4497592ea369a63ac12111a131be1ec85991f9e0f741ca833a986b0e4c93447c98bda1f22614c5bf1cf52a6e1588e30925b2a6c614817f125930a661a817d185131961878e3c86870d0c6b34c43848a3dda4d2c30f288924c649889a4952b364454a8d5a987b) (ReplayFast.packedGroup 6 0x2e5c56084c9168e1bec15a8f3d161a0bec84f89e1026e055c7b482ab055e286c16282c7034a16d440887a91f262eca23cc4cb046e072453a84cb046e07242648b47097e2e5c39084cb15821be435189a6856b1bfc7e9900313c1072611b84bf0992132c0e48aa5151a1c8437e87630c562aea0e4c4cb046e06dc2dd84c909460ad422985e50a3e088c0e486cf0a8211e459f909f0b4e04dc7f34541a6fa15842d38bad124e15020e4cb1103922d6228fc5bb0a3e1b3c2ad8a4316722c742bac5f50a1e21122add37d0ab61584409880f0a8229aa28fc4530bca2c442ad8a4a856b06dc11b84bf0992132c59482b514ba2e3c28f82fb213e055c15582af058a0b1c0d288110a1615d431593b51711147e5c785a715da0a2c4e186b327550ad611b84cb097e06dc28f85f5050a182c3678b8916ca143c22882b48c17132c25f8237169a2cf43af86a321de2d9223ccfe115990f9e17b8984856739c47328463197108de25f84c9094608dc15983e708f611e22bac6cf09b911e655389c518562bba159c2370992128c76a87c7264e166a11bc1b7097e132411b850b088215d4159847908b50ace1598575836e08dc2858441097e132c28f84c90aea3c922efc2f70f0d15d602684798b1e08c49698f98846f06dc25f84c909e608dc23c85b51f26116e1f3845b094611ee2f690dc88b7128c59589c517160bdc22d8f7314be1d4c84f82fb2042055c7f690ec88f308dc159c4bf0992128c18581d3056617b486e83e78b1616244cb42b3941a37c211bc1b709e608dc2da8f93097e132c28f84c9009b409476a85ed08a62fcc5478b3b13460bdc02685df026e427c5224237897e137418584f3036e12fc265851f09921b3c11b82fb07cd08de2f68453204a08dc76a82b287cf46ec84f90e902ae24448c582ae85672a3c5a082b3148908de50289e7140232cc4f14201840215cc2ba8f85046d0ade17d82aa836f132c25f81b70c162e5c5c984c916520adc57683a513850ade26584bf036e182c5c98b971ea213245948b93172e2d9422887630ce61d7c7ec86a30ec21c442bf85a1154a4ee4877876d08e6297423d847906820bec84f813702b61bac0c2818b0da2343468c830f06220c2c15b8881189a08bc0ef83e68c1706dc25f84c90c16215c593911d2719215e30584a30f2519463ae863b1ff9182e0db860b097e2bbc2f684a3154e424c4e2460b836e12fc2648b2b271a1d443518aa716ce43bc0808a5f05f6427c37593211a190ace14282b30ca106de26484cb094606dc30588571e2a114c6ce93791611215e42b845326f23ce45654f15a6f62b32305c1b70992132c251860b168e1f1e5478f15159d182e0db84cb204a2b0458693490dfe3f4c30589e0836f06dc26484cb09463f1476a8b431dba114c3e3875d213e3dac98a4fc5836e132c39086fd0ec640947ff8f0e836f132c26484a3036e2d1c5a285ed27461d2c7ca8a8f266a04dc84f8a450f930bd414287c8836f132c39086f90d46409456081b714ea269e8778b78836f132c81287210df23f64351838b09460bec84f813702ae04fc15582af034a07dc5748bb3036e0aec5608453058e2de40808fdb056e3f141a0809d1772221c0e58b5f143610b44d347c788a6168479c8a8d0f8e290a80ac2e9105d40460d588308ab717d414284530ab64df254fc57f0b1a277a0dac545006e2a7c2ff81b5201f5244680500ba04252e2796cf53236d094e796824f04a540260689078a00b162c2c489a29fff16842d38bb48f8f0a143e38f0e9ffb17b49d144058b6615bc2ba84049fef15bc2b985d49feb042c7f7c109003201940564feb80423faa202c3fb08093fb60d282ae9fd701b419b4fdb96f22b0422a8fdb23a93f9e39e8b1c9f2f1fec7bb4dab9a5e36aa3ccc7991b1d382e1b68e0a99db129c6764f3f85d23e5a712ce2508053c360468f3e99f30bb477142c382220b0a3bbc2eb0eed13062608cf89bf713dc6fd48f187763c321a5c35f0695001605e80048abb00ac478451b87a6146a2adc55d0ab50b0e0ee82c2906317c44184fe58246460a7eac0dd06fe201a7dfc2070a813ec68b482829f5712dc256887a97eb035c04d4a33a22644e451946e98b6e1ba25edc05b00aa113a4e7c9cf17b5095e12b8bf49eff36ec9e143fb87f616cc1fa92510bb517262e490969e830fd42224db783d607740f18db691c33d044704bc189ae3dfc26d46c386be0d343618424953737c454d8d18925b03e45e083ab12593e9e72e8e5709c239426bcd3a90c3d073e0e781049a033d347a581bb00460cda66cccd91ce5339e2c9934099bb33746808ce71af124060ef89008b7f16fc7304f47a58e01bca084c8b88621412488c56f2055243648689111e8e044c6454e0b8b7e109a66ec11d19b9103e2078e0a89030dac2404a37a712137c51b90e6908f019c4234fa18356161c1154ced883633b27cbc2bd217d219e7f188669f27163ca054f7d806e2e2a506ca0d1722072c55346f788aa1bda7bdc6b5084d3de65a2843317613b5e0e58ed69ed316ac8654f6584be080c1124f6184f638421eec43b0b260f727afc0c325a13d7625e93849eb7080c1144f59a32a1714046838727bd2a7e2a280371aae17fa3e3c75f0eba4a7c3e343a99376481454f42b387520aca7abc85d0c26162c0e24f53841a09e27a4c571093d)) (q (ReplayFast.packedGroup 6 0xd7c1b28e1523d6384a1ffc3ff1c3d279e0c6893102ba278e2308e1c87ff042c85e80210032039c0758d4d02fe314c70889e307fe042403680650156092c79593f493c703ac6a6817f1fde314a4e8c0b5018e02b41fa8e16822b043c08a8cfd138f048465649bd895612dc5c449a78106163c93c49a593a2271c4e889bc92af38dc5fe8c571a0a38d2270c4e11d6d245e0c689a48bbf162c2ef4787896e3dca300c7870c020a9c8128a44908b03e416c8c5c8f0f1804153891705ea21143678b13200a1e1a422c4590bda2cec2878845151d245e30082f50b3518062f68601054e3c2c9eb8b2b14be162417a86190ea22e448868aa691b73db4386477391b6237ca0e862a87bb245c4758715112d0b8644f88ef0e2a246a153c2e1054e152c2a685f708761324835814d0a0a24fc5828fb909b90f5e0228c3285c30a9c2a284c90ee500ce0198ce108c63a62153c2a71b9610ec2b884c907ba164c2ea85b5098e26741eb81650ae6255c0a684f906160b845198e40933b03548d143d7887615c426483dd1e3e0a9e6e5843b0ae213241ee80d50b2617542da82a700b209e2153cdcb0876132428684830ae20f742c983d701aa1fbc0fa8527067600842848fa90baa16d4263933923b6137418590ad160a054c0ac82a71466316a4caccc3179a33146828c1e92af17fca3a850c8b6f16dc1a9494998960ac4617488f892e30ca446c1c90a0d21f61d289e290c306e401b484d89b649fa407c16d05591fc6136873513451f6609e845321f51cd613687d90e6a265c17e8ed513411f66136897f0b420bf44d08be510991cd613687d913262cf43ae863b04ce252417e933f0e691f6613687d913320bf45f289a10b423b542f68997285251744bf47d984da3d443ae863b05fa4b9c4d047359342455c4ab42fd8e6a0bfc84082fd0fb22a1a17ec7d90aa60bf439a880f05fe071c25184cb098a1fc459092051d62506c51e480f8fb20bf47a887610e221cd417f87f129960bfc84088608fe342044cc47d98aa61f6425290d48fb31cd42a982fd0fe23bdc7a887610e22071c5918997234a2c9217ec73505fe154c3c68ef7164e3b743af908316621f6452087f10e760bf23eccef7164e115430187d90fe3128c86a47d9838e2cdc3bc8a8a8e6b203c39a87f10fb20c043c68b2715e6267a3ecc55308a21fc4262939b0f6e164459b899f0a1e17c49848a8a8e6b203c39a87f10fb23d443b286c10eba3b943b087110d0e4f6c4cc887d13c51f662a984511ea21d94360875d1dca1d7c7ec87610e221a1c3f8847708e2278c3ec84c50f6e071429c899c8e6b154c7a8875d1ed61d7c7ec87610e22203c3f883010c06532c228908113323c0c1a08735098a1edc0e2896b0a1e17c456f4735a99626642a9899721a2129439a8993111e155c1c3840d25ae22344a447f1932a269c5208f510ec21c443f894cb12ad1fc64ca89a714823d443b286c10eba3b943b087110d0e1fc44ab89e38b42160417582070eee09b41688631062a171418c81e306da046c28a49a7932a4e143c684c505ce4edc51d4995a02a154a407c80f158e3b743af8fd90aa63e1c53b485789462e32407c4cb270a513c565897f144e481453b473b826e23622a9c73b08b22c74100855308b22c74100880f07be2c6a407cac505d22c7c2d08995250e2a1239dc459163a420c1004553a7b628e222ccb1f089b2a1422682511589113654282a1089a28e2150c6010bde0a1417a82bd21b6184c30a85510aa63c3c3af86970e761164150444d8402463c76a8b1484032c5c42b8201163e113458e83010f1a2c6c7a887650d82269c58a84a508a623649bc880e934f3bdc5628995124f0bac3c9444d963e113458a933f158a0bb4433d1e70e9644f2226cb1f0952113476e8709101f506c5624201962e2c7c0c989fd04022c747db89948403215c58b8b1f101e2b1417d89fd1f021d8c320875d1ed61d8479e81930f1a3bdc58d8b1509ae099c25288d921f213b409b8b0f081a080453f4857963e215c58e8a39132a162c2f782f51d062c6242bca3910ae128c58f9385163626549028a8490af28e458b8857158a0bfc4ca878d16360bcc3c986b71d8a3b7458f485785d20a1c6558b15098a26549c293ab16363c0435b879290273d4476387928167114c433408ba132022c059480f950a265417592870b4e2c623e3c62b17411e4e0c9915c8573081c14382ef10bd082610481cb05711d1e09b8c2c8d67064c6a1460b947e0e94536455b85ee42541368f8c8a831d7c76e43c7885215bc26492ef231202648e0874687770f1c1dd85768a3f244412a4479870615c47e6445b89e206da167c5b3080d013625f804d036e0b3c27884a3217a116c26487931f462d9c58f938319ad116e25184c90f262a3c8128aa6859f01340db84bf09e242f40ea8fa316c63b545bb404d839213c4242848309fa0b3c26484bf08f2378c02685b30736033c60080ab0ae20074a049422809b0c2c85e851f02ba46ec02680371f2642c47c4404d8c02013422d451f9eee0c2c4684479839213f42ee85fd09e214c2182c30b00bd0bc61a482f0859f0724278848509060b3c6f183051cf10b3e0e484fd0bba17f416742b5a0de275a11bc12120de0aaa0e4c479099608dc0e484c9168e12fc5cb81b717720ad49a492e128362c3215ac4cb097e) (ReplayFast.packedGroup 6 0x308464291df02ae30e2073c0e71842025486140e7808e312c0ec802d008a30bc087804918ee015c02a805900b602d433589b300c2040c63e409580ae015402c805b012a30840738c79129a241c08a89b282070f340814115879a31cc081c4651909039e14a8045185e025461080ff0cd600ac08780e518b2012463b80471896005c4808c890206311c8a780e718e5040e14a8045185e025461080ff0cd619f4015810f009231dc0238c4b00ae01640e881d9033644940d780610c9a2f242898c7d06ba497c6394095852a0114617810f01ca31640248c77008e312c00b805b054a311c08a81031792087c89285590cf60d7432b8c7324520252081c045031a040a08ac18d008a31e4081c153186503960238045185e25240f682b101ca073c61040e586a22f2401481ed009231dc00b805b0206311478680e506c60d746448c73066e453c91283a3188e144c01b81cc81cb07b40238045189630bc088811501ca0c3c61c815518c1040e5e481ed008e01144a48c4b03ba30bc088805703a205840a58c611872039464381030cda0c3403a8fdd09f613e463e8c8106d645ca1a8c15f02d60d4462243c3861a01d21a8c30f18c10afe0aa8c3283db07b4158c295002a01648618c2105320a060dd8c4683db01146178047189607b414086a505850a060248c7718fa0d7c023804512921d9c6178c8708d6320462581dd02220744030864d188a13e44168417083e1074414883d17b2209213ed0c3184107b60248c77008a30bc2358c8100b6015ca4c8c86839b011c625819b008a30bc02a8059129207b461090c3052a47d433b867b0d02195c0e68923045e085e140807483db0a640e7c66f123904560ee82b1208d039e23185fd190102d614e80fe8007087c14e8002810f47442d991cc80ff15c4a114075816a021c03f8d7501ce01d446780cd02520662073c08700fe35d403a80b5119e33f46a68e110e56380470f8cad01ce2fe40b29231224e382470a824d0fbe37a433282b10cda49d490b8e1881cf32b403f8d7500ea02d446780cd010e039c0b49167022a3872073ccad010e01fc6ba8075016a233c67e872b1c0238243ef86650cd619b4073807f1aea01d467e80b51a9a387c46780cd010e485c0cc8e1900da49d44558e1481cf021c03f8d7500ea02d44678cfd1c221cac7008e1f056237a4126928b03da385c65e8dc513fa454205ac0e71c3a01fc6ba8087029632b405a8c53242e045205ac0e71c3a01fc6ba807519fa052c656814d17f2073c70b814f1c12043405a80872476118432b8e190cd2459c07891e3052a211c70041cf80fe35d40a58cad01ce38748c2811588c2386205ac07f016a35d2073c07f1091038e069916681970fd429540b580ea33f407280e107e2353203ac12300ea3f0c6a640758246021c56894a700d2460c70b80e7019632b491c906f1c02045c62980d317f201d405a802b01c604548a4822f042e195c91d879f243a1f5470e83a31c2605a470483a723c644ec3338e21039e235a10bc0cb195a021c8378e01022e529c09191831c2e02d456881d1005619a446e8217045a4c447108e091b8a0a540b48c3f0a4247f208ac0cb195a021ca5380d317f2048c8c18e1715a2314c33186610cd2195410b923b1c1205a470e40e787c61c9c1a881048197039c8594087810e09f40658cfd138e278c03f81151ae9085e3ce906f1c01032e043811501960afc6568217197a116a10bc4df01960f0c70e82171c320afc6568e171a9a0ffc70a862f02be2fe403b80910cae1bc43d1462f875e116a1ffc0cb0786387410b8e190a0a117470983ff1a99116e0af8bf887ff47ac0c18c5287e3052c65643c382a2052c65682bf9c3a118413ece19042f13e470f411589ea387a065c4fb1c3d021e03f8d74810b0fc41a9407f80fe2fe4042818d07fe09f45618cfd1c3e49b470b89fd010e274401e8e11022a032c074815702aa38741d7821701d210246e281d9225e37a210bceed08120e9a065c07f17f206341ff827d1586280467e8e1f24da385c4fe808713a2010c01e8115195a085c325864d0cae19ac07f8295057e17740658e1d092e0574704829d05e6371477691e50746384c0df845b24010afe65683ff19fa045470f818d158609f404389d1140249b470b89fd007a085c326866b01fe021415f80cb0c5d085e1ff8cfd032601fc042818d1586387c13e926d1c2e27f404389d11c2204540658e1d02ba0f0c7108e09195a03845fc8bc517862384078866b042e0e8c1d689391c2637141d3837d067e144c00142178cb21b1404a8421084e024410b85a300f63dc249cc3a3075a44ec70943c383ca077c1e18dc491c33824656829d1b8a0afc71081df078723ec6f442bf9c1232b414e8dc5052a17f443793f4819732b404284610bf6386203fc3ff031a2b0c708827d019601fc893815b02a6092c70e8cad01020f0c61d4085831a0ffc13e8931010a05645fc408587fe33f470f818d158609f450089391262384416c8155195a057470e8e0124da385c4fe808713a200f408a808d075e02144f3864d1c3219ac61f80ff18de308a042c8e1057e32340429210927338040c683ff04fa2b0c5008cfd1c3e49b470b89fd010e274401e8115127238740ab815d195a0aac70487df0cd645443268dc5237a2382500c02b005232b40a98bf893fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220a051c00f0072011c215889f11a624142068ef12719026e021800f00ae01148c19470808f10dc49e4039920a003c02a805b088e130c26d905b1d7212cc4a1400f801e028c01c804300aa01240238059050601d43b7826d0dd2100c3c4400f814600e402a8059042e026c141843700ea003c39a409b80720154008801700b2016c141809b086e01d413687350f66132c7e783391185085e051803900aa005c02c805b0992085c14180750ede09b41ee93570f65085e0518039042e10de02a805905061eec136807487bb015402c8bd125b61f0210bc0a30072085c02a8059086e0a0c03a826d0f121e3c1ee81010ef5085e05180390086000c10b8f390bda11b445183dd0302156c3cb446d8092010c61a8f390f9d10de2688dea807310dc49a80550092011c00a804300b2000c01c84cb27b63f3c40682830f5606ec48780750356097c6ec8ddb0fba0f9437488b0807311b402180490e8610dc49a805700aa01143108199195200e2236c0130022005400b8494886f004c0088015002e10dc2368495880622ba236cdeb086e015c02a8043008a066401c888f09ad10de49e8437116237ac2688ed511c510de463883d02020f72201c7a1086d0f760218003009201149fe8d2685c339bc1f28e6a81470b841ee80430006015c02a8049002e016402d88bd28da028c21b87e7033213d42da82a71f26100c44f44378086012421b8003008a25d40c083e51a4d0b861ee804300924f0c1ce8e250a6e3ee42a282e0883b4cdc00a80171f9e13349604403867226cc46143dd8092011c02183dd080651b47508df91d5e1874456852f0ec21d746c690210c761514454846d116e426c2f585830a2e10741d582a710e91076021804908061074452446da0a23ef443a43dd87ba0a9c24a43dd8092010c2368e25278614dc2a2839d0b860f743178ed510f518be81287728b87010c022878d270a05740b48c3288db170c317846d270a1314269462f8b860f7c45b85c307be225c00b805b0c5e12fc3f08337118518be2d6937d11d5170e26d84dd009218743ae863b002e016c25f83370462170c84d8e9f118a3fe448545c3802e016c19b80490c3a1d7c7ec87611fa2011c2e185370fc2230c2a9888910ea37cc22e8f428b8712dc2a988891f7621d224ac4950b8518763158b3d115912560248043007212549e184da8b873ee426c453d894a1914390446d928624a447e88cd0c561d7c7ec85a70092010c23b8f43116e3ee49e18da3070e0e7479d88ea88b724f44a191a911dd107e09b814719f211b220ec4df00ae010c022805b090e228414d84771a5d0f5e02183d6842f16ec02a8059045e099c10b441788d63a4a202c177259e05ea1ffc2ed14f10fc640782a8875b17d486342c9825e0b221aec4b121510d4663a8174857f52a473942b3824205e2158c4cd11f24964215936723821012140c7611db909f63b08f5084b304dc384420f8b42160413682071f920bac3bb872f1eb107b61d68f5e83b3366463881811a3d073e6c48bef1a2107363908b96835f079c0f585c2822b3b949d541039b22309c6ad40d381a60662045c08b041e02b2072c11502062cbc3cc812102e619fc89380e5228d045659784cd022a042408590bd1fd60aca08ac121165d040e3cc8b2f0b3219fc081861d024205c2081c7990b3219fc59780e7824205ca072c39323fe2fda05ac5a110fa3d8a03ec38b0ded002e2c4800a80c303ac8594003808a000c63080b500c20afc6104061816a01840018c61008a30cc4eb815d05b23214236807c816b039462c80551e3a000c6308161184205a464280b5190d01860018c6100c205840b48c21190a321c3d080b589f201f62308c8080c30114165802d860e275a001c07d05da01f417b8061005a31140018167190a057c610814d00ae015402c878114fe11947a9820d18e601d43b7890712221eaa03ec02d188a000c0af8c2100c2059ca278c85029a015c02a805908ca31cc483807d10d629fc7a98911041a024e4a7807480fb0bac0168c45000601840b3944f0f6501860168c450006057c610804718960114617801500b20184420828080c300b4622800302be308417380e518b2015c02a801500b2016c6ab89b3188e3c2414e82f71029000e00190c3179200b4622800302c632140308c730762052c61c807d01ca31640238c4b052a0a9412c8c4680c300b46228003029630e403e8bc901ca31640238c4b002e016c0308295054a311c19b821f0746024a030d0c300072f240728c59008e312c0228c2f00ae30840308c4700061a0c00b805b067630840228c2f052a03fc33586dd008e312c0308c47021a00b4622804918ee01640e885130a4232240ef852f06c61f0c29e8075012b16eca014003808a30bc0238c4b17920184623802d188a015400a805900060a5404a821d037a01d41188282800701146178047189601846238003047502566398045185e2f2407f866b0cb2269404a846319010256281885a80c3087c4204003808a30bc00a80590a26000c140402d802a016404a8281012a0114617810f009231dc0238c4b00ae016401681d901ce31cc08190c3184202d4335890700c231f2081c047189602540228c2f1792087c420827c81cf011c62581d9005a0114617810f009231dc0e8835d01ce2f2463c821f1dda191c42083b10caa) (ReplayFast.packedGroup 6 0xedc7f981ad035201dc1b680c32025185e517819c8bc31c540ce8a8f0d32268a0cec19d148906b622984ab065e1c6408c8466833b1614255832f0716205c40d850f0e421c547a28ae90df61be437e853703ca0dbc36686e30eaa0ecc8828719081a030c08c86470cf2067438b85bd0b3a29cc0d68215a85629d20d6c5910ba906760ce8215035912469ca94b885a7114c10382870e5a0b4c35786b120421bf476c84650921146e533841b148909f62d0851b04f916e617f8f108a3f0e4c9f744e989ea13a2279c43508b1029e0048435014e1ccc30b851e89d313c40e444a9895217821aec5bb04da13a214dc9fb06120a6c4f6941906ba13cc4f98193167a1d8438885b9002e18ba2dcc9f30c8a27da279c9fb098e27ac2dc89f71ea210442bf8e790ec239bc38884f325fa3f3ca3189f48b73131c4f589fb270a12f49be89f086bb0a6c4f689fb167a1d7431d89f90bda42544a3429b861239e44fd89ef0cb213444f981931dba1d94360829b06ba42a44fc89eb09464e144fb89f30b72251c17387928cb327c426b89fb1daa27e426389eb26fa169c4c54645882a3d3c4a3462f86123642310c2fd166918760c98cec8bd737fc8c145c385fa2d122a4c4cd041d14a69e6850c822b064c493855b0d72178c08a452781a2334228dc4a70716106c16a41b98a9206e4293451784ce13a613d8074892f06943184003800622320dbc003036d072600181c8809b000c026449580063f52247c0030fd111b60018efe88b7000c91744598006368204bc003012d113e0018e62889b000c6f1444980063692223c003257910de001893e8363000c0d8442d800610b220fc0030a3507fe00181fe883b000c3e84221800608821dcc0030771100e001852887af000c79940098006002219cc0031055085e00188268293000c40f40a380062062050c0031021026e001880a80fb000c40340718006200a02dc0030ff9016600187f28093000c3f7404780061faa022c0030e7d010e001875a8073000c3f140258006009200ac00300e1004e2d08cde80233d443e3400f9b2613a2001c039002a000c0078043008a00444668013008e14041a1841d096e49fc03e4011802a132c00780490b32164400884fb013501264f4801480730054001800f0086011401c8003008601146518015001e140c024804500af028c75b4047808601146514013802a000c023800e80230054001800f00ae004c00893db01ee2fd40b9402d8b32083a00bd38502d21e3200ac00f00ae460c1eb8003842e128c0018017002a513c01640559dd636d200ac0170006085c00a88010fda051c25287f8802b016402a8015002e085c251938510c61e04902882080ab016400182170946003c02a805b26b24e142cc844e805b02840164059842e000c02c80a1828e028202cc0170006085c016cab910d5005e02c8015042e128c09b8017005a3f4c3b281490b320ce43158921041e1e9a19cc23b002d052600b8003001e08ec5ed4059842e128ca278017802a04dc67c87b305a23f4c3b2862b1251000e10b84a30006016400b409b80aa016c42a85990891016604d800e802f085c02c88cd095a04dc00a88c1028e005a03ec44d0029016610b8137002a003c02c8147029210c42148fab11d624d403e8896829301640a38137002a052419c8ed511450ce600a8b3d0ec21c4419c80150b5a003c2068557071a0e2443d843b11c6171413687968673005459e875d1ed6003c20691b32326237a0a4c8eb1dc222da02cc015026e01640a4833910d622dc59e875d1dca0b443d943398006005420f8307009201147348d1708d639c20a4d01f00b3015c02a805900b60522016d10105a21dd2001c003028e003c27d8043008a00b200bc84f19f22332001c217001e13ec251805700aa016402d81490672100c00188c1119a12bc22c4003801e13ec27b801700b60cdc0248043008a000c84781811a621174690441d918212b44664403801e0f7621484dc8673015c02a801305fe4f6c9ad8dec84774e140ae878c842f085c007805700aa48cc11d8043008a085c24b94708477085c09b823b008a010ca38423b802a003c279823b11aa3cc424788fd0716133443f423b802a003c2068193280a13b210bc21702a23ae2023c4fb07ad00e627d8c32802b005402b8013002e016c01c84cb27b63f3c40e80f70676246c11d87bb03560f7c3dd805500b224f4141826d1b7a1c4c6524039801e005419c84f709e6250c023889f096e00e446940478086003c00a8943008e011421d8429117a116c6198137028e21cc8da87ba8673011c10bc043008a34ea023c015001e13ec4698049008a011c051d4591d41026e02a805b270a187c26388550891011e00a800f09f6140c75b4039809201147734015920a00e44778015128612a404d80a3002a250c482800f081a015402d844f127a0f142be90eb0ea6011c38890d90a6e362c49740a3802a011c01c800f0146133c1e290d881471514023c905007223bc00a89430952003c206891b0b06426c3a9874b0e223e54479889f21f222f47dc893d281e24ba00ac03911de2414007840d094a0054266889f17b60e2c2c8841d12361ca44694015802a0164a278fcf0f7606ec40e891b0356377a01cc905001e015c009801700b600e4023842b113e028c4a18591098a4cdc19b885b01ee)) (q (ReplayFast.packedGroup 6 0x300a0cfce2903ba079c0f18def1c12067c6e8422d8aba06fe47a8e48823f037c08f822d1806030c0df8e50845b037c0b3815f196e047472b41bf89f63f9208fce5701be047c601815f01be059c72e8461196d047e8378e57037e392c1518121005238a472b811f26d60bbc8f582f92442318432383a324c106fe11e8d5500ee00a48378e291cae047c0208361063a1f1432686490cae19ac38180910746048465b936b045a4c446e88295227606fc8de8e610a2637bc297853e863b41bc09082f926d508f606f91f90296395c65b81a982a204762308e5c81bf41bc3758e291b0a037c26f90bd20b2395c2718e5d063a0474190812102e2475c1e681d106260cac70440dfa0de08f472581a901be47ac090936a81bf08f472581a91cae0a8c6c2832103a2048406f41a9847a392c8fc8d5506ea36140bf8bed0352318211ecd85047a47e46aa906f1c5205fc5f68c611c8600643cd831300e908f60908e5706c23614020832120de037e65b802b1b0a395c08e8e2906263824230936b1cba0be432580df0db60e8c1e983c507a20f047218c031ca208f4776835d084d0be671481e305f1037e72b8cb726d600ac6c2811d0c9a19ac06f9053227617fa06fc0f101be042a17cc2f91ba10cae7148cb700561dc406e8e6103d61924381936b26a2232428985bb0a850c8606380bf0172394460191d718c10a8e1b582a3229a394218ec3610546392c8a68e5e85f338a40ee81eb1bde229c73042ef808207448f58e4a85a7032c630417586f60bbc0ba82d285df31ec27b8e5106da17f473042d385a634320bac37b024e47e4243905d09e204840ba42d3834a0dec82e8d8505a604b40be8d5501d217ec15480f685a70dec82e8d8505a617ec65b81a51c52414c8a8883885a7031c05f80b91ca2300c63083c91bf50b062da91ff0bad0ac60a88d5485470d841b38e4b064239220cfc19f1e6a390a135c0c706be192c968917707ca318208cc11900560daca4b423b895612dc5c741f983f2148492e914e81af07d4023408787920de406b8087134e4742115c909192d08964a08282842b090c93141c1821a00ac01e8361291d06b671f8f4125160fd41e587fa835300848fb41a797ae2f240c08be8833b081c175937e81df2c047e78b0c80f3002c03c82a70a26002c03c80ef05621224289800b00f203bc0ce842b0b660f8c0e0948708a6069c09e90df0dfa1d5410a82870919069ea43859308a6144c3a283a3161a2be451a886d10e2160c30c81930ea61d2c7ba942f20421a1c7ca847f08fa122c2b381a7207e26420d3c5bb04ba03242ec8ff10a6e06a428c419d8726164c7cc84d725e503be03c81c108a6144c3a2800b0746067411281ad149a22ec45c8b5f027604e42c189ad05f243240d5900720361d4c3a8874b065a0cac34386971f2a122c2b38fa1207e508404881e90cae192c31b80ef034d06b61128079038206b47f4422580f2214400541c1894612b425293851755067603c819d0476437c0d6c6f90d2e1bf43aa85130e8a08540e087d7035a450456041c185ea38ca0cec0790016122426c8d63099a437c37d8f3d0a260674173948722f2070404d8d47160e06b417a8a4d12ce43044f241ada90229d20cec48909b2358c86f86fd0eaa354c3eb81690d662eaa03cc1ad00f24d6c0054079833a01e458589910e16262a0d6c19d08a6144c3a2850f0c0a06b45dd89e115820a145dc864f107d06b60ce85130e8a12b40d681ab05f243243a987510e961a1c7ca9443157e3b342b38630835b114c30289df12fa455c3bc8750833b01e40058a73146a06740d68a67044a12942cc81930a3e293446590f8844b06b45338a7314ea259c97387570d820bdc3c941ad833a002c2638a75095a144c3a284c70992259c53a8a7305ee09b472e80750ab639dc852818d048a30a20cec96706ba29ca03cc00b00f206740d6826d12ce278426389cd044a12941749304844b09b417489cd12fa0af49d841ad801601e40d68a75044a131c5334225835a259c005819d094a0bac98286b7124d06b60058079035a278411282bd12f9089617484c7139a089435b831c844b129498241ad80164a840cec0790a261d141d18a7313be51e45dd893b126e0a1c1748587040e0a7c0ce82250d0a1a2436f86970c82131c76c82a31752118c23284ea833b0ba414384530a1e18140ce90bb0e49067613582690b0e0b048c681ad0d5e0cb49244079895a0b2ca4585130e8a160c98c400b8bc206742f9800b00f2227444c89a3159e161c0d5828705de081c169822b207e50840f481ad01de4cf4151422b88a61fd434241ad840e0bbc0d585870c96195c0d692a7045506b60d6809085a714ec5a041ad85de01dc1c882d280f30674517800b13221b9c0ce400b8016178403c8b470f4a2d1429c8b40811f1af43c940799346067417981ab0be612b486487510d2e4504547400b8bc2067430b87b50f72002c4f086450f721ed4255832f0b0a0e2c2f9851325c21ea421986fb0df206a41b786cd0dc60edc1d981ad0186191c32a808f00f21e942de94788c8b185c0ce85e115d212ac19785850716191436483b68c8b1ed43dc84ab065e16141c586450d920eca322c077035217cc1b680c3011e195c32581ad26461b82005c4ab065e16141c585f305ea186400587530ea2408436686e321da) (ReplayFast.packedGroup 6 0x1f628385ff03ee10da023d2f7066e0de4282403f838204cc2418485054e137c284816503c6113411080d9008e07bc03e81f502c207740eb80371796445c1ab934d007e2f8c4ca8957022e07f42328c151d5251ac11a81ec83fb30247428e7f1a0a31c20f1c1330a1212142ee8197001107062fd813309ee121415380a10382461429841c1a30a4e142e885cb1c7e16c40e081e182e6048465141c182aa47e44a08c8f060506b69d7849e82670f7c27f804d094611d415384bf02662e5c5a38b7908a640d47a286f917663f643678b5f1e862ee2099c4bf09fe013427e84f10906121423a82a702661b3c0d68451038207762ee857100fe113416780cf165a02aa0e0c5371dd2070460085a70dda36eca1241ad96ca154c7a28b70826713fc02684a302662d940d68b48826713fc02684fd09e2128c241848508ea0a9c22881dd02662ca45a68b890b5a17c419784671f921b82099c2a708ea121424184a309e213fc27e804d03ba07842ee8537038204cc1788b5683c313fc02684a309061214153844d140e06b49be8b1083bb11441188f9315920cdc2ce824900421db408288930e7a2a920e0cb8f175a3d1459f41bf8a1a13a428541ad88a61792033c06500ce128c80680990892113c2c991610ba906a606480c11821067e22a8fe30e96186c2a885571e7505e627e81b682eb0a1c1d6409384f6024a099c7150aa62cfc2d48b1082630c0c519802a823f465c9a885dc823b02c42d989dc81d33fdc17140e39b8e36dc71740b985ae02e206fc1fd00120a0a063c8bf088902e616d846c816f148c0e1408982e2306c0bd4077869e123a02dc22100b61412039d2730db501061fb91da805f33c46ee846b1bad00ae015802f1b0a0c8472f402f80560104686802f18c202dc0c1811f180500be015802f248e053460180c31ca20fd472f402f8172395c0178cb71cbe01cc0b3811c80e700ac0178c0302f2030c06084f51ca206b4704402b8056318405c8e57008234340178cb71926060c0d48d548057397c06384df0172395c015835b06d6032c728402b818e02e40448e4b01c6394482c8fa702a203346aa807307c6059c60180e901be031c05c8e57005e32dc0208d0d026600ac03b8131063e0d2a039c0cd0172395c0208d0d005e32dc9c79147003a01cc601936b01d204c4099c1d705f204bc00a4131805649cc91540e9819a457c06340e38172137c01780cb06f24daa044c0c70172010468680891b0a416493680e28113031c1fe84df019a4e3c8fd9117011203a41b980ca81d3031c05c8fa701be16dc2bb83d12441037e05c802f26d5031e05c8e57018e392c0178cb70082343406f8d8502fa35546498e43293a01d409881c081bf02e472b802f196e118472e82b1018e392c05c8e57005e32dc2308e5d26d601046868e5f09ea07040c182f90e563182063c02f01723bec9b540b9818e03a46c280b909be0104686802f196e0434015803d192605f46aa8e431cbe037ca4e84f11ca201d472e8131033e0c4c3258e290db611940998e4906f605d42fe8dd11cc207dc705895f075e300a0cfc0e91b0a0104686817d1aaa037c7288e5f19260d7c1b28e4b23d63922098c1db03c237bc47d8dd081d30774063c0e91ca204c478280411a1a36147218c9302fa3554a4e80751e3209346f781db1cbe47c4725907907c6031c0178cb7021a00ac0c989311dea17f42df4131805e32dc0988e5d08ca06fa098c13101d239440208d0d005e32dc086803d02a2059c6aa8c03030631847ee872b00ea38a40f3822c81d30dfc0748d55008234340c182d31cbd03a68c280df8082324c9368e5e805f00bc06f8e5101b604a49198e5e81bf00bc0208d0d033e355406f80cd0306318206fc0df18c2067c6aa80410306343206fc0df033e3554206802f02c6397c27c815f0f06300c72483d9118601dc0618365243a154c32a802f09f2057c601802902520104686803d01fa191c0eb8fdd0e56005403a83831c4d037e017816301d2395c1b58c03018639741d7840d1f4e067c6aa921b0cba1ad421083e30082343401e80290226195c3258d55005e0104686818318c2445c7218c43049a037c03a41dd89f2397a0cfc14b005d047e0a68d5481d3057c017c0411a1a3614071802f1cae397c0208d0d1b0a043c01e80e902ae39740a98c03017e324c721926d293a394403a836b075e0c4c71484091ba20e9c492402f9b0a010468680e3023e392472f802f09ee39446c280b909e20104686810f007a054c601840500520a542fd8e2905f217dc1548e611e360db46f786490d4e0b0a08fcd85008234340ee8e5f005e13dc72884f11cba0eac1b28d8501720104686810f007a300c0bb80e91926390ca4e8075062638a4a4484091cc20e9c0f48eec805f01046868d85023e00bc2fd8e28805f36140f18e51018e39740cf812d00823434087803d090e17dc034835b06f60dd47308e491c9607ac01783ab25a209ac64983e3047b41e40bb41e3825a078a0cfc12d1b0a067c72e84e51ca2078e1bf848683bb054c071419f9b0a0104686811f82ae038e0be8d548173031c72880bf0172038c6018c61085219fa071c0c5017e02e47048c0318c219fc8ed83bf079e47fa06fc1db1bdd010672f80df20de38a411e8d55023e13e4a518cb7022e48b47258041251239440cf822d01c6))) (q (q (ReplayFast.packedGroup 6 0x10401a812f032e0024017803f054e1c7c34185dd006e140427d93511d16332c2318eb28083012c01a812f032e002416280a10bba013c25f8043222e074c1858040809f00d4097819700120b140508ff70bba4464025802f09ba14140a8816914fe3c8c4958307009e445c635404f8b6a4b140e7801b2315012e01a812f032e0024017803f054e137c2dd83e308621b3c2ee857100fa01141ad804b278601fc1c2867f04860914274833d00420c7c859811329220a546028e6d0186109436d86690de203fc66387a31981012e01a9119006a04bc0cb8009086217740fd8371005e3a3c01a812f032e002421885dd03f60dc42d9807d1fee1b3c017803f09d20ff40258051029e31a41838a7f0e3d012e00b812f00961c7c3138a7f060d012e173825b18d21a347908c9d1465010601a812f03f602847fb804528ea49c412d40358bf206fc2218441005e01040fd80350392012c01f9470809706fc15381c9000649b497d4041837e000c0e4802f009649b4837803f28ee4ebc11181bf054e243466680571b5235c46d881e908c6365c08f804f0b1e0da4160804080af00fc75a803f054e359c231805702fa34d202bcc0d03d203140278e8c809700bc111906f039200fc75d81c9007e012c0f481e503be370478d8de4809700fc0e4890d054e137c0258c0f009e07249b9404f8b76488408f8bdf0a263a5c896404b921a36a44e98d7118820dbc05d86f319d24884650402f807e0a9c095802f037e110c22084030142116422d81f70392048401b80f725f2047c00c80f908d202b42188c8b07fa17740fd8056805f04ac0b184690012058400b814b054e057c090803f09be16ec16f8223060e02ac2ee93f10ae2011438f849f06b6464415284dd07c601cc63483fd28622c0c1c2833d063e044c7368c05018603a4212804f0db61b643788655005e087c0f2804b1ac900be01784811bb903a67368c05018604140748ddc82272f546918d291a6a33d4061852f0d8504167368c05043e030c768901d01fa03ec1ff40e98226407420b86f280e737347268e5b1ca634245ff80c3084a079403940ab82960b7c01f844109f611645198e5880b711041538381089a12142ff40578a1a0e1421b40438bba07ec7fb8571006216d413b8059086e524424f8627028a053c0a5892b258900c621885b309a200c464592ab08f20d5201fc057090600fc0218503086e15342ee4043807e015c02181c10bee1772021c03f00ae17ec498403f807e015c2428483089a010c153934d0946137c02d84f90a06088406c81dd01620d5c0558be303fa11944ca8121029603a41848c6a8157053497280e900320c240828c6a80b700fc02b84850906113425182a71046048402d830b13ad016e33f926302ed00fe02b81c1090a120c22682a7094600fc33f8f77019e498c055805b003213e4082817301ee0bec1848a94807f015c24284a3054e04d40908fc317da0064972817309f200fa0d6c2d9186504d602b84850906113409a84a3270a0c0c0e0830b035a016c27c89d680b7120c242850900b607720d6c03f09f213740a388d0826b015c2428483089a010c153934d05f60c2485e813509f2053c635413591a2078c0aa8465045502be2308cbe80af010c15384a3015e14149a884410886322c28380570b6a0654004844d0bfe51dc22c87e504aa4e3c00c80f71d1d02be02184a3270a0a9c057843109a206fc0c6819508d200242ff8dd50bba15e438f8135096e12b42f68f0b022e3a0c5924135a02e400409a84ab137a08ec5b28aa5138617c42d3845126123b4ca0d8aec826b154c5948a8d167e06cc2d38acd28363b4a08bc4b7095a0bdc4cb40af80ae010c25180af09ba045c9c282a729220cfc09a82e7215e28ca09ad49108d216d49c282a7026a15341eb843700a214342e683030b62051c0b94135a70a04d40288303028e127c9d785710cb601140b941358256116c97c81ac822f11a42da82c5231e0b1c18380a1001207b40df8ff7248e052c0a789d4815f17fc2a5854d086e0a9c02b84a30a1a17fc2e6854d014216d42d880af01ea04d43758172815f0a9c02b84a30a1a110c2ff85cd070213742da93850b6202bc425814704a605cc0908c32815f0c1c181823d04ad015e05781b10946015c2838043054e4d44837928b0616078c22e811683c7343c63181811b0d06c62ff80af08620a9c1c0830500af02bc220805703de17fa02bc0af09f6110421884a3270a0a9c0d88045275e0d5c24c81e30aa641bc02b40af837e02bc2ff854b03df153421b41ed8bf23d22057c4a3037e04bc0578469001102be0df807da8ea1772021c545008617fc0e785b500fa06fca3a8ac880fb110c3678545008617fc0e785b5054e08c42208337003a02bc99d807c839f00dc0fb823124263e4c06e844111e246dc22c88b280fb151402185ff20de00dc11884a3054e0cdc010840900fa04bc1158461022f319c689407d806e15142ff81f708d20052021c043054e08c491086cf006e128c9c2848509064bdc08b84f700423e4c564859d0b6a07d44ce887726724cec03e81cf075e2f1c5e7818117c101f60238b111626014c4c9404785c231b2021c2a7046200dc2a284a3008e0cc403e81170a12010c43087cb038210120f1c4ab096e08ec5b28b9714162d340f98aa4822f00dc28180d71591) (ReplayFast.packedGroup 6 0x1d843888f4f053a03bc2d0841b15e23bdc9be8b7a853b3c2417e42838b420b9c141829d02e648149438a6b05fe28b214ecf510eca1b043ae8ee50ec21c44343828306020bec48a80b515fd0a6646e916485070b9c2c085a119dd0a06140935b16010a061438257a7561b544934253852a094c6758f0884a70bcc0778253050e081c12b8fcf1e2213140b4828104da01d47e082830532106c8b6429990be2caa141c3a505f90a060778281231a3f4c3b287c685030ae45ca425784a6095c03a826d176209ae76f918c84af094c14382f304ba064c6e7425385e6094c136802b00ea095c4098b0084af3afc7e7816902ba095c12dc1091865095e9668bf11e99094e5858acb15fa3f3c2628f5515d509269c284cd036b03bc2a28231036a45a41bd8d0084873b7c946423b85fa2b3a11ac4a70dea41b2110ce391c7a1184657416b824e088201ac03526e6332474440ef82d6131c07793d927b6002c26382fc83fb114c302872115d21be40d587790fea25a2077d3db02d64f6430481fd00f229b426590830dce03ba0fec16b0e421bfc37e8fd30ec618ac841898b0d9634f20b5d0830996420417383df098e513c0b593d9043607f44e0823514b507f610d81fd05fa08ec7a88a29130a402c3b041fd83fa297a10dc21b14b108d611a8aea847b45f47a7416b9eba05ac25e823d029e188a11ec4bd1af105ae25e8d7927b212f411e824305fa095c9ec84bd047a090c1248ef702d6094c268825b026e10347a380750af609b40e28f510ec21d743888ee5277e4404a31425b85fa04dc12b93511d9205ec1738cd504b6263457e8ad511b652e212dc287185a16b44d48d81053e2d5212bc1bf269a188c0ac88c284a712f483b416b82d6222c0aa8fa482d712f4a27871d27b2090c26882fd04a64be4311849f02d6095c2998c3284af0c8c4614253825a14a2124cef7097a513c9c2824327b20bf41248253145a182c5344253a7b212f4a2793850c3e15e412182fd0492094c518826d28c62202129c50f27b212f4a2793850c460b9c12182fd0492081c1d28a510be211447838a20849307144b185f1065e0a04810917f12c1090e25e907c847b12f46bc84bd0c4612f411e82e70486513c77b8249132228d457194b90e1a1a7c8778a82849312f49c28243026e08f4a2782530922081c16882490d5229ca129c4bd026e513c4b389b9220211443fa86ac849312f4a2793d90a1e1d140d58a5508a24c245124243897a513c77b93d9160229b40e28607050e4eac3568b73075a2eba11ed3d9047a414459d423d897a513c11e9051148908f677b84bd047a4e142638b4525422b3a11ed051134508ee11d83a5170e08d452d423b92b620bc4d7423589224a84593422da6ea0cfc938811e84570b9c9db402d874a00b417e42219f86039a0f9c1f3194236542308c9884370714573918d1fa61d945c2862b171507f657792a11389018603082b283e7328422e8465193d07be2d18f4e83db4bd41a841e585760b9c1878d6c83c71a7c87741dd9a9e3e746bb418198aa060467f41d39aa2315c0bf8d7a839f0dac93941cda57206de893823f036e451a0e0c69102f245c20dbd2590cfd01ce0aa80728363071403c89c482ef106c43c4173953205dc0c9817702e62ad485082f7038905ce0b98ab3156214449c2859102ee4cdc26284cd0f4a287c5508a8914fa17d41438f8e82ef2aa40b98ab302ee2ada0b9cab7036207140b98a7d074a2a242cc854882e716840db8aa902e62ad40e287cd04da1cbc9e0935b151106de84181b1836e2ad20bbca99054e2a2401f817715421154842903482ef3d7455a81b102ee071409b8f2f14f906de0db8ed5154106de2d08177038a3a7453e41b182ee29f40b98aa9097e17b49858a930b5a360ca14417782e62aa4a2e8a93038a17b42d6936882e717b42598d8321b9044e172815905b903d602b80f50bba334c02b80f512220b8c0a381bf0226176c2c991b1099e025a089c05701ea244499d82dc81eb015c07a82e30ae63fdc7c98f170bf20aa207ac11300ae03d40ab81730012151413b830b05ba3c5c15485fd291201ca0b9c113028e055c07f91b100ae3fdc2b882dd061609dc5838059201a38b20b8c0ff019e44847a982dc82270abc08982e3041a26740b84113855e015c08982dd0ae63e4c78b411382260aac02b81bf19c64234a4e8d3a817702ec48c411d8a6603447cc811c826b04d41ea414589ae10c426e413598be363a082c14b1e4207dc155405780ae028616392dc80af015c16281050a9a17fa02bc0a1089e1e34082918300ae0b7a082c105022717ec1554105825a041407f841c820b17ec1548f1b0bee0414096837f28ee0b8c99d830b04aa40242188486820b0b7464e85fb0bee0aa407c947681ff07ec3be40f981ba468a07bccbb053a374a074c0090bb903168c784dc80b7163c2da85450d9e073c909805b0ba902be37086e31d8a3d9a055c02f0bfd01fe5ca8079176101f670d8e59061a38ea039c157012d015e02b809680c30184090817a80af051c267405182564be2027c2990436258a025d471293a39da021c4ff009a12fc264847500862de45a381cd0df23f647d68ac0808713240218d9d0aa5010e2d084ff009a1324251847508a21db4787875d1ed640d45464041836e143201ac0af26e5002e0058b3a805f)) (q (ReplayFast.packedGroup 6 0x2a7c253838b052a115430281c70bea03948868abe838f1a1c366841b05aa0ecc2b0859f0652276c9a582f3092d031e047800f0022414406381c7002209240f2c07914d9071e522861d14e5031e180808f001e414401380ef038e3c143c680c7186e079444d837b07063d2c99b856b0ada135c7e68ce516ba2d145518bb083cb071c828808f001e004423b81e5004e03bc26b8e0483cb03bc1808f050f1a30dc063802709ae23b42fe8f11221e339409b8f78838f023c23b81c7004e03bc26b8cb4838f023c007801108ee12940e3802701de054484f830709ae39c20e3c02701de383a059c2eb1d950046828801081231a1c388903f0ac24f02008c011004e2cac059809114bd02ce008802717162714180944f289211442518b9508ee3b04197883108361b9401586cd043e0ed2048c02717162cac4e280ef052a06ac0488b95083609b403a8fc11ff6376a048c027138a2e2c3d2849115dd0046013851300220b2c0488295138a092412940918b2a009c99b8a5e802316e40138aee801f023c013800f012202cc00881e5099a3c240e382e7130a09244098aea83cb11dc02e82fc81cb0924355401181de092493e82fd0022112c83940b3811e3b743ae8f6b03ca023c048800f004e4054059824914b50246007808f08ee215c3db400f811e003c9ad82fd1d564d6c17e87a5004e3b743af875d0dc63dac8398ec1170d003e007808f01ca3b743af86e303fa0c0492a878d05fa3b0404841fd8eba3dac01389551452115483682fd099a3c249c2829d14610396007808f1dba1d747b580e503cb115483682fd04563c22072cedd0ebe1b8c01380e50b22414499b82fd1d822962072c0b31dba1d7c3718027170e296c92a8ec105f902ce76e87650d821d74772875f1fb21d843888687004e11dc2288eab08e20bf405a925512b5003e007808e812307140488afc801f009c077847708a217d480a80e505fa166426681e5094a02cc0078fe3031a1034370872306523ed42698d6e83cb13342cc802726b64e143128985053a2baa072d01508a211dc2588eab1eaa009c07287a5138240445c340e5804e26148088ae6811f009c07781e501ca0a1c04785bb0f4a41441078621047607f44dd8b7b09222b920fec0ef03ca0394143808f0b761e9410790510c4208ec301872103fa1be45788175173108ee01380ef0ffe257452b8a611f7e28aa047c23b047a0bf42cc808e8477009c077823b0c420a7c1218b7e853f03bc3908d9d0df627248058b9a84773c249ad82e7105e08ea143c02701de09ae5c18079173d023e0778a67047a0bf4266935b011d090e01380ef1b3a0ea211ec02701de298c52b8d9d14cd08ee0778af9130e28ac57a920514f5083e077869c81cb0794077802720a23f3c788920105fe05a410784d7060e0392107c5950bf247cc80741e5841e079407789cd24aa18840138b83095608ec5cf83011e2108ee39086fb0d9a0cbc7618ae8841f03bc92a862103ca367401389bb074a2b941369399002610342088b4b060203bc99b8075221e15ac2b6817119c6101a0f2c0ef24aa1884180878d01de2ea40138f5516fd031e07780c6833b135c6da41779ada388c0f283131c05031e7828fb0804f416c013408f945625741078a62804f13149c2802680bb12c45c640279dee5144077808f004e298c5158a3d12ba0e945334027811e3bdc01380ef00ba27245988ba915ea06745a7405d811e009c77b805d01de031c57c8b35139a2d4c8c693eb27f1031e2d0823d1dee03bc11d8986811f009c77b84c500ba03bc2228193011e0c1c6c48e6d2472500c70684b10fe1023e77b9451004e023c5398a4912c628c40ce8a40811f064c01394511dee0174077844501de0c1c0ea8d89057a38ac4238f1c80bb03bc013808f28a228dc77b805d04d6103a047c4bb02ee264c20a899e805b0c2c9f78306804f13140168ef7004e513c4aa938501de28ac51a8a3104da1604409801305ce29bc5ee402da89e00b401380ef12ba259c4ac8edd0ebe3f647c38952805b4e141758ef7004e03bc047826d005a031c1808307046e090c55791a116dd090e07781931c063f7c6bf40c784da081c17580ef14aa299c3c981930d7a1afc3438641257e023423b84ef081a130428d408f804e0bac77b808f14e62ddc18081d5060e08dc8d0408f85d6090c0ea4027898a4e1477b802720a2187c31185c30ad615bc0478137029e056406391010d5a3f4c351876503aa43bc76e8b76818f3f3c14a80ef131a2bd457e8193035636d43178c9119aa35ac8de80c6811f13147434027873a1314047802701de0a1c4e692a11f9e2e7a143c39d011e009c143819304ae13141ce849f026e3cfc4be4027850e0ba42628027026e127a11dc2e901de20bc4d8408f853e3bdc11d808f132108ee0778af8811f0bcc1ce808f0e22408477b823b13150a7e77b80ef0566481414f8a7a85673bdc4c18f510ebe1a8c877896884773bdc4c8826d01de2be4262883f0b3e2c047a793c10b2a4934206823b2682056424f42b185da3b9431d90310bc6185214ec2e710250a0e080847303160d0404e8c34823708bc1ae4091850609b42c085a1053a081c3bb94c71f920e941759145232a0c6418a872f00f602fc08d8f4f00523c24048888511ed0a8e20d8235832608d214fc2f310250a7614185a11ea2) (ReplayFast.packedGroup 6 0x1086a0080ac883b320c6d74279a2d209e220bc0bd030d105664a81631a6d103e7b5863b0951102608191191a81101e17d80f488071c44343826d0ace157c1c68391257e3d3c9998f6284032b3c4c585a712fe2b3c029820087ff0fa45778aa705160a049cf89c487ef0bec01543e987ee297c17d83e905010fde4e283ff0ea21a5c1fb8281172a27142f78f8b154d0fde4e283f7154d0ffe29a828087ef0a0417a85ef050a0af48a08725034a3df21f4d3210055005e00b82da87cf34a43ed8d1c8187030c0cb8f048187057c8b3814b02c20f9c27c850309be0fa47578c191ad20ebc06185f724363af432e836d1ef50fa627c850300920fa407f82df011d0fa62fb8ce487cf459c27f84f91d7103be07782f887670ecc59a84b705fd0f7e54384b70609003e16d800f05710f5e17683e687ab0c1c583830a87a710bc27943d1a2620caa1e7c5ed1ead010e021898705ee0be2021c2ed01dd002e005804280cf002c03343cd80164002044c00b01110f160058c1c877f002c6e143b780163be21dac00b1da10ece0058ece875b002c54e43a9801628ca1d3c00b14110e660058c1a870b002ca42438380162df21b9c00b20190dc6005911486d3002c5ce4367801623a21b2c00b17650d460058842869f002c44a434b80162a021a3c00b15490cf60058ad6866f002c5d3432d80162e02195c00b15c10c8e00588688643002c432431f80162bb218ec00b16c90c360058a70860b002c556430380162992180c00b17450bfe0058baa85fb002c56042f980162bda178c00b16d90bbe0058b3285d3002c5a842e18016284216ec00b14350b6e0058b7885ab002c58642d380162ee2168c00b16e90b3e0058abc8587002c5ad42c18016285a15cc00b16bd0ace0058b468563002c5dd42a38016278214fc00b0f610a7600587ac850f002c584428180162e5a13ec00b172509860058bb484b3002c18142538016288a124c00b14e9090e0058a52847b002c52e423b8016259211cc00b099d08d60058b10845b002c5a1422b8016280a10fc00b1651086e0058a8c841f002c521420180162b320fec00b167d0796005889083c3002c4d041c78016270a0dac00b136d06c600589aa82eb002c4e541738016263a098c00b13b1044e0058b88820f002c57f40ef80164d8a072c1070a9e2cba063c84526a9024e6af83471ab90246049809112e6031c01f8978818f002c4bd8093095a25c425b896b0bda15f44be85a10bd250a417391b912d1024e005897b012625e4328897d01263d444bc409392fa024c2d389768127002c4be896f01ca024c4bd874f12e2031c4b58397160e09844b440c7818e25f2072c00b0bda25ea063c00b12f63f2c9c6409392de002c4be89450b5e031c4b680e512e225ec048897323de024a072c00b12fa02444b9897b04c251744b440c7928a002c4bd897d012225cc59e875d0c760ac487b896905ce0bd44a9929b213e09644b84093854e25aa048c96f0016024c4bc897d12f602442f680af815e1c8c19490dd0462360a049c00b12fa1d044bd4091801612cc4bd4061854e23e42da8593041a3e641cc80610baa0f642ed8099022602b49ee809105c6026c0a681a301ea08c48cc409191f23c9c26c83d905b205946b940618b2616d41068f27054e23e421f91530122149c26c806105b2078416c88f909b210fca538c4e80c3083417180611a76052c8b38034812308342da8f27054e23e426a8e78811f002c0984079801645ea013ceb909c23aba00bc00b02022b02008c00b0125003e0058a1b158208e45dc400b801e002c00880ef1362009c4d784a5002e0bfc9bd8982802f009c00780ef001626c44d780110f1a3c244da82fd04fa18f40e24011801e009c07789cd138a114c00881b112ce092400b89a3106608d200bc027138a03bc4e684a526b63c244c882e71b7d004601389c501de2734252845324aa268c81a8f950e0a51240fe400fa0a2003c005802701de023c0088591266e06d400b8b2115ca295c2488b7a802f009c2c89337036a086c00b8adb01de12441004017804e164499b81b50436064c116801714760cbc6cd4011801e002c0138b63001e023c005802715b6003c0058011074a01e2047c00b01de0804005800f004e03bc5b0800b001e1e9403c802709620fa45b14079804e2d9a007c45300f2023c0078f5500160c043c682a316ed003e0078f5500f1003e048800f03ca0924539400f80f228bc2fa84530c0a003c3d2824902e62c045d79003221a1ab2007c08f0bea0bcc04884530c0a009c55f807f001e0392048c08f00f2106c29e408f80f2002c04780ef16de2a5c527920516d61e941248add09222da2047c0ef06021e3403c800b011e36745b5408f81de2dba03cc00b002303bc100400f857a3e6c88686ba8017023c00780c70016024414a80790021024614a809110a2092459d40918022181483986f9052a09245d787a502ea2c02005c0c7011e003c00881c70016024430e8bb08123023c0078011001641cc7ca8705094e0e8c06380ef012207f64198f908123004430290730df211543bc86fb157e0bcc13680908017023c00780c7038e0a54008800b011e003c06381c7052a004422a935b03fa01e414081c483fb277c5858bb10a1e17cc9848abe838f071c28990511e22268c17f8252838f004483986f90df6)))) (q (q (q (ReplayFast.packedGroup 6 0x364460380bf061e38c40288295008a03cc1528dd3256e02ec1ad80c1042a37c404f8559021e3462060d08713ad02ee09581fb10ee0ad204dc045029632ec0a88e7701b2118415f8e7880e71184739405180a2052c03940519b220c3c718805100e70ea4023ccbb008a0b9c8dd804700e638c418782971b22053402280011f124adc11d407385ce011402391bb000207ec0dd807304764adc06a80810e1e4b8c2c9809b1f31011e12e82ab193a3d84a3a80f4808b01d40a48c07043a04d41738bfb1b22011c0cb8e7909be01d406080451ce604bc27484fb1cee39bc1d78d2b06d6197435a8427126611740ff8e66808f01d40a48c07018200a409a82e717f636440228e73025e3c746ac80cd1cde074463680bb0cae194c32e86550cbe1ad40ab83e3008e057c08c81cf1976483c68c415f83d2458c73d415786d6074403a80c1005245241338263084604640e7906f075e10520a4c13505ce2fec6c880451ce6057c65d816708c239da09ac3c31c61045e375940c821b360c308410586ca0a8c0d582488207275c8fc810281f717541bc9436809b04141f34045981601140fb8116808b04341838c0b090617f4022810d0616088c0268165029a0b7a026c43703ae08bc88c85030bba13e40c6807503523af402687851a7233946f0836d01f5045e2418436821b302c27c8e7881f7075407d8272820b1ebc1d883ab17a503c606d80f0800b37e46438d39199e3af46c68eaf1d42077c086800481ef000404882eb069503c606c80cd06ed038600094b6815f05940114099807e38f403a83131b6606540cb80092529021601f8eb880e703dc0154059829601ca026d41f09ee13e46d340499e0a09e201ec23906e63ae201dc03b000217b401e913d0f0e512c02489cd1346277c9a1802b02b22c12024c001007a1e1c87b85ed28960124026803f133d0136000803d007643dc2f680492896013409b81471dc600fc4c6404d80922c1401d4049800200ec01e913d0f0e0f3c2f6944b1332272411880370666012492c81a100e2428a024c4db109a467c09b8ee3130d00f63aa8641223a00f40c984b3221226e201ec001223a00ec4e6802b0f721d4c38889b9007a26b402484e9009a103427b84fb00b212dc4d183970876277c2be85a30b8a17040f482710a6e0264042803502aa127a042c0850792423c368818f1dda0dbc1b18e9a813307c49214059939a13ec27b84e9137236cc02c8035010a3b9c83782210bfe01de18983b900e90166090815506860fcc773404d809213a401d911d137200f44d6800100561d447ec804d037e11d47a189da809b26b44dc8197032a05840a784f9006a0d4c02684b7160a268a026cead1dce3a7c21083e51909012601d911d097e3ae425b9023134500f680f803b80760ffc01e874b1d8a18ac4df403d807617b401c80010f0e512c4cb82a7138100ee0008ed50bda12b401d8f13132100ee0488ed500021f241fb8966807300e44e68ed5137500e60c9800100f200e43ca879107fe1d0483f8db9227a11fc23e86410e961d5c2768ec50d823e0418b831903ce50fa01cc001081e1d740c9913d1f8e1d2c7ca8ecd0abe3c3c4dc40318192103c38384ed06d600c433a85ed227a40946cf875108461b8c36d85e70c9649cc01d818880631bfc3ab84a880470004015401587ee000601c801500620b9c84f82f705ea0bb400083a30142042403c84d71d7234e40a8815b02ae067460c8ccf021e43d4070910701e10056018909f026e0bb417b801507d2474c4d1401580020bb417b80150b12008c4dd84b508f5008e2578f30802b265c89f899880030b9c018803900460bd4000804d037202bc6d990870622427c025807480030b9c02480a1032e05dc1068a7f021205440a5814d020a34dc6668225182e005401e810d00ea0d6c06080011256076c6fb404981ea05dc64e820d0c4e29fa01cc2ed05ea0bdc4ad8ed512cd008e17682f505ee008c256895a8047008c17380310946045c84f80a100720adc154814b0a1205240fa88ec80730b140a48509032e012401c402380620b9c03b909f026e0834050803f0c1a183c25182f700460aac15782c5022e052409a814d0132016209ac1a502f645841ec818d086e500c19481f924ca0cd412a81c5013a14743868671030d008e01882e700ee028401f8023022e0b1484f814b029217ec020402380620b9c84f8153029604fc0a180a10212083425182ed05ee0aa408b802303ea24c2011c3a3055205248b083d903f2085c0de868d238213743a4802316063cac0b892d906b6273c4c488e519ba3bb203bc2e7006202842518177026a06e403b932a837304fc95440778ade0bb403b81b9022e0f1c26e40778062084c10880250ae615bc25182ed00ee045c21e8099088d045e176811680ef005426e89dd085a01da0bbc197032a427c9958143027e3c84082856f0422009400a81bd0a8e0cc42924135807e09ec01884a305ce427c1858177211a14249c5813487af063c07e818485db00c41739370815f31946d9403185ee0bb44c88031131a15f42f680af1306437425b820101224e9418381011a3100c61768031226102be17682f713223b541eb403185da0bdc0578987007e0bb417b89911daa26140578987097e17b4153897f1ede00c44c040af85da0bdc4c885ed096602ba212c1470471) (ReplayFast.packedGroup 6 0xd4037901f015a13d41fc80d109f213ec090816125360c1c04d406f815a13d427c806f048a091c94d80ce848f058401a424580de02b427a84f90489026e6a091471186026c2a94245a95a399c739845d1ced01be0378069015a13e480f837d0bfe41bca0a82c9193652b46a040d1a5a65052056c0ad25363812056c0ad203e0ce400d938f003e053c8598c4e815b0ce400d84bf203e091405680d10a11091669d84bf0672007c5f6850684834484619422588ee06d2053c0a7034209e2111c2590fed066e77d8401044a452a0bcc195001202aa0acc0ff0129055600085e8821f135c65840e389ae0dcc11c8d4881bf136c65840c395f22abc02ad31f139900b6061802d02f2141c24a830719ae0b6402a402d805a037c69d8eb907de12641b940df805a335c06cc425060d033e1d4802a805b17ec1c980cf079600b2067ccd7214a025a061c30702b635640af85fb19ae42942128096808f08e41b98cda8047069401b8b9e800b0d741368075011e060c38f810f000a3f0c0a18023214a05640aa814f1b22301c65389d71cf2064401480cf04c650c413091f124da038c6f88a9b1ba6266c0cd91748047043c1ae826d00ea00140c18fc3026e1c7c011802b05e6011c1298249048a245c7528242800b023c10681830e3e0b941208247204e03642ff810918663f748c284f90186120c111839b06ae001206cc18301be036412d41f1a50e0c1207dc147098621347d781f0809f03ec02740f181e2013a042c085009d026604c804e861b0f4c02742f787aa013a17ac407009d00462dd801080c3018402742eda096013a087c5bb021d019e033804e807f00fc027405780ae013a017c02f009d01062dd804081d303a402740ab8156013a0a2c145009d047608e804e80b7016c02741338266013a08fc11f009d05e62dd8178814f029c02742d18c02013a167cf7f009d0236046804e81eb03d402742cb87f6013a161c5c9009d0b06673804e857f2f0402742b59f26013a158c571009d0abe794804e85530ddc02742a790b2013a152d3c3009d0a5e2dd8808850f38fc027427f9ac2013a13ecefd009d09ee6dd804e84f3113402742778816013a13ac3e1009d09ce6fa804e80ff01fc02742638b762fc2130c5bb2599095647c804e846316ec387422f8b764ae2116cac9009d0896692804e84431ccc027421d8d9e013a01bc037009d0026004804e842f341c027421584fe013a109cfa9009d0846153804e83ff4d9c02741f9a5da013a0fbcf27009d07c692c804e83db1cdc02741e9a426013a0f3c231009d077e41b804e83b71d6402741d78a8a013a0eac277009d07462e9804e839f174402741cd8b9e013a0e4c5c7009d06f62da804e837316cc02741b78b26013a0d4c58f009d06862a5804e830716ec75f417b886a013a0bbc42f009d057e215804e82b710c402741578886013a0a9c275009d053621c804e8293176c02741418baa013a09fc5dd009d04d650a81ab13c904ae196830505e20c0c2ba8368823317bc7c5411799f6352c0c18c50821f08bc28b4067807e019a07ac5b308f103760008e8281ab3c2c1e640a185f6028205fc3a1064d022e7cb808a811b0374796407f8b2637f2027c07f032602fc00084b30bda18543ab86c1011a0c5c15d87550c820c642758475005617fc06a8db302c205946668035182e0c1c17d886f009e377a06ac0bf00fe00040c9808d005605a46da8fd7060d023605f807f096600040c9802b1b2205a473b4031896617b400086150eaa19040c984eb08fe13b43ab86c106320c5c0f3803080ff023403f80bf0bda3b5405f8f9f0eba18ec84a89c0811b03d403f80d5017e17b494d82e7011a162c94e40f580fe03d405f85ed1dba1d7431d90fe81eb01fc05f808d01e73a4476e40ef9d3a00ea075c13703d9023601d80be80ff2ddc05f80eb172a17b40009037168a03bc03f859714e64c6c58584ad01aa132401d858b0bbe43245ae87530a3e4bbc3438a1912a202347ad40ef817e03ac5ca931b002a2c2a075c0d501d6463c0758b7701aa02fc2f68a7325360b9c01d858b0c261d4435190ef03a903ae5db8b0b03aa02fc2888b7708a217b4984803a81ab03bc05f80eb166203549c640eb81d603cc5bf8aab017e000401582fb14c61dac5d440f3817e4d748dc8a6305ce43143a58ec51f3e2ea2077caf516d602fc8e58aaa81d702fc2568b7f096e2cc41cb84a30f7a2bd44e4939301ab1d2c7628edd175102fe16782b11dba1d7c06a80bf050d035607982d101de0b0476e875f1fb216bc06a810108a211cc07580f504fa4df4995822d213e15bc108842909923ed497783c7027e107a07ac4d1022e0c2c68b40f385a23b743af8fd91f0e0cda077c0ef050e150405fcfd9017d03be16880d50ed2427c13e813711b20cdc2288e8105863b747aa875f0ec608b47ec867308520a0a075c2d105860d2413040d585a20c34060d0ef0d46150205fc1d505a23e1c19b80c1017e0b0a060c1d505960b4408082b1036609f42688117060e345a05fcfd9110e098205dd1c1064a0f6a005c00b0391027e09688348137422c7354051829e00ac023c04505ce014404d8d91061e38c404f815b02a6011c05d939101d60abc93b81b713ad02ee0fd8141210e07344eb409f85ce026c04f817b008e364400081931cf213a4077409f8136)) (q (ReplayFast.packedGroup 6 0x160413680150912000c2d0881305f2407c19e947d2406004c209841903d63724208818f0c9a1c0425c8015097e39f200bc001000617b42f44015800600540148d9d002d00a6079831e802f000c76a8003002a005c0c8818f03261684005947d1e1e1d843888f4f06da10343b286c10eba3dac3698687000e160413683230642114c0148315080606bc24992d10c8e04ec09c817f0a2a0fac95f82050c6a0d141954029800600540c982f9031a002c13682e707520c3c0148307058a01d411780ce8053064c17c84c9031a46049c8818d060e04840c093ff03b9005e001800b0b423c3c3b087111e9e1d9436087630ce609b418c800108a6005c01a8029017a062407b8101065500d600185a11e1e1d94360800b04da0c6400087610e223d3c3b186730ebe3f6407b911b065500a62d08f0f0eca1b0413683190636000419083230b021d8438881af28fa3d3c1b687630ce64ca496886d70222197c0c281890276046c05240178006168478787630c821294884832a802b168400a803b053e0a740e38d9d276e04f42298f0f210a236424984570ec21d743b1930d0aae0e4438887d90ce60a4414986370cc61b6c00b827104ce0c440528186802f004c2b293290322105a00ac5a104da160474e94c71f921ddc1d282eb040e1adc3978029276e465418c83151e9e0d9c03d818f03220a62005c03b02e5000e00181190002002c015803b05f644ac3ab86c1002a1e4c57c401580060464000800b005600ec17d85ed022a030a005c0030232005400180010afa00d430d800b007609b426f80750306005c07083fe802f132400b403580161324001803b04da12b403a83ff0306005e1cb9243000244ac3a98711203e005c56c81ef15c611443a586710ea23f6413680750bda156c0c68d45026e0a24541401784da01d42f691b50ab604dc0c68d448017000c00384b70232000c01d8007002a002c01a84bf203e00042be861b0ea61c449fc8ad9236a04dc056400b800600042cd83fe80070464001840d018a02cc02082a304da01d400b8063231e0ffc06a909f217a002c025401782320a8c1368075018a000c20680b30992142400b82fb231e05c407f82310e92137200bc0b30006103406284c907460a8c13680750306010426f82d5070a005c1ff8397203e490c6a2907b060e040a00bc20708a604f400b40b3816604640c582fb02b1062e17e818d05aa471415140c58166039c08c82ff0326000c20d80071b220c1c9ae819c816701d413682a28007000c17f81190166001c03187690a7a0ffa059c00305fe0464059935d213e0ffc09b84a5269e3e42059c00305fe0bf416a828b04ae0a8a00bc0b31db6100c35740038316001c08c8017018a4e9488c90bd00060f7402040c59a5a346469c8429018a0c1a0c5c2db02320e8c2bf8063231e0ffc06a87210df61bfc3888675268e0b7410680a114fe0bf40848017026e3bbc69b818d0015055698d8af882330464002803a8233001415140e18e963e543a98001204a100c766406380c60384003841b09be04640c98ea7052e36b208cc47705b5038603184df0546027613691691e0a3ecc03a406385fe001c16d82d500c60a041c58ad30dfe3f4c04e406380c61abc0704063800e407c15c82db0da6018c1a482d281c30b5404ec2fd20060a8a003c0070566001c54780e1013a001c4d1818b148a046403940e181c20804000815507ee001c00289a282ab001c0aa82d10317038400a820082ab001c59a818b0eae1b04595800103260c643f8803081c3154c00385ed08a21554547409d8aa6001c0708b34800f02740aa8007007606cc0d689fe813b02740d9c0070002219a04ec007013a055454382a1147a4cfc76a8b2082ab154c0aa8007095a0554068800682ab07840aa803f036507860aa80728367001c3478996835b000429686430d16162c2d78f8104be080c94c8f650c7e3e0c3ae8229246e18ec32b885d0cf647d20c5c0012279055600380f38bda055204ec09d012208040798006813b0804128800783c2086c003862d0401001e76e87611e7a027400382ef031608ac99f909f0e76087a0c5c21b1ed207f204ec00705de086c10781e105e6379a003c21b0aa6092c787875f0d4643bc1078007046a027410f918f040206b41458747048902760d9838d048e0802003c24b1e1e1d7c35190ef041e1d8c3398fd90eba04041f1901f043e11540d98fad08e608041a08247213e159c1c3856307220e3c09b8eef07ae1cf40c58191013a001c0ad82a4800f0d841a781e508be4aec146828f0c6e18cc00386630c721b1c05282651dae0d32125c55f0b5a08d480f821f0366080476e82478ebe1d743518f6b21de46cca0d820e848b1d74772821b03c2400c84f8200835b000417581e08347000412482f3054503b60db83bd0aed02a62fb813e804b0c2c125824d015203b40d18024833f0ac425041618bfe0ab40eb8f170585052e0908c3c81cf48e404a40d18002067a067c1030081021627c8084813706b40814073897e01cc8c7809a815b36cc6148d6702fa19fc0738d36813700fc73e407380e612fc056901f011e051c3df80ab007e13e427b8c29188604fa039c5f7006a12fc28681d1097e00bc04c406fa8e23f0c6144035806a051c05684f909ea00d40a583071cee01cc65d4035815a13e427a806f01a2) (ReplayFast.packedGroup 6 0x488a026c01d03b642f407190b7217a30ca00ec05d22d20134890801c809b01340ff405da03e1214241800d04f20c2200ec05d217a45a478280e3073a0a9c152809f06ea0d5400e92e50112026c183405da17a056c0af81cf050e45a4071839d011a31fa02cc273027e056c243404d8006076c8b484d700b20172024c3d90091006602691690006006400381db00b2017426b81ec80bb0e4c001815f036e06e426182c10e620954a2092d880b3057c0dc82b4803301346059169000617ec1d180190352079c01b837b18264bdc3c18487024e016402e823906e6135c5f58cda80bb17ec0269169000600640d480370746079c609878300b20dec243812718160c1c02e82cb11a20e649aa84b107be346408082f080bb48846098003037217ec679827727020a1c4764059800606e415b88b30aed00661d1804d08ea4d3402e832f00c201640a3839d0032128c24f401988ea01741d1934d065e016400c8c0b116900660a3847505e205d4228883120d206ac29b8303267e006202ec36900ba0d92030c04d181617ec23a806100c60be45c682d480c70cbc7468063060e361a031c19305fe0bc480a8451060620c40d283f080c312c417c84750a1e17c417884510dde0c1202cc23906e6135c745404d800611d4108901f043a001c006804d07fe0c740e38113063e114417582070a1e17c47838346809b3d140e29283020d012e05385fe8093230c003402981b600a2023c373036e0e540eb827e806700a4001800d0016004c0cc806d1e3a48e457d8f53000617fc0e6803302d251ea019c003037a0ad4019800701060cfc5f140338006085c91280608053000c006800b00263c7401481d10bfd00a6001800d0016004c78e85ff0016000c00680131e3a0664091806d0a5617ac0148033025202840eb81c923324a3c73c8079008e086403f8087044e02e2023c0790006053c16b81170776097c03083a6806701f40a78d328053000c00ac3bd05ee39e2009c19702f1002e0068003001602ac01781bf07720514298400b89ae013400a8121000600340248047008a1bac085801320de042484f82df03a6008400f82d705ee01b403581bb064a00dc19d800b009607cc03c8383189209ac095858b08be0372005c003094600a40198a910015013600184d7001a011c02281b71f2e047402681bd0291013618580e48097025c6d7804b083a052c618404784720dcc04b804700970b6473a404786e608e4023841d02424bea024c4d711cd01160db81df0a3e449c157404180020edc1798224805303b40e485fe802b00346518dab00b2244c00a846303b100560018ca3001a32c416c809704720f0417b40139fea1bac3cc400d8006004c006918518160844099821d09f2001c020934d17c5003600a8013000600a48fc8045042200fc099815b043a001c9aa934d0cfe0032022c4d703fe10941b98e748053005400190bd165e135c01f813317cd00660018a7f05f6012402b827c802f16347b240158026000c00a801702b605dc0bd815f0032496c85e8487077e04b416c8081011100660098003002e057c0bd817702b6005400c848706e604b40938c2519b500660098003002e056c0af8238802f0054001801303720ad400b81ff01ea001c00c8029008208e45f14041837219fc1cf82a8805306e40cd40198266142200bc003002606e415a801505ea135c108803f0266001c9a6801702d61f4c026840502fa0b64049401783720ad49a6867f002e050c97280a8802f001c4968bed0242006442980a8802b005427c8c0a802b000c00980f122ce04cc04240138006005426e80171e0a302c00991f9024e10843cc401789ba00fc0998e74802b000c00a803f0266137475c4015a17a000c26a8c0b1e0a34fc0238ca3036e02c4127824d0115004e5979079021d004600181d7006e06a40dc82ed01f20ad2005ca670606293c0688a56800b068424180aa80070044001800501223d443b186730eba3dac3af8fd9002e002c009909f267e04dc0e38d9d08a6236467b800702ea06c421482830369004e001800501223d443af86a3002e08ec87781b48023005c0084005800609b400a80050b4251f429b8f0f0ec21c447a7840d00ea17fc02081fb0129001613680170016004403a80130306039c1738109000a4cfc0b884d71a75005600580130006168400b809d1e1e1d7c7ec847500160b9c179929b002a08f41298fad0485005604e90bd090a002c94d80030b423c3c3b087111e9e1034136807502e2056407f8d3b046213a426e806f0e92069c1d7800680270fdc002400b8006168400580ef0006168400a8013203e3c3c3b286c10eba3b943b087110d0e1d7c25f800b060e00a4022928706a202d2022cfd9012206d40d88887026100a62d0860305ce0ea417580f706e208dc1da828b08a21db468a8bbd0e71004e1838013008601140c980e71b21004e001808f052a002c2d0802903261684787875f0eca3f64360879300263e1c0da402983e205d2009c5a11e1e1d94360875f1fb20c6418b827104de09b414f829d02ea06d423b84511e0611bc779835f1e6d002e005826d0052004c02180750326039c01ac3071b21004e00b802905ce002c2c0826d002a000c2d0901f097e0f4419e8f0f08a2004c3af87631fb219cc07b830722360a240c680ea8053005c19083230016))) (q (q (ReplayFast.packedGroup 6 0x4fbc0d480210eae1b041068147037200040c9802b02d20b9400e831700320aec025400f802e002c00a8023001e009c001800f002a002c00f80070b12005c0118147215e3ebc24e80ad05ce0afc0c68afb02ca06a43a6811f081a0122013c3091ced003e00a800f028e005c00580231cf9003e0018015073a007c00b800b004612740078177019602b49228342801f0054007801f002e002c01180ad015e0122007c0151d0e000c00a801f004e075400780290352005c19f934d00da0664273402980060e740dc93f723fe391c038400f8006009c0a98015028e0e7400f80170016008c0bb81cf050e31fc19f8037001e47e406b9354804f009c0018177002a007c0dc81e9067d009e0018015003e009c19480170016008c0dc813f029214dc89d81a900ea305c9e2891f1bbd009e00180811df6088200fc0030372130c00f4023800606e425184b5000e007e0fb81db04aa07e410a823f041651040388e86802b000c00b800b000200540c9801f0a5a1b0418c825d03b6001c25a90db1ee5007e005801707fe000c018400b8006002c00a801f09ae07fa00fc00b09ae00f200ac4d90029002e0128003002e002c0c9801b0ed2008c6c8801d003e36b2011c0170016006c011802710ae42ba013c14702d2126a011c0170326002c00fc3b700821e2c1d6401b802e064c0118c0b060e39e400f840907ea033466c8f1d02c605a400d4023802e064c01a401f80a2364200cc06b001e01b400b801900460ecc0038029004e007c2738db300ee38f200fc06b001e006400b806d0046001c01483b3004e007c19f8065078a05b40b7815d005a096410681c103262012016c00302c252b402f401f812e00b400f802a805b083421282e2804f002c000818d0b12005c015874d081a005c0b4814f004e126c26b4023800606dc28f815f03b60e4c6be801f23fe30d401180bb06b2059c82c40298bf20066001806b002e084c2ff877f058e04bc0928019027e139c34d839904822a5200cc003024a04bc10983b300ca01b400b8019012e088c1738e450196031a00cc0030426023c8708425005a032c619400f800606e401b81e703ae0ad42ff88f1061a02da005c003001606a401b81e703ae00a4007814103d20de407c827903ea00cc02792d3003202dc16385fe8067000c02d400f8006002c0f380371e3600a477d82db0546001c2c682d30a220bf42ce81bd03720b7400782b90406072c38d838906922efc2b440298006002c0eb82130422009626d8014801700a41b282a30a1e0bf416d85f108a24c2416a876905aa000c00682fb00ae002c84f801302a2135c012402985b6068c1b282490be60bf4082914103c61a4a011c393007230d2010c5ed0219007e000838480370aac04740158036008c0a88015189e008c00d816902c605440b38e7918861cac2d24015802a006c00b801f11ce000c68d8167027e08b413a81a106760084859401f802a006c001801f02a2346c13d84a10471007e00d8239002a005c34d80030bee47e40cf40158036000c00f80150bd5007e00f8003005205342958d3a8053006c11c801f0052328c06c80de8053402429984a0803f3f9400f906f0bfe4724298401fa30a008a00dc017003635bc722837f0a56482469d401b803e000c00b801b1fca04fc2fb80268037006c01280291c09009600b8027001a381200dc0a300364e3c019401f804a028c00d801f1076042c019ce79216e313a012c0031d72019c0198e048047239c00bc043008a005c5578a1d1f3e1d7431d85350075005e02280010086005c5338b6f0bde43bc3508695004600ea00bc0450002010c00182a11dba1d7431d885d14c206a400b82511455005e02280430006009400b820d008e4c0c2d68a46808b010c17f82f1060a030418140438006009400b933f008a0bfc18282f900863b72022c003004a005c99f85ed008a013402a8af8809b00040018025002e4cfc1f6929d0b16261a022c0010006009400b933f14f62abc7cf8cf90eba04dc31d90a300a5008e15e828500061c94011914080871d74772900302e9005e0218017008a00045d285af0076162c6774043941e005e02280010086000c00b8a130c561d7431d804d053603ec029c03b000e12dc83a404d802e01145098ea31295005e02280010086000c02680fb0076001c2c587870ed217b43a980dd20421a1c53394b90046005a026c5ab008a00040238b6f15f20824557404780a600ea022c2ff05c20c0431587611e7a05d47b483048087000c01240399df650e2012c4d7004a0034005803912060bfc5c188ff16de00ec000804314ce17bc81b800705fe177c0228b528087000417d80a100ae08dc7278d0b1caa3f7470380c906d603f413485df203900e601c80431376000474a40439daa00e6012800b09ae0cb4178845500720bec05080570332034c7ee8069019a0aa417485e50946011a01cc30305e248e418282c92232040415e8d02804b009417f8155170500960128ed515ca3e7c3ae82cd00710096196830105f2169c0218628803b06e400e81e903b64d3413990bd009a01648b48487025a017418381470ed2070c03083fd017e0092030d0bd19ad017600e804d00b217ec26b853080b3407c242815b001a44d4074404d837200740f481db269a001c85e804d203e12140ad8133001a0164167892d17d6) (ReplayFast.packedGroup 2 0x6fc01780ab0016056c1c084e90a61002e0008003042206fc01780ab0132056c1c04007842201ca000c025003600540058017004600040038011223a0082003c769003e001c0118011007608cc09a944d142900060018015002e002c011839d27de06a4010874b1d8a3e7c0018015001e005c0058023073a)) (q (ReplayFast.packedGroup 1 0x1c0008003001600fc0028009001a17ec099809904f2009a004c003000202ac00781570011003e0008003002606fa005c001090a000c00081950422) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28325 : (runProg 6 (evenMask 217) (s28325,get4 s28325 0) p28325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h96 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28325 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4288,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5253 u115 115),Z1023,Z1023⟩,⟨Z2024,(R Z6845 u47 47),Z2024,Z2024⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7642 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4489,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1233 u96 96),(R Z5429 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2267 u60 60),(R (R Z7030 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z512 15),(R Z4670 u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u78 Z1545 78),(R Z5576 u127 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2495,Z7243,Z2495,Z2495⟩,Z3746⟩,⟨⟨(R u15 Z710 15),(R Z5104 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1863 68),Z5821,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z7449,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5323 u91 91),Z1095,Z1095⟩,⟨Z2052,(R (R Z6900 u64 64) u128 128),Z2052,Z2052⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z7687 u64 64) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4520 u107 107),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1311,(R Z5482 u91 91),Z1311,Z1311⟩,⟨(R (R Z2347 u105 105) u125 125),Z7078,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3574,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z574 68),(R Z4696 u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z7271 u64 64) u128 128),Z2602,Z2602⟩,Z3797⟩,⟨⟨(R u65 Z843 65),(R Z5136 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R Z5843 u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4362 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1160,Z5359,Z1160,Z1160⟩,⟨Z2073,Z6942,Z2073,Z2073⟩,⟨Z3337,(R (R Z7738 u31 31) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z346 4),(R Z4592 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1406 32),(R (R Z5508 u91 91) u127 127),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2382,Z7154,Z2382,Z2382⟩,Z3619⟩,⟨⟨(R u78 Z632 78),(R Z4730 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,(R (R Z5701 u115 115) u127 127),Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z7303,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3841⟩,⟨⟨(R Z915 u86 86),(R Z5168 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1955,Z6453,Z1955,Z1955⟩,⟨(R Z2880 u64 64),Z7508,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4406,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,Z5397,Z1186,Z1186⟩,⟨(R u42 Z2149 42),(R (R Z7000 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3384,(R (R Z7768 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4633,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u125 125),(R Z5557 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2465,Z7194,Z2465,Z2465⟩,Z3707⟩,⟨⟨(R u78 Z690 78),(R (R Z5083 u86 86) u115 115),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1827 4),(R Z5789 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z7389 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3884⟩,⟨⟨(R u4 Z982 4),(R (R Z5192 u86 86) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z6784 u31 31),Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4297,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z5285,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2028,(R Z6860 u47 47),Z2028,Z2028⟩,⟨Z3158,(R (R Z7651 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z213 65),(R Z4496 u115 115),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1244 57),(R Z5448 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R (R Z7036 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3533,(R (R Z7811 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4674 u115 115),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5582,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2504 u128 128),Z7253,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3762⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5109 u86 86),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u53 Z1874 53),Z5826,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z7455 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4328 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5332,Z1100,Z1100⟩,⟨Z2058,Z6911,Z2058,Z2058⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R Z7696 u64 64) u128 128),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z323,Z4532,Z323,Z323⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5488 u91 91),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2351,Z7108,Z2351,Z2351⟩,⟨Z3589,(R Z7837 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z583 68),(R Z4704 u115 115),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨(R Z2609 u113 113),Z7279,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3805⟩,⟨⟨Z879,(R Z5144 u86 86),Z879,Z879⟩,⟨Z1931,(R Z5849 u127 127),Z1931,Z1931⟩,⟨(R u53 Z2818 53),Z7479,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4376,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,Z5369,Z1165,Z1165⟩,⟨Z2079,(R Z6968 u47 47),Z2079,Z2079⟩,⟨Z3352,(R (R Z7747 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z353 4),(R Z4613 u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5527 u115 115),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u78 Z2389 78),(R (R Z7166 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3671⟩,⟨⟨(R Z651 u79 79),(R Z5061 u86 86),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1782,(R Z5723 u107 107),Z1782,Z1782⟩,⟨(R u124 Z2707 124),Z7339,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3868⟩,⟨⟨Z930,(R Z5174 u86 86),Z930,Z930⟩,⟨Z1963,(R (R Z6730 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2892,Z7514,Z2892,Z2892⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4415,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1193 32),Z5404,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u42 Z2161 42),(R Z7005 u31 31),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3415,(R (R Z7779 u31 31) u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),Z4643,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1501 32),(R Z5561 u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7198,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3715⟩,⟨⟨(R u78 Z694 78),(R (R Z5088 u86 86) u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1834 4),(R Z5796 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3966⟩,⟨⟨(R u4 Z989 4),(R Z5218 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2002 u47 47),(R (R Z6792 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R Z7577 u64 64) u128 128),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4306,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),Z5296,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,(R (R Z6873 u64 64) u128 128),Z2033,Z2033⟩,⟨(R Z3179 u64 64),(R (R (R Z7659 u31 31) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4505,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5457 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2320,Z7048,Z2320,Z2320⟩,⟨Z3550,(R (R Z7817 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z554 4),Z4685,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1620 32),Z5661,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7259 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3778⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5114 u86 86) u127 127),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u53 Z1891 53),(R (R Z5831 u115 115) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2781 117),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4157 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4346 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1130,Z5336,Z1130,Z1130⟩,⟨Z2064,(R Z6923 u31 31),Z2064,Z2064⟩,⟨(R (R (R Z3237 u31 31) u47 47) u59 59),(R (R (R Z7704 u31 31) u64 64) u128 128),(R (R (R Z3237 u31 31) u47 47) u59 59),(R (R (R Z3237 u31 31) u47 47) u59 59)⟩⟩,⟨⟨(R Z332 u79 79),Z4540,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1349,(R (R Z5494 u91 91) u115 115),Z1349,Z1349⟩,⟨(R u42 Z2359 42),Z7129,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3595,(R (R Z7842 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z590 68),Z4713,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1741,Z5689,Z1741,Z1741⟩,⟨(R Z2634 u59 59),(R (R Z7286 u64 64) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3827⟩,⟨⟨Z889,(R (R Z5158 u86 86) u107 107),Z889,Z889⟩,⟨Z1942,(R Z5859 u127 127),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7484,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4392,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R Z5386 u107 107),Z1176,Z1176⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6979 u47 47),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3359,(R (R Z7758 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4618 u107 107) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1471 u31 31),Z5535,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2429,(R Z7179 u31 31),Z2429,Z2429⟩,Z3679⟩,⟨⟨(R u78 Z682 78),(R (R Z5072 u86 86) u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1813 u107 107),Z5736,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2721 53),(R Z7350 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3876⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5179 u86 86),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1967,Z6756,Z1967,Z1967⟩,⟨Z2901,(R (R Z7530 u64 64) u128 128),Z2901,Z2901⟩,Z4228⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4419 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1202 32),Z5413,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2213 u59 59),(R Z7013 u47 47),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3460,(R (R Z7788 u31 31) u47 47),Z3460,Z3460⟩⟩,⟨⟨(R Z461 u14 14),Z4650,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1509,Z5566,Z1509,Z1509⟩,⟨Z2481,Z7211,Z2481,Z2481⟩,Z3727⟩,⟨⟨(R u78 Z699 78),(R (R Z5094 u86 86) u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1848 68),(R Z5805 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7430,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4125 u86 86)⟩,⟨⟨(R u68 Z1004 68),Z5227,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z6819,Z2008,Z2008⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4310 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,(R Z5309 u127 127),Z1087,Z1087⟩,⟨Z2040,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2040,Z2040⟩,⟨Z3183,(R (R Z7681 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z269 78),(R Z4509 u127 127),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,(R (R Z5475 u91 91) u107 107),Z1302,Z1302⟩,⟨(R (R Z2342 u105 105) u125 125),Z7074,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3568,(R Z7824 u47 47),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z561 4),(R Z4690 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5675 u107 107) u115 115),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2582,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2582,Z2582⟩,Z3786⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5131 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u117 Z1907 117),(R Z5838 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z7465 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4161 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4354 u91 91),Z88,Z88⟩,⟨(R Z1154 u31 31),(R Z5354 u107 107),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2068,(R (R Z6931 u64 64) u128 128),Z2068,Z2068⟩,⟨Z3327,(R (R Z7726 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z339 4),(R Z4549 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z5499 u91 91) u115 115),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R Z2372 u14 14),(R (R Z7142 u31 31) u47 47),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3615,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z612 15),(R Z4718 u127 127),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2667,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2667,Z2667⟩,Z3835⟩,⟨⟨Z905,(R (R (R Z5164 u86 86) u107 107) u127 127),Z905,Z905⟩,⟨Z1950,(R (R Z5868 u115 115) u127 127),Z1950,Z1950⟩,⟨(R (R Z2857 u115 115) u127 127),Z7502,(R (R Z2857 u115 115) u127 127),(R (R Z2857 u115 115) u127 127)⟩,(R (R Z4187 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4398,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,Z5391,Z1180,Z1180⟩,⟨(R u42 Z2143 42),(R (R Z6991 u64 64) u128 128),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3376,(R Z7763 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z377 68),Z4626,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1476,(R Z5541 u127 127),Z1476,Z1476⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7185 u47 47),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3690⟩,⟨⟨(R u78 Z686 78),(R (R Z5079 u86 86) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5745 u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u53 Z2725 53),(R (R Z7367 u31 31) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3880⟩,⟨⟨(R u4 Z973 4),(R (R Z5185 u86 86) u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,Z6775,Z1972,Z1972⟩,⟨Z2908,(R (R Z7551 u64 64) u128 128),Z2908,Z2908⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4482,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5422 u91 91) u107 107),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u42 Z2244 42),Z7023,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3489,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z493,Z4660,Z493,Z493⟩,⟨Z1518,(R Z5571 u127 127),Z1518,Z1518⟩,⟨Z2487,Z7234,Z2487,Z2487⟩,Z3737⟩,⟨⟨(R u78 Z703 78),(R (R Z5098 u86 86) u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1857 68),(R (R Z5816 u107 107) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z7439,Z2753,Z2753⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u68 Z1012 68),Z5233,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R (R Z6828 u64 64) u128 128),Z2014,Z2014⟩,⟨(R u124 (R u123 Z3087 123) 124),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4290,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z5256,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2025,(R (R Z6847 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7643 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4490,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5430 u91 91) u127 127),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u124 Z2285 124),(R Z7031 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3527,(R (R Z7802 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z517,(R Z4671 u127 127),Z517,Z517⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5577 u115 115),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2498,(R Z7245 u47 47),Z2498,Z2498⟩,Z3756⟩,⟨⟨(R u15 Z716 15),(R (R Z5106 u86 86) u107 107),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1864 68),(R Z5822 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z7450 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4141 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R Z5325 u91 91),Z1097,Z1097⟩,⟨Z2053,Z6902,Z2053,Z2053⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7688 u31 31),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z301 15),Z4524,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1313,(R Z5484 u91 91),Z1313,Z1313⟩,⟨Z2348,(R Z7079 u47 47),Z2348,Z2348⟩,⟨Z3575,(R (R Z7832 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z577 68),(R Z4701 u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7274,Z2605,Z2605⟩,Z3799⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5137 u86 86) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1924,(R Z5845 u115 115),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7475,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4169 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4363 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z5361,Z1161,Z1161⟩,⟨Z2076,(R Z6943 u47 47),Z2076,Z2076⟩,⟨Z3339,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z347 4),(R Z4596 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1418 u60 60),Z5521,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2383 78),(R Z7155 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3620⟩,⟨⟨(R u78 Z633 78),(R Z4732 u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1773,Z5703,Z1773,Z1773⟩,⟨(R Z2692 u60 60),(R Z7304 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3854⟩,⟨⟨(R Z916 u86 86),(R Z5170 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1957,(R (R Z6489 u64 64) u128 128),Z1957,Z1957⟩,⟨(R Z2881 u64 64),(R Z7509 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4408,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1187 32),Z5399,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u42 Z2151 42),(R Z7001 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3385,(R Z7772 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4636,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5558 u107 107) u127 127),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2467,Z7195,Z2467,Z2467⟩,Z3710⟩,⟨⟨(R u78 Z691 78),(R Z5084 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1828 4),(R Z5792 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z7392 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3885⟩,⟨⟨(R u4 Z984 4),Z5196,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z7567,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),Z5290,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2029,(R (R Z6862 u64 64) u128 128),Z2029,Z2029⟩,⟨Z3175,(R Z7652 u31 31),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z214 65),Z4497,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R Z5450 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2316 u47 47),Z7038,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3534,(R Z7812 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4676 u115 115),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R Z5583 u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R Z2505 u128 128),(R Z7254 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3763⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z5110 u86 86) u115 115),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u53 Z1879 53),(R Z5827 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z7456 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4153 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4338 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,Z5333,Z1101,Z1101⟩,⟨Z2059,Z6913,Z2059,Z2059⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z7699 u31 31),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4533 u115 115),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5490 u91 91),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u42 Z2353 42),Z7112,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3591,Z7838,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4705 u115 115) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u42 Z1720 42),(R Z5686 u127 127),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7280 u47 47),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3806⟩,⟨⟨Z882,(R Z5146 u86 86),Z882,Z882⟩,⟨Z1935,(R Z5852 u127 127),Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z7480 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4176 u86 86)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4380,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1169,Z5371,Z1169,Z1169⟩,⟨Z2080,(R (R Z6970 u64 64) u128 128),Z2080,Z2080⟩,⟨Z3353,(R (R Z7753 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z361 68),(R Z4614 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,Z5528,Z1447,Z1447⟩,⟨(R u78 Z2390 78),(R Z7167 u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3674⟩,⟨⟨(R u78 Z679 78),(R Z5066 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1787,Z5725,Z1787,Z1787⟩,⟨(R u124 Z2709 124),(R Z7340 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3873⟩,⟨⟨Z935,(R Z5176 u86 86),Z935,Z935⟩,⟨Z1964,Z6734,Z1964,Z1964⟩,⟨Z2895,(R (R Z7521 u64 64) u128 128),Z2895,Z2895⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4416,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1196 32),Z5406,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2198,(R (R Z7006 u31 31) u47 47),Z2198,Z2198⟩,⟨Z3417,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1502 32),Z5562,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7199 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3719⟩,⟨⟨(R u78 Z695 78),(R (R Z5090 u86 86) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1836 4),(R Z5798 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3970 u127 127)⟩,⟨⟨(R u4 Z990 4),Z5223,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),(R Z6803 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2951 57),Z7586,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4307,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z5297 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2036,(R (R Z6877 u64 64) u128 128),Z2036,Z2036⟩,⟨(R Z3180 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z253 u14 14),Z4506,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5458 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u47 47),(R Z7050 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3563,Z7819,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1623 32),(R Z5662 u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,(R Z7260 u31 31),Z2560,Z2560⟩,Z3780⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5127 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 Z1900 117),Z5833,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z7462,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4349 u91 91) u115 115),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,Z5338,Z1135,Z1135⟩,⟨Z2065,Z6924,Z2065,Z2065⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨(R Z333 u79 79),Z4545,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z5495 u91 91),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u42 Z2360 42),Z7132,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3596,(R Z7843 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z592 68),Z4714,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨(R Z2635 u59 59),(R Z7287 u47 47),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3829⟩,⟨⟨Z890,(R (R Z5159 u86 86) u107 107),Z890,Z890⟩,⟨Z1945,(R Z5862 u127 127),Z1945,Z1945⟩,⟨(R u117 Z2835 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4393,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1177,(R Z5388 u107 107),Z1177,Z1177⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3372,Z7759,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4620 u107 107) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,(R Z5537 u115 115),Z1472,Z1472⟩,⟨(R (R Z2448 u107 107) u127 127),Z7180,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3684⟩,⟨⟨(R u78 Z683 78),(R (R Z5073 u86 86) u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1814 u115 115),(R Z5737 u127 127),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2722 53),(R Z7359 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3877⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5181 u86 86),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1968,Z6758,Z1968,Z1968⟩,⟨Z2904,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2904,Z2904⟩,Z4230⟩⟩,⟨⟨⟨Z175,(R Z4420 u127 127),Z175,Z175⟩,⟨Z1205,(R Z5414 u127 127),Z1205,Z1205⟩,⟨(R (R Z2215 u47 47) u59 59),(R (R Z7015 u64 64) u128 128),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨Z3465,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z472 78),Z4652,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1511 32),(R Z5567 u115 115),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2482,Z7220,Z2482,Z2482⟩,Z3729⟩,⟨⟨(R u78 Z700 78),(R (R Z5095 u86 86) u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1851 68),(R (R Z5806 u107 107) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z7431 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u68 Z1006 68),Z5228,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z6823,Z2010,Z2010⟩,⟨(R u57 Z2955 57),(R (R Z7611 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4311 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5312 u127 127),Z1088,Z1088⟩,⟨Z2044,Z6886,Z2044,Z2044⟩,⟨(R Z3184 u64 64),(R Z7682 u47 47),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4510 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1303,(R (R Z5477 u91 91) u107 107),Z1303,Z1303⟩,⟨(R (R Z2344 u105 105) u125 125),Z7075,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3569,(R (R Z7826 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z563 4),(R Z4692 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5676 u107 107),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2584,Z7266,Z2584,Z2584⟩,Z3787⟩,⟨⟨(R u1 Z814 1),(R Z5132 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z5839,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2805 u86 86),(R (R Z7467 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4355 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1155 u31 31),Z5355,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2070,(R Z6937 u31 31),Z2070,Z2070⟩,⟨Z3331,(R Z7727 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z340 4),(R Z4551 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,(R (R Z5501 u91 91) u115 115),Z1394,Z1394⟩,⟨Z2376,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2376,Z2376⟩,⟨Z3616,(R (R Z7851 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z614 15),(R Z4719 u127 127),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1762 u106 106),(R Z5697 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,(R Z7298 u31 31),Z2669,Z2669⟩,Z3837⟩,⟨⟨(R Z911 u86 86),(R Z5165 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1951,(R Z5871 u127 127),Z1951,Z1951⟩,⟨Z2859,(R Z7503 u31 31),Z2859,Z2859⟩,(R (R Z4188 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4400,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,Z5393,Z1181,Z1181⟩,⟨(R u42 Z2145 42),(R Z6992 u31 31),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3378,Z7764,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z378 68),Z4628,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R Z5551 u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R Z7187 u64 64) u128 128),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3691⟩,⟨⟨(R u78 Z687 78),(R Z5080 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3881⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5186 u86 86) u115 115) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z6781,Z1973,Z1973⟩,⟨(R Z2909 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4484,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5424 u91 91),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u42 Z2246 42),(R Z7024 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3491,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z499 15),Z4666,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u78 Z1532 78),(R Z5572 u115 115),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2489,(R Z7235 u47 47),Z2489,Z2489⟩,Z3738⟩,⟨⟨(R u78 Z704 78),(R (R Z5100 u86 86) u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1859 68),Z5817,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7441 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5234 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,Z6829,Z2018,Z2018⟩,⟨(R u124 (R u123 Z3088 123) 124),(R Z7634 u31 31),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩,Z4285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4293 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1030 53),(R Z5257 u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2026,(R Z6852 u31 31),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7644,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4491,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R (R Z5445 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2287 124),(R (R Z7033 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3530,(R Z7805 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4672 u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5579 u115 115),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R Z2501 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3758⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5107 u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1865,(R Z5823 u115 115),Z1865,Z1865⟩,⟨(R u53 Z2759 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4324 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R (R Z5326 u91 91) u127 127),Z1098,Z1098⟩,⟨Z2055,(R Z6908 u31 31),Z2055,Z2055⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7694 u47 47),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z304,Z4528,Z304,Z304⟩,⟨Z1328,(R Z5486 u91 91),Z1328,Z1328⟩,⟨(R u42 Z2349 42),Z7083,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3585,(R Z7834 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z580 68),(R Z4702 u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R Z5682 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7275 u47 47),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3801⟩,⟨⟨Z864,(R Z5141 u86 86),Z864,Z864⟩,⟨Z1928,(R (R Z5846 u115 115) u127 127),Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z7476 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4170 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4365 u91 91) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R Z5362 u127 127),Z1163,Z1163⟩,⟨Z2077,(R (R Z6945 u64 64) u128 128),Z2077,Z2077⟩,⟨Z3341,Z7743,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z351 4),(R Z4600 u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u124 Z1435 124),(R Z5523 u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2384 78),(R Z7160 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3645⟩,⟨⟨(R u78 Z634 78),(R (R Z5058 u86 86) u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1776,(R Z5704 u127 127),Z1776,Z1776⟩,⟨(R u124 Z2703 124),(R (R Z7306 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3861⟩,⟨⟨Z917,(R (R Z5171 u86 86) u127 127),Z917,Z917⟩,⟨Z1961,(R (R Z6491 u64 64) u128 128),Z1961,Z1961⟩,⟨(R Z2883 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4413,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1189,Z5401,Z1189,Z1189⟩,⟨(R u42 Z2154 42),(R Z7003 u31 31),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3412,(R (R Z7773 u31 31) u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),Z4641,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5559,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2469,Z7196,Z2469,Z2469⟩,Z3712⟩,⟨⟨(R u78 Z692 78),(R Z5086 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1831 4),(R Z5794 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z7393,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3886⟩,⟨⟨(R u4 Z986 4),(R Z5207 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,Z6787,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7574,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),(R Z5291 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R (R Z6868 u64 64) u128 128),Z2030,Z2030⟩,⟨Z3177,(R Z7654 u31 31),Z3177,Z3177⟩⟩,⟨⟨Z228,Z4498,Z228,Z228⟩,⟨(R u57 Z1250 57),(R Z5452 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2318 u47 47),(R Z7044 u31 31),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3540,(R (R Z7814 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z548 4),Z4678,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1617 32),(R Z5586 u127 127),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2506 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3775⟩,⟨⟨Z758,(R Z5111 u86 86),Z758,Z758⟩,⟨(R u53 Z1885 53),(R Z5828 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z7457 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4154 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4344 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,Z5334,Z1102,Z1102⟩,⟨Z2061,(R Z6914 u47 47),Z2061,Z2061⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),(R (R Z7702 u31 31) u47 47),(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4536 u115 115),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5492 u91 91),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u42 Z2354 42),(R (R Z7117 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3593,(R (R Z7839 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4706 u115 115) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u42 Z1726 42),Z5687,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7282 u64 64) u128 128),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3823⟩,⟨⟨Z885,(R (R Z5147 u86 86) u127 127),Z885,Z885⟩,⟨Z1937,(R Z5855 u115 115),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4385 u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z5372 u127 127),Z1172,Z1172⟩,⟨Z2081,(R Z6973 u31 31),Z2081,Z2081⟩,⟨Z3355,Z7755,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z365 68),(R Z4616 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1469 u31 31),Z5530,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2394 78),(R (R Z7169 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3675⟩,⟨⟨(R u78 Z680 78),(R Z5067 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1788,Z5730,Z1788,Z1788⟩,⟨(R u124 Z2710 124),(R (R Z7342 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3874⟩,⟨⟨Z938,(R (R Z5177 u86 86) u127 127),Z938,Z938⟩,⟨Z1965,(R Z6745 u47 47),Z1965,Z1965⟩,⟨Z2897,Z7527,Z2897,Z2897⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4417 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1197 32),(R Z5407 u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2210 u47 47) u59 59),(R (R (R Z7008 u31 31) u64 64) u128 128),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨Z3422,(R Z7783 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4645 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u32 Z1504 32),Z5564,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3721⟩,⟨⟨(R u78 Z697 78),(R (R Z5091 u86 86) u91 91),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1837 4),(R Z5800 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z7425 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4122 u86 86)⟩,⟨⟨(R u68 Z999 68),Z5224,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,(R (R Z6805 u64 64) u128 128),Z2005,Z2005⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7587 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4308,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5302 u127 127),Z1082,Z1082⟩,⟨Z2038,(R Z6878 u47 47),Z2038,Z2038⟩,⟨(R Z3181 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4507,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1288,(R Z5460 u91 91),Z1288,Z1288⟩,⟨Z2323,(R (R Z7052 u64 64) u128 128),Z2323,Z2323⟩,⟨Z3564,(R (R Z7822 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z557 4),Z4687,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5672 u107 107),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2576,(R Z7261 u31 31),Z2576,Z2576⟩,Z3782⟩,⟨⟨(R u78 Z797 78),(R (R Z5129 u86 86) u107 107),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1903 117),(R Z5834 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z7463,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4159 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4350 u91 91) u115 115),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5339 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2066,Z6926,Z2066,Z2066⟩,⟨Z3319,(R Z7715 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z5497 u91 91),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z2362,Z7133,Z2362,Z2362⟩,⟨Z3613,(R (R Z7845 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z595,Z4716,Z595,Z595⟩,⟨Z1750,(R Z5692 u127 127),Z1750,Z1750⟩,⟨(R Z2639 u59 59),Z7288,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3830⟩,⟨⟨Z894,(R (R Z5161 u86 86) u107 107),Z894,Z894⟩,⟨Z1946,(R Z5864 u115 115),Z1946,Z1946⟩,⟨(R u117 Z2836 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4185 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4396,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R (R Z5389 u107 107) u127 127),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z6983 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R Z7760 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z372 68),Z4624,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1473 u31 31),Z5538,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7182,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3686⟩,⟨⟨(R u78 Z684 78),(R Z5074 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5739,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u53 Z2723 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3878⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5182 u86 86) u127 127),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1969,Z6760,Z1969,Z1969⟩,⟨(R Z2906 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4233 u115 115)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4472,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1215,(R Z5417 u127 127),Z1215,Z1215⟩,⟨Z2242,(R Z7019 u47 47),Z2242,Z2242⟩,⟨Z3467,(R (R Z7791 u31 31) u47 47),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z478 78),(R Z4653 u115 115),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1513 32),Z5568,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2484,Z7223,Z2484,Z2484⟩,Z3733⟩,⟨⟨(R u78 Z701 78),(R (R Z5096 u86 86) u91 91),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1853 68),(R Z5812 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u68 Z1008 68),Z5229,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,Z6825,Z2012,Z2012⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7619,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩,(R Z4277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4312 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R Z5320 u91 91),Z1090,Z1090⟩,⟨Z2045,(R Z6892 u31 31),Z2045,Z2045⟩,⟨Z3204,(R (R Z7684 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z281,(R Z4511 u127 127),Z281,Z281⟩,⟨Z1305,(R (R Z5479 u91 91) u107 107),Z1305,Z1305⟩,⟨(R Z2345 u125 125),Z7076,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,(R Z7827 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z564 4),(R Z4693 u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5678 u107 107),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,Z7268,Z2585,Z2585⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R (R Z5133 u86 86) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),Z5841,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,Z7470,Z2806,Z2806⟩,(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4356 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1157,Z5356,Z1157,Z1157⟩,⟨Z2071,Z6938,Z2071,Z2071⟩,⟨Z3333,(R (R Z7729 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z341 4),(R Z4552 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1395 32),(R Z5504 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2377,Z7148,Z2377,Z2377⟩,⟨Z3617,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z615 15),(R Z4720 u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1763 u106 106),(R Z5698 u115 115),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2689,Z7299,Z2689,Z2689⟩,Z3839⟩,⟨⟨(R Z913 u86 86),(R Z5166 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1952,(R Z6197 u31 31),Z1952,Z1952⟩,⟨Z2865,Z7504,Z2865,Z2865⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4402 u115 115),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z5395,Z1182,Z1182⟩,⟨(R u42 Z2147 42),Z6997,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3380,(R (R Z7765 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z379 68),(R Z4629 u115 115),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5552 u107 107),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z7191,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3692⟩,⟨⟨(R u78 Z688 78),(R Z5081 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1822 4),(R Z5749 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),Z7373,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3882⟩,⟨⟨(R u4 Z978 4),(R Z5188 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,Z6782,Z1974,Z1974⟩,⟨(R Z2910 u128 128),Z7557,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4487,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R Z5425 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u42 Z2253 42),(R (R Z7026 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z500 15),Z4668,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1533,Z5573,Z1533,Z1533⟩,⟨Z2491,(R (R Z7237 u64 64) u128 128),Z2491,Z2491⟩,Z3739⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1860 68),(R Z5818 u115 115),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4133 u86 86)⟩,⟨⟨(R u68 Z1015 68),(R Z5249 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,(R Z6836 u47 47),Z2021,Z2021⟩,⟨(R u124 Z3098 124),(R Z7640 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4294 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z5266,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2027,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2027,Z2027⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7649 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4493 u115 115),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5447 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3531,(R (R Z7807 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4673 u115 115),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z5580 u115 115) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R Z2503 u128 128),(R Z7248 u31 31),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3759⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5108 u86 86),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z7453 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4146 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4326 u91 91),Z35,Z35⟩,⟨Z1099,Z5328,Z1099,Z1099⟩,⟨Z2056,Z6909,Z2056,Z2056⟩,⟨(R (R Z3209 u122 122) u125 125),Z7695,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z317,Z4530,Z317,Z317⟩,⟨(R Z1335 u89 89),(R (R Z5487 u91 91) u127 127),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2350,Z7084,Z2350,Z2350⟩,⟨Z3586,(R (R Z7836 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z581 68),(R Z4703 u115 115),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5683,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z7277 u64 64) u128 128),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3803⟩,⟨⟨Z869,(R Z5142 u86 86),Z869,Z869⟩,⟨Z1929,Z5848,Z1929,Z1929⟩,⟨(R u53 Z2817 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4172 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4366 u91 91) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1164,Z5366,Z1164,Z1164⟩,⟨Z2078,(R (R Z6958 u64 64) u128 128),Z2078,Z2078⟩,⟨Z3351,Z7744,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z352 4),(R Z4608 u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u124 Z1436 124),Z5525,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2388,Z7163,Z2388,Z2388⟩,Z3651⟩,⟨⟨(R u78 Z635 78),(R Z5059 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1779,(R Z5707 u127 127),Z1779,Z1779⟩,⟨(R u124 Z2706 124),(R Z7317 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3866⟩,⟨⟨Z924,(R Z5172 u86 86),Z924,Z924⟩,⟨Z1962,(R Z6722 u31 31),Z1962,Z1962⟩,⟨Z2891,(R Z7513 u31 31),Z2891,Z2891⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4414,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R Z5402 u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2157 42),(R Z7004 u31 31),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3413,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),Z4642,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,Z5560,Z1500,Z1500⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3713⟩,⟨⟨(R u78 Z693 78),(R (R Z5087 u86 86) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1833 4),(R (R Z5795 u107 107) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u4 Z987 4),(R Z5210 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),Z6789,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),Z7576,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1065 117),(R Z5293 u115 115),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2032,(R Z6871 u47 47),Z2032,Z2032⟩,⟨Z3178,(R (R Z7657 u31 31) u47 47),Z3178,Z3178⟩⟩,⟨⟨(R Z249 u14 14),Z4500,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1251 57),(R (R Z5453 u91 91) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2319 u47 47),Z7047,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3543,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z551 4),Z4680,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1618 32),(R Z5654 u107 107),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7257 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3776⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5113 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u53 Z1888 53),(R Z5830 u115 115),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2780 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4156 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4345 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z5335 u115 115),Z1129,Z1129⟩,⟨Z2062,(R (R Z6916 u64 64) u128 128),Z2062,Z2062⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7703 u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z330,Z4538,Z330,Z330⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5493 u91 91) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2356,(R (R Z7127 u64 64) u128 128),Z2356,Z2356⟩,⟨Z3594,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4708 u115 115) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u42 Z1729 42),(R Z5688 u115 115),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2623,(R Z7284 u47 47),Z2623,Z2623⟩,Z3826⟩,⟨⟨Z888,(R (R Z5157 u86 86) u107 107),Z888,Z888⟩,⟨Z1939,(R (R Z5856 u115 115) u127 127),Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R Z7483 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4388 u107 107),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1175,(R Z5383 u107 107),Z1175,Z1175⟩,⟨Z2082,Z6978,Z2082,Z2082⟩,⟨Z3357,(R Z7756 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4617 u107 107) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1470 u31 31),(R Z5531 u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2395 u106 106),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3677⟩,⟨⟨(R u78 Z681 78),(R Z5071 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1792,Z5734,Z1792,Z1792⟩,⟨(R Z2715 u115 115),(R Z7344 u31 31),(R Z2715 u115 115),(R Z2715 u115 115)⟩,Z3875⟩,⟨⟨(R Z964 u91 91),(R (R Z5178 u86 86) u115 115),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,(R Z6755 u31 31),Z1966,Z1966⟩,⟨Z2898,(R Z7528 u47 47),Z2898,Z2898⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4418 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1200 32),(R Z5408 u115 115),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2212 u47 47) u59 59),Z7012,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨Z3424,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u42 Z456 42),(R Z4648 u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1505,(R Z5565 u127 127),Z1505,Z1505⟩,⟨(R (R Z2479 u47 47) u64 64),Z7204,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3722⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5093 u86 86) u91 91) u107 107),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1838 4),(R (R Z5801 u107 107) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z7428,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4124 u86 86)⟩,⟨⟨(R u68 Z1002 68),(R Z5226 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6818,Z2007,Z2007⟩,⟨(R u57 Z2953 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4309 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,Z5308,Z1084,Z1084⟩,⟨Z2039,(R (R Z6880 u64 64) u128 128),Z2039,Z2039⟩,⟨(R Z3182 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4508,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1300,(R (R Z5474 u91 91) u107 107),Z1300,Z1300⟩,⟨Z2325,(R Z7073 u31 31),Z2325,Z2325⟩,⟨Z3566,Z7823,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z560 4),Z4688,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5673 u107 107),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2581,(R (R Z7262 u31 31) u47 47),Z2581,Z2581⟩,Z3783⟩,⟨⟨(R u78 Z799 78),(R Z5130 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1905 117),(R Z5837 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z7464,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4353 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u31 31),Z5352,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2067,Z6928,Z2067,Z2067⟩,⟨Z3321,(R Z7720 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z335 4),Z4548,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z5498 u91 91) u127 127),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u42 Z2365 42),(R (R Z7136 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3614,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z599,(R Z4717 u127 127),Z599,Z599⟩,⟨(R Z1760 u106 106),Z5694,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R (R Z7289 u64 64) u128 128),Z2666,Z2666⟩,Z3833⟩,⟨⟨Z899,(R (R Z5163 u86 86) u107 107),Z899,Z899⟩,⟨Z1949,(R (R Z5865 u115 115) u127 127),Z1949,Z1949⟩,⟨(R u117 Z2848 117),Z7499,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4186 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4397,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,Z5390,Z1179,Z1179⟩,⟨(R u57 Z2100 57),(R Z6989 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,(R (R Z7762 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z373 68),Z4625,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1475,Z5540,Z1475,Z1475⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7184,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u78 Z685 78),(R Z5076 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1816 u107 107) u115 115),Z5741,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u53 Z2724 53),(R Z7366 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3879⟩,⟨⟨Z970,(R (R Z5183 u86 86) u115 115),Z970,Z970⟩,⟨Z1971,(R (R Z6763 u64 64) u128 128),Z1971,Z1971⟩,⟨(R Z2907 u128 128),Z7548,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4480 u107 107),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1218,(R Z5419 u91 91),Z1218,Z1218⟩,⟨(R u42 Z2243 42),(R (R Z7021 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3488,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z490 u106 106),(R Z4656 u115 115),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1515 32),Z5570,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2485,(R Z7229 u31 31),Z2485,Z2485⟩,Z3735⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5097 u86 86) u91 91) u115 115),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1854 68),(R (R Z5813 u107 107) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7435 u31 31),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R (R Z4129 u86 86) u91 91)⟩,⟨⟨(R u68 Z1010 68),Z5231,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,(R Z6826 u47 47),Z2013,Z2013⟩,⟨(R u124 (R u123 Z3086 123) 124),(R (R Z7629 u64 64) u128 128),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4314 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R Z5321 u91 91),Z1093,Z1093⟩,⟨Z2050,(R Z6898 u47 47),Z2050,Z2050⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4512 u127 127),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1310,(R Z5481 u91 91),Z1310,Z1310⟩,⟨(R (R Z2346 u105 105) u125 125),Z7077,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3572,(R (R Z7829 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z566 4),(R Z4694 u115 115),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1659,(R (R Z5679 u107 107) u127 127),Z1659,Z1659⟩,⟨Z2599,(R Z7269 u47 47),Z2599,Z2599⟩,Z3791⟩,⟨⟨(R u65 Z840 65),(R Z5134 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),(R Z5842 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R Z7471 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4165 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4361 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,Z5357,Z1158,Z1158⟩,⟨Z2072,Z6940,Z2072,Z2072⟩,⟨Z3335,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z345 4),(R Z4589 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1405 32),(R (R Z5505 u91 91) u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u78 Z2378 78),(R (R Z7151 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3618⟩,⟨⟨(R u78 Z631 78),(R Z4729 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1764 u106 106),(R Z5700 u115 115),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2690 u60 60),Z7301,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3840⟩,⟨⟨Z914,(R (R Z5167 u86 86) u115 115),Z914,Z914⟩,⟨Z1954,Z6423,Z1954,Z1954⟩,⟨Z2878,Z7506,Z2878,Z2878⟩,Z4192⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4405,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1184 32),(R Z5396 u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u42 Z2148 42),(R Z6998 u47 47),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3382,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4632 u115 115),Z387,Z387⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5554 u107 107) u115 115),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2454,(R Z7193 u31 31),Z2454,Z2454⟩,Z3696⟩,⟨⟨(R u78 Z689 78),(R Z5082 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1825 4),(R Z5752 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z7384,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3883⟩,⟨⟨(R u4 Z980 4),(R (R Z5189 u86 86) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z6783,Z1975,Z1975⟩,⟨(R Z2911 u128 128),(R (R Z7563 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4488,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5427 u91 91),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u42 Z2255 42),(R Z7028 u47 47),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3495,(R Z7800 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z506 15),(R Z4669 u127 127),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u78 Z1536 78),Z5575,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2493,(R Z7239 u31 31),Z2493,Z2493⟩,Z3741⟩,⟨⟨(R u15 Z707 15),(R Z5103 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1862 68),Z5819,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z7444 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4134 u86 86)⟩,⟨⟨(R u68 Z1016 68),Z5251,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2023,Z6844,Z2023,Z2023⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7641,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,Z4287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28325 ok28325)
