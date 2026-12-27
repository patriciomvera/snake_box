import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 12148088997) (lf 837768490630168628) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 124809469083662) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 1153025968546758682) (lf 1007727) (lf 1007727))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 15906349221) (lf 131948912148534) (lf 15906349221) (lf 15906349221)) (node (lf 5436448841) (lf 1022413883576811558) (lf 5436448841) (lf 5436448841)) (node (lf 141303419363505) (lf 140752387883046) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 8053506055) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 9371972912422530613306) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068439) (lf 17181728990) (lf 135804653068439) (lf 135804653068439)) (lf 8121032793)) (node (node (lf 14832607387) (lf 1035953265466703877) (lf 14832607387) (lf 14832607387)) (node (lf 8523341879) (lf 1135024762164019286) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 1153003977911222292) (lf 811043) (lf 811043)) (lf 3293449))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 9297996781644673400884) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 1044959918052671508) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1153025968949411872) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770743823) (lf 117655797940278) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 124809469362224) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 8560145037491505184828) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 102263642062906) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 117655797940300) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311374549144) (lf 7674638245168773726220) (lf 119311374549144) (lf 119311374549144)) (lf 114852565098911132447113276)) (node (node (lf 990895282853150860) (lf 1135039056553410672) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228259873) (lf 8855473108646722584676) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 1153024868632461332) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 8043744285419708792884) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1022405086678351898) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 1153042461624074272) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 1035923580867362862) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1135033558256894006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14161584277) (lf 140752723623998) (lf 14161584277) (lf 14161584277)) (node (lf 2056371) (lf 1153040264614051902) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 981897977524863054) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 1135033558256894028) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 999880490666328078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358887647)) (node (node (lf 14966841499) (lf 1026916379263418414) (lf 14966841499) (lf 14966841499)) (node (lf 11953832472922519257092) (lf 1135039055815180400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 1153049057888632852) (lf 66527500755045) (lf 66527500755045)) (lf 3260709))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 9372080995515052818484) (lf 11745452195) (lf 11745452195)) (node (lf 131406606491847) (lf 1022431475360464928) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194287) (lf 8560081975002093977638) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 98965107179572) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026295952) (lf 927843785873408058) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1022438075651555408) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1153049061244076102) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 117655797940229) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 9298194954321929224270) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 8560136005003482988558) (lf 140202699579599) (lf 140202699579599)) (lf 17249042672)) (node (node (lf 1335331) (lf 8486430111093989425198) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 1022425976460066828) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404873) (lf 999907978994302998) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3375437) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 981883680853508148) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1153049058291286042) (lf 811051) (lf 811051))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877965000868) (lf 963883575726948406) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7583965257) (lf 1022425978204897318) (lf 7583965257) (lf 7583965257)) (node (lf 132506789224625) (lf 7674701315354766327856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 139646903238710) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 9298239979323086733370) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 7674485122781442850828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007707)) (node (node (lf 12684894349) (lf 125353386246244) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705583) (lf 8855464095949909688410) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1153009475469443092) (lf 1859747) (lf 1859747)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 981883680853688372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 1022407285433204758) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 1153029267484344352) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 125353386082309) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1035947767908483126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 1022421581634715708) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 7969930291925018607676) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 113254932774919) (lf 14429642899) (lf 14429642899)) (node (lf 8120623157) (lf 1035947767908483148) (lf 8120623157) (lf 8120623157)) (node (lf 12765696388745191309338) (lf 8560136003903971360780) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445872513900345131196)) (node (node (lf 14966595739) (lf 1144052852743716988) (lf 14966595739) (lf 14966595739)) (node (lf 401441) (lf 1080989262948466788) (lf 401441) (lf 401441)) (node (lf 108203214782563297027211302) (lf 8560145015501272629268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 981883682867068980) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551622) (lf 1022425977399590938) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523751535) (lf 8560081973902582349860) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 1144046255204073526) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 1022438074846249028) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056518695862450) (lf 1153049060707205182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 1080977169192976462) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 138546787582028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 1153003977508569102) (lf 68725718605901) (lf 68725718605901)) (lf 140203773386943)) (node (node (lf 14966841487) (lf 1144009971319881774) (lf 14966841487) (lf 14966841487)) (node (lf 1026930679425286276) (lf 124805308178464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1153011674626949142) (lf 66527500755017) (lf 66527500755017)) (lf 3227943))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 12685025451) (lf 981886979388424246) (lf 12685025451) (lf 12685025451)) (node (lf 8781587041621250719886) (lf 1044959918857977888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 999902482509824038) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850316) (lf 102258474139653) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 8855401027962940342330) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 140752723771472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 1153042464845299792) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 1135024762163740679) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 1135020364117508174) (lf 1548475) (lf 1548475)) (node (lf 1144036915530088654) (lf 1153029266276384782) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293443)) (node (node (lf 11476967587) (lf 963865985822670894) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 124809469067276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1153040261929697302) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1135006070465806388) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 1022420479438716948) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 999895885037305888) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877964951692) (lf 1080977167783411766) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 132505178595473) (lf 124809469280294) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 1153030368069730352) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243022086067363844) (lf 927843786880041018) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098981675319574676) (lf 981897974504865868) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 1153002877862707212) (lf 1777753) (lf 1777753)) (lf 2056411)) (node (node (lf 14832279693) (lf 126452897874022) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 8855473103149164445786) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 8560036929110215540756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162383))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 335911) (lf 98964100186164) (lf 335911) (lf 335911)) (node (lf 44535388872717) (lf 1022424877619511318) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 8560181050895361425440) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723237347941498886) (lf 95666571755566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 1144034160575987766) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1044959920737026108) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1153040264479834172) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 126450682920965) (lf 2214797335) (lf 2214797335)) (node (lf 434217) (lf 1144034160575987788) (lf 434217) (lf 434217)) (node (lf 122610379350171) (lf 1153029266142167052) (lf 122610379350171) (lf 122610379350171)) (lf 2089087)) (node (node (lf 12819112079) (lf 8043591159733843034158) (lf 12819112079) (lf 12819112079)) (node (lf 5033746499) (lf 1144039658134372452) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 999907978860085268) (lf 135805189808295) (lf 135805189808295)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 3154468875) (lf 8855464075059188760628) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945547) (lf 140752723329050) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927759) (lf 1153025969217847332) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 98961147199493) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 927843783054819386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832672917) (lf 1022431477910601798) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 140752388128836) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 113257751363591) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 8855401038958056620110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 999887087736193038) (lf 16980353243) (lf 16980353243)) (lf 9445881521099197104318)) (node (node (lf 999903581619568782) (lf 927837185985052718) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 56630687899719) (lf 1022399588180606988) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1153018271696814102) (lf 66527500738633) (lf 66527500738633)) (lf 3408175))) (node (node (node (lf 1646725) (lf 3457393) (lf 1646725) (lf 1646725)) (node (lf 12684976269) (lf 102262634922038) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 1022420480512458788) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 999903582021468198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 113258757996598) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 8412697184591615311930) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 124809469689944) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 140752388292696) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797005) (lf 1144031962157006934) (lf 10805797005) (lf 10805797005)) (node (lf 16980091061) (lf 9371927891819419615318) (lf 16980091061) (lf 16980091061)) (node (lf 5973352481) (lf 1153040261392826382) (lf 5973352481) (lf 5973352481)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 981880384332185646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 1153049058022850582) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 8043618184630142189620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1022431474555158548) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 8117414157129253093408) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 981902372551442486) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823360086160) (lf 1022421580829409328) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974965) (lf 1153042462697816112) (lf 974965) (lf 974965))) (node (node (lf 1482901) (lf 1080966172666970119) (lf 1482901) (lf 1482901)) (node (lf 3691405335) (lf 113257751363660) (lf 3691405335) (lf 3691405335)) (node (lf 66526426882121) (lf 6493974566855176880140) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050675347548)) (node (node (lf 990879889287708812) (lf 1144040758115811430) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228358193) (lf 9298239996915272777818) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229124) (lf 7010609506107596963860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3473755) (lf 1155205) (lf 1155205)) (node (lf 401449) (lf 8486430114392524308532) (lf 401449) (lf 401449)) (node (lf 100344237589254090412032012) (lf 1022438071759241238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 8560226086891635212320) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 927837189810274350) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 1135032458745249846) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1022431477373730878) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 1153029269497610302) (lf 2023635) (lf 2023635))) (node (node (lf 204821) (lf 138546787221509) (lf 204821) (lf 204821)) (node (lf 1531963) (lf 1135032458745249868) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1153042460281896972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1720444884832075838)) (node (node (lf 12819062935) (lf 95662612332590) (lf 12819062935) (lf 12819062935)) (node (lf 14161600707) (lf 9372026979807314968678) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1153040261795479572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083))) (node (node (node (lf 598023) (lf 3539303) (lf 598023) (lf 598023)) (node (lf 1433771) (lf 9371981916323250487348) (lf 1433771) (lf 1433771)) (node (lf 131406606508239) (lf 1022420480244023328) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449731119) (lf 8560280132286187012132) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1035926877187244037) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849705) (lf 1144016568389828666) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269854691476) (lf 1044959921408114758) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549861) (lf 999917877820325958) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 981902375571374166) (lf 1269899) (lf 1269899)) (node (lf 9224227823600260169882) (lf 981897976518230094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 7674638246268285353998) (lf 14967070935) (lf 14967070935)) (lf 141304291885296)) (node (node (lf 270361) (lf 95665565302830) (lf 270361) (lf 270361)) (node (lf 98531217821732469624815622) (lf 1022408384273760268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 7674701301061115166742) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424565))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 12685025421) (lf 117653516156982) (lf 12685025421) (lf 12685025421)) (node (lf 5436465225) (lf 1022431475628900388) (lf 5436465225) (lf 5436465225)) (node (lf 13577312605488242360368) (lf 1153030367398641702) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 126452763508790) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 9371927876426256826426) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 1044959922884509788) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 12684845205) (lf 1080983766396960858) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 8855473100950141190230) (lf 4228341815) (lf 4228341815)) (node (lf 1585317652275527712) (lf 1153049057485979662) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 9298194936729743179822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 1022424877082640398) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 7010609509406131847194) (lf 1007725) (lf 1007725)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 15369314469) (lf 98961147215924) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 1044959917650018318) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 1153035864151556122) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 15906152589) (lf 8053686326) (lf 15906152589) (lf 15906152589)) (node (lf 62127843418185) (lf 1022420480646676518) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347153) (lf 1153049059096592422) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013756563) (lf 9060679734) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 8855473085556978401338) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 140753059471464) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164312)) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 8523341871) (lf 1144031961552978006) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 8559982885914686996500) (lf 1876195) (lf 1876195)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9371783757939645825076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 140752723279892) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 7305793446681575456800) (lf 1859755) (lf 1859755))) (node (node (lf 1207006482650996740) (lf 3506559) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 34637770711055) (lf 1135024762163740726) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 1044959919931719728) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 1153025970828460092) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 1135009369739460666) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 1135024762163740748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1153018271025725452) (lf 1794139) (lf 1794139)) (lf 141304224653501)) (node (node (lf 10805797015) (lf 1144046255808168048) (lf 10805797015) (lf 10805797015)) (node (lf 499761) (lf 1035953266674679908) (lf 499761) (lf 499761)) (node (lf 57731273252903) (lf 7305766418486741418004) (lf 57731273252903) (lf 57731273252903)) (lf 3293461))) (node (node (node (lf 122887) (lf 3408225) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 963869284357554228) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 1022408385213284378) (lf 44535523139599) (lf 44535523139599)) (node (lf 2072813) (lf 140752387833888) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 1080959577141149742) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 1144040757645852726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 1022425980218163268) (lf 14832836805) (lf 14832836805)) (node (lf 1859795) (lf 999920076306743358) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1035941170838618117) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 131949449314380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1153002877996924942) (lf 1810525) (lf 1810525)) (lf 141304358756543)) (node (node (lf 12819030159) (lf 1080959575597170734) (lf 12819030159) (lf 12819030159)) (node (lf 11953940559313576148996) (lf 1144046255204139120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 8559982887014198624278) (lf 66528037642343) (lf 66528037642343)) (lf 3309861))) (node (node (node (lf 598057) (lf 3441003) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 102259682132022) (lf 12550791339) (lf 12550791339)) (node (lf 122609439662223) (lf 1022435873407041568) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 1153018272770555942) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 1135006071204577332) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 9298086856935755857978) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 124809469624400) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007221) (lf 999917878491414608) (lf 2007221) (lf 2007221))) (node (node (lf 14698373275) (lf 117655797940231) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 1080977168320561230) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 1153024868229808142) (lf 14967038159) (lf 14967038159)) (lf 3195139)) (node (node (lf 2617548835) (lf 8855364992568851546158) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 1153030366324899862) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 1026919677798301748) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 1022407285298987028) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1153011675298037792) (lf 614443) (lf 614443))) (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 1062946280492531852) (lf 981897974504865846) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7583965201) (lf 1022431475763118118) (lf 7583965201) (lf 7583965201)) (node (lf 141303419117745) (lf 999903582692556848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243006692703223812) (lf 139646432886791) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 99517816152213) (lf 9372026955618059157562) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1152999579327774732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007675)) (node (node (lf 14832377997) (lf 1144039658738401380) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672815) (lf 1026940569861783642) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1026919677798481972) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 1022408384944848918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 7674737335355692335136) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 126452897726469) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 1080983764853276726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728659) (lf 1022424880169648188) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 8117504244514963456060) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 113258757996620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 450601) (lf 1080983764853276748) (lf 450601) (lf 450601)) (node (lf 104576584816600607743361050) (lf 1153024868095590412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445872513900345000124)) (node (node (lf 10805764239) (lf 1144052852877934716) (lf 10805764239) (lf 10805764239)) (node (lf 1441185969645944864) (lf 9298240002412830916708) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 131407277777095) (lf 1153025968144105492) (lf 131407277777095) (lf 131407277777095)) (lf 3227927))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 9298140896832749518900) (lf 1400875) (lf 1400875)) (node (lf 12322785372643846045710) (lf 1022431474957811738) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584211023) (lf 1153018272636338212) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 1144009971924451374) (lf 2214731789) (lf 2214731789)) (node (lf 7583703087) (lf 138546787582006) (lf 7583703087) (lf 7583703087)) (node (lf 14564237461) (lf 124809469526084) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 1153030369411907652) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1080977167783411719) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 139646433427532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 1153006176531857422) (lf 8389369933) (lf 8389369933)) (lf 9445881521099734106334)) (node (node (lf 855771900466610318) (lf 837765196256067630) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1630279) (lf 124807724097604) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7674593214670058078230) (lf 66528037642341) (lf 66528037642341)) (lf 3260711))) (node (node (node (lf 1384583) (lf 3375473) (lf 1384583) (lf 1384583)) (node (lf 11879669901) (lf 1026922976333217846) (lf 11879669901) (lf 11879669901)) (node (lf 8781650092566125297806) (lf 140752723378208) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 8560136018197622521894) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 102258474139655) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 963872582892437562) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788950) (lf 140751448006736) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 140752388227152) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 1135024762902249558) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 9372081009808703979598) (lf 16980091067) (lf 16980091067)) (node (lf 6241853521) (lf 1153030365788028942) (lf 6241853521) (lf 6241853521)) (lf 3326211)) (node (node (lf 12013838499) (lf 9298122879135705120814) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1044959917515800588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992019110461608) (lf 999920073622388758) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3359055) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1144013269854765108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 882786897469407252) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 1153018272367902752) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 113257751363638) (lf 1433647) (lf 1433647)) (node (lf 131955422773448) (lf 1044959919260631078) (lf 131955422773448) (lf 131955422773448)) (node (lf 9445818464107209818288) (lf 1153035865627951152) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147925139) (lf 963872583899070522) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 1026933971449659468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 8559964867118130970636) (lf 5973401673) (lf 5973401673)) (lf 2056379)) (node (node (lf 14832607381) (lf 1135033558256893957) (lf 14832607381) (lf 14832607381)) (node (lf 17114325167) (lf 1035947769116541018) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1153012774004375572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211535))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 1135006070465986612) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1022425977131155478) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 1153030366995988512) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863866925062) (lf 837765197262700590) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 1035953265466703926) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 140752723607612) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1153042463503122492) (lf 2007251) (lf 2007251))) (node (node (lf 204823) (lf 126452897726540) (lf 204823) (lf 204823)) (node (lf 991285) (lf 1035953265466703948) (lf 991285) (lf 991285)) (node (lf 121510733373595) (lf 1153030365653811212) (lf 121510733373595) (lf 121510733373595)) (lf 1720444884832141422)) (node (node (lf 14966595727) (lf 810743598491795502) (lf 14966595727) (lf 14966595727)) (node (lf 13356277955) (lf 9372081021903331885156) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1153030366190682132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162395))) (node (node (node (lf 139271) (lf 3424615) (lf 139271) (lf 139271)) (node (lf 3959775267) (lf 1026919679140855860) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 1022407286104293408) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 1153029267752779812) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 98961147199495) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 1080966172667117626) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 1022435875957178438) (lf 16443285653) (lf 16443285653)) (node (lf 8389566565) (lf 1153049061109858372) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270046982567772170) (lf 113258758340686) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 963883578008715342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072797) (lf 1153009475066789902) (lf 2072797) (lf 2072797)) (lf 9408965512754617893054)) (node (node (lf 999903581619536014) (lf 963865983540887598) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 7010609507207108591638) (lf 66527500738601) (lf 66527500738601)) (lf 3457327))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 12685025445) (lf 1135009369000722486) (lf 12685025445) (lf 12685025445)) (node (lf 44535523156041) (lf 1022421580024102948) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 8560145025396877279270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 117656804573238) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 8855419042361449857082) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1044959922616074328) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 140752388325468) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894363) (lf 1026940570868416602) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 8486529212276024311894) (lf 16980091061) (lf 16980091061)) (node (lf 193520221225040) (lf 999920073085517838) (lf 193520221225040) (lf 193520221225040)) (lf 3514795)) (node (node (lf 1351717) (lf 9298140893534214635566) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022408384407977998) (lf 5436416071) (lf 5436416071)) (node (lf 1080992018976014504) (lf 1153009475872096282) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8412553066105004310580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 972858890016981012) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 8560136014899087638560) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 1026938369496236086) (lf 61026184060967) (lf 61026184060967)) (node (lf 131955422724240) (lf 1022424879364341808) (lf 131955422724240) (lf 131955422724240)) (node (lf 958563) (lf 140752387964976) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1080966174210916410) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 1135020364117164108) (lf 4228309031) (lf 4228309031)) (node (lf 12691900403601495359512) (lf 7674566187574735667212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14020088513050675347516)) (node (node (lf 990895282853200020) (lf 1144040758250029158) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228358177) (lf 1135026961187274842) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229092) (lf 7674692292762348781588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 8855364995867386429492) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 124809469149206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 1153035864554209312) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 963865986829303854) (lf 13892706443) (lf 13892706443)) (node (lf 105015105872015) (lf 1144039658134208566) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352149) (lf 124809469476926) (lf 14564352149) (lf 14564352149)) (node (lf 2023603) (lf 1153030369009254462) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 138547525812300) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399019) (lf 1144039658134208588) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956933029675162) (lf 140752387670028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902529086)) (node (node (lf 14966546583) (lf 927837185984872494) (lf 14966546583) (lf 14966546583)) (node (lf 8338874188302428700867) (lf 1135033558257041510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1153042460818767892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178789))) (node (node (node (lf 204817) (lf 3260777) (lf 204817) (lf 204817)) (node (lf 1400995) (lf 1080962874669400116) (lf 1400995) (lf 1400995)) (node (lf 122609573945487) (lf 1022421579755667488) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 140752387866660) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 1080962875676033076) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849681) (lf 7896134307331279798330) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098997070428668052) (lf 140750776721478) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072821) (lf 999920076843614278) (lf 2072821) (lf 2072821))) (node (node (lf 1532059) (lf 1026938371845161046) (lf 1532059) (lf 1532059)) (node (lf 1548349) (lf 9298140911126400680014) (lf 1548349) (lf 1548349)) (node (lf 140202699612367) (lf 1153018271159943182) (lf 140202699612367) (lf 140202699612367)) (lf 17249059068)) (node (node (lf 270353) (lf 1135002771931103278) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1022413881831981068) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205353373736) (lf 8560145016600784257046) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424567))) (node (node (node (lf 1646745) (lf 3506547) (lf 1646745) (lf 1646745)) (node (lf 15906349233) (lf 119852807847990) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434569) (lf 124809469263908) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 999913477626265638) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 126452897726518) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8486529196882861523002) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 140752723869788) (lf 122609976631447) (lf 122609976631447)) (lf 17114783975)) (node (node (lf 14832328853) (lf 119855828107354) (lf 14832328853) (lf 14832328853)) (node (lf 4228341807) (lf 1080981566367072342) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 5903633724897170210836) (lf 827491) (lf 827491)) (lf 3211529)) (node (node (lf 12148056227) (lf 1080959576134516782) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 1022425976594284558) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 7674692296060883664922) (lf 893003) (lf 893003)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 927840484519755828) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 140752723230734) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1153042461221421082) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 15906349197) (lf 138546787221558) (lf 15906349197) (lf 15906349197)) (node (lf 7583965261) (lf 1022421580158320678) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314385) (lf 7010609521500759752752) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161240211) (lf 138547525812278) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 1035930176930496570) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 5903597691702104670220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024123)) (node (node (lf 12684894357) (lf 1080989263955099748) (lf 12684894357) (lf 12684894357)) (node (lf 34638576148527) (lf 9372081014206750490710) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1153006176934510612) (lf 1892579) (lf 1892579)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 927840484519936052) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1022401787874983958) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 7674728328156437577760) (lf 2056395) (lf 2056395))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 61026049777679) (lf 1144031961552699446) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 140752723509296) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 1153029269363392572) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 1144016568994218042) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1144031961552699468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374922) (lf 7010609501709550452748) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141304224522429)) (node (node (lf 10805797007) (lf 138547525812344) (lf 10805797007) (lf 10805797007)) (node (lf 499745) (lf 9298194966416557129828) (lf 499745) (lf 499745)) (node (lf 108203214782563847118798918) (lf 7674701299961603538964) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 9371909858729212428340) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 1022420479841370138) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1153049058693939232) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 95666572296238) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 131949449314358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482329) (lf 1022431477776384068) (lf 16443482329) (lf 16443482329)) (node (lf 1859763) (lf 1153042463637340222) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 1035941173053407310) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1135039055815114828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 7305586271203111387150) (lf 6241869901) (lf 6241869901)) (lf 140204310388959)) (node (node (lf 14966513807) (lf 95665565122606) (lf 14966513807) (lf 14966513807)) (node (lf 15369543875) (lf 9372081028500401651824) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243913) (lf 1153006177068728342) (lf 62129454243913) (lf 62129454243913)) (lf 3162407))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 927843783054671926) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297862) (lf 1022438072430329888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7010609516003201613862) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 9371873833230728282170) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1153040265822011472) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 117656804851798) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 9298239990318203011150) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 8560145012202737745934) (lf 17114587351) (lf 17114587351)) (lf 3227907)) (node (node (lf 2886000675) (lf 927837188803641390) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 1022435872064864268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 999913476552523798) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1035926877187260468) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1022408384810631188) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1153012774809681952) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965000844) (lf 1026933971449659446) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 101553901283135817486237712) (lf 1022435873809694758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 1153025970023153712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836929063844724740) (lf 139647037456438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 1135009369001230394) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072827)) (node (node (lf 14832607393) (lf 1080990361923141637) (lf 14832607393) (lf 14832607393)) (node (lf 12819325103) (lf 9298185953719744233562) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 6936723450620822208532) (lf 59930430971973) (lf 59930430971973)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 1035926877187440692) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1022413882503069718) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7969885240535582031904) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961448974183116652550) (lf 9060679685) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 119854821228598) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698602707) (lf 1022431477239513148) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1153035866433257532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 119855827861580) (lf 1253401) (lf 1253401)) (node (lf 450585) (lf 119854821228620) (lf 450585) (lf 450585)) (node (lf 122610379350227) (lf 8560145011103226118156) (lf 122610379350227) (lf 122610379350227)) (lf 9445872513899808129212)) (node (node (lf 12819112087) (lf 810743594062610478) (lf 12819112087) (lf 12819112087)) (node (lf 1597507) (lf 9372026978707803340900) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 7969876226739257507860) (lf 128108608413863) (lf 128108608413863)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 3154468899) (lf 9371927873127721943092) (lf 3154468899) (lf 3154468899)) (node (lf 12322920481182758551566) (lf 1022435873004388378) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210991) (lf 8117414159328276348964) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 98964972421172) (lf 3288473613) (lf 3288473613)) (node (lf 7583703081) (lf 139646433427510) (lf 7583703081) (lf 7583703081)) (node (lf 16443449493) (lf 1044959921273897028) (lf 16443449493) (lf 16443449493)) (node (lf 8389599349) (lf 1153035866970128452) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 1080977169327194190) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1144052852273938508) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353243) (lf 6493974567954688507918) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 999887088542466190) (lf 9297996778346138517550) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 47834058006599) (lf 1022395190134030348) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 1153012774138593302) (lf 62129454227529) (lf 62129454227529)) (lf 3309863))) (node (node (node (lf 1646727) (lf 3408241) (lf 1646727) (lf 1646727)) (node (lf 12684976293) (lf 1035930175722176566) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092566125265038) (lf 140754333990944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 1153024869840420902) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 102263641554998) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 9298122885732774887482) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 140754334384208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 1153049061915164752) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 1144031961552699397) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 981902374564741206) (lf 16980091067) (lf 16980091067)) (node (lf 6241853473) (lf 1153035863346249742) (lf 6241853473) (lf 6241853473)) (lf 3416479)) (node (node (lf 11476983971) (lf 9371909855430677545006) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1022399588314824718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 1153042460952985622) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3408207) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 837768491838160948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 1022424877485293588) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 7674692299359418548256) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 1135020364117164086) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912791167120) (lf 140752723427366) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445818464106941382832) (lf 1153040263674527792) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220755) (lf 981886982408585274) (lf 1220755) (lf 1220755)) (node (lf 9002857884217955877012) (lf 1035941170838618188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 1153003977374351372) (lf 8120901719) (lf 8120901719)) (lf 2072701)) (node (node (lf 14832607373) (lf 1135033558995271782) (lf 14832607373) (lf 14832607373)) (node (lf 139650796044462) (lf 9298194960918998990938) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 7010555462912068419604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244303))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 335909) (lf 1144013269854945332) (lf 335909) (lf 335909)) (node (lf 51132458639373) (lf 1022431474689376278) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 7969930276531855818784) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745239183) (lf 95666571935790) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 1080989262411497526) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 140754334220348) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 140752388063292) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 131950455947340) (lf 5972893719) (lf 5972893719)) (node (lf 991273) (lf 1080989262411497548) (lf 991273) (lf 991273)) (node (lf 122610245066907) (lf 1153035863212032012) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529086)) (node (node (lf 14966841505) (lf 9371756733043346669614) (lf 14966841505) (lf 14966841505)) (node (lf 13624713411) (lf 1080990362460094566) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 999913476418306068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163))) (node (node (node (lf 204807) (lf 3457383) (lf 204807) (lf 204807)) (node (lf 3959775243) (lf 8855473082258443518004) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945543) (lf 1022408385615937568) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 1153030367264423972) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 981883683873701940) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 102262635069498) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854691524) (lf 1022438074980466758) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566517) (lf 999913479773749318) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270064574753816586) (lf 1135020364855738446) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 9298122896727891165262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245099727) (lf 1153011674090078222) (lf 122610245099727) (lf 122610245099727)) (lf 141304359002353)) (node (node (lf 999903581216882830) (lf 981880382318805038) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98530627489893313900199942) (lf 1022405085738827788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 8560136009401529499670) (lf 66528037642281) (lf 66528037642281)) (lf 3522863))) (node (node (node (lf 1384593) (lf 3539313) (lf 1384593) (lf 1384593)) (node (lf 11879620749) (lf 1144016568389681206) (lf 11879620749) (lf 11879620749)) (node (lf 5436465229) (lf 1022424878559035428) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992432) (lf 1153025969352065062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 119855827861558) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 981886981401952314) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 140752723837016) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 1153049062720471132) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832378011) (lf 1035947767908483077) (lf 14832378011) (lf 14832378011)) (node (lf 2072765) (lf 1026938370838528086) (lf 2072765) (lf 2072765)) (node (lf 193520221224992) (lf 1153042460416114702) (lf 193520221224992) (lf 193520221224992)) (lf 3547567)) (node (node (lf 10773132748219717271556) (lf 1026916380605972526) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 1022413881966198798) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 8560036932408750424090) (lf 909421) (lf 909421)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 8855274923874838855732) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 1022435872601735188) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1153024869437767712) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1035945568885194806) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1153049059767681072) (lf 958547) (lf 958547))) (node (node (lf 10256632912558071889926) (lf 102262634921989) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309015) (lf 1144027563506122828) (lf 4228309015) (lf 4228309015)) (node (lf 14564384969) (lf 1153009474932572172) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675216444)) (node (node (lf 990895282853200012) (lf 131950321795184) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 516145) (lf 1144034160576233562) (lf 516145) (lf 516145)) (node (lf 9003056068993060733092) (lf 999902481301864468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 860201) (lf 927840487338524724) (lf 860201) (lf 860201)) (node (lf 100344827939107644646129676) (lf 1044959918186889238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974509) (lf 1153040262600785952) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 981880385338818606) (lf 13892968591) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 1080990361923141686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832787653) (lf 1044959920871243838) (lf 14832787653) (lf 14832787653)) (node (lf 2056419) (lf 1153035866567475262) (lf 2056419) (lf 2056419))) (node (node (lf 270361) (lf 139647037456460) (lf 270361) (lf 270361)) (node (lf 34638710399003) (lf 1080990361923141708) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029609626) (lf 1153049057351761932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304358953183)) (node (node (lf 12819062927) (lf 963865983540707374) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 1144040757646000230) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044957169273602068) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 1532075) (lf 1135006070466347060) (lf 1532075) (lf 1532075)) (node (lf 131405666967695) (lf 1022424878290599968) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 1153049058962374692) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715085) (lf 98964972961844) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 8043708259921224646714) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269451923604) (lf 140752723689542) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549813) (lf 1153042464174211142) (lf 16980549813) (lf 16980549813))) (node (node (lf 1794203) (lf 1035945571099918422) (lf 1794203) (lf 1794203)) (node (lf 4094124085) (lf 8486529207877977800782) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 7010609502809062080526) (lf 14967070927) (lf 14967070927)) (lf 141304291885296)) (node (node (lf 1319065) (lf 7896134300734210031662) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 1022420478901846028) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 1153025968278323222) (lf 132506789404901) (lf 132506789404901)) (lf 3178809))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 15906250893) (lf 125351037075510) (lf 15906250893) (lf 15906250893)) (node (lf 7583965263) (lf 1044959919126413348) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 1153035864956862502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 131950455947318) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 8855464078357723643962) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 140754334482524) (lf 118211661586583) (lf 118211661586583)) (lf 17114783959)) (node (node (lf 12684845197) (lf 1135026961925505114) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 9298239994716249522262) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7010438369321756573716) (lf 843875) (lf 843875)) (lf 3227913)) (node (node (lf 15369281699) (lf 1135002771931463726) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1022431474152505358) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1153024869035114522) (lf 892971) (lf 892971)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 963869282075590708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 140754333843470) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 140752387784730) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (node (lf 846773498378748044) (lf 139646433067062) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5436448785) (lf 1022424878693253158) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314353) (lf 1153024870511509552) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7748434236364146507923) (lf 139646432886789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1080966173204283450) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 6493893502061884063756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1040507)) (node (node (lf 14832378005) (lf 125352379449351) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705591) (lf 8486529214475047567450) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7674566191972782178324) (lf 1859779) (lf 1859779)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 963869282075770932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8560172043696106668064) (lf 1663147) (lf 1663147))) (node (node (lf 1187981) (lf 9060139013) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 1026940568519524406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 140754334122032) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 1153030368875036732) (lf 811091) (lf 811091))) (node (node (lf 14429659287) (lf 113254932774917) (lf 14429659287) (lf 14429659287)) (node (lf 450613) (lf 1026940568519524428) (lf 450613) (lf 450613)) (node (lf 12765696388745191374874) (lf 7674692288364302270476) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 9445872513900345131228)) (node (node (lf 12819112091) (lf 139647037456504) (lf 12819112091) (lf 12819112091)) (node (lf 4094042145) (lf 9371981942711529554020) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798886) (lf 999903580813508628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162391))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 8855419039062914973748) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1022424877887946778) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 1153012775078117412) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 1135002772669693998) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 1135039055815114806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 1022435875822960708) (lf 14832836757) (lf 14832836757)) (node (lf 1728691) (lf 140752388079678) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 1080977167783411717) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 1144046255204073548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369947) (lf 999881590177972238) (lf 8389369947) (lf 8389369947)) (lf 140204310257855)) (node (node (lf 14966841495) (lf 1135002771930923054) (lf 14966841495) (lf 14966841495)) (node (lf 15369576645) (lf 1144052852273938552) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243881) (lf 1153009475603660822) (lf 62129454243881) (lf 62129454243881)) (lf 3211559))) (node (node (node (lf 1187975) (lf 3506539) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 963872580610506806) (lf 12550758539) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 124809469231136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 8117414160427787976742) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 1144013270459334708) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 140751447810128) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 999920077514702928) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111123) (lf 1135024762163740677) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 9372026966613175435342) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 1153025967741452302) (lf 17114587343) (lf 17114587343)) (lf 3260675)) (node (node (lf 11208532131) (lf 8855401021365870575662) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022438071088152588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 1153035863883120662) (lf 132506789388457) (lf 132506789388457)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 98964100005940) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 1022413882368851988) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 7674638256163890004000) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877562298508) (lf 1035941170838618166) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 132505178595529) (lf 1022438072832983078) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 1153029268558086192) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243022085866012676) (lf 102263641702458) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1098981675319574692) (lf 9372080998813587701818) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 8559955859918876213260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089211)) (node (node (lf 12684796045) (lf 1080990363466727526) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 9371972930014716657754) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 999890386673778708) (lf 57731139018789) (lf 57731139018789)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 1080962874132234292) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 1022420479572934678) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 999907979665391648) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961593089371192508422) (lf 139647037456389) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524510351) (lf 1135026961187029046) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 124809469460540) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 8117540273311982485564) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 125353386082380) (lf 1677910037) (lf 1677910037)) (node (lf 991287) (lf 1135026961187029068) (lf 991287) (lf 991287)) (node (lf 122610379350219) (lf 1153025967607234572) (lf 122610379350219) (lf 122610379350219)) (lf 9335178535360133824700)) (node (node (lf 14966595735) (lf 810743595539005486) (lf 14966595735) (lf 14966595735)) (node (lf 4765294659) (lf 1135032458745413732) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1153029266679037972) (lf 131407143297191) (lf 131407143297191)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 8486529193584326639668) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 124809469181978) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735143) (lf 1153024869706203172) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 98965106638900) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 1144052852273938486) (lf 7583703057) (lf 7583703057)) (node (lf 16443482309) (lf 140752723673156) (lf 16443482309) (lf 16443482309)) (node (lf 8121131109) (lf 1153042464039993412) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707987) (lf 113257751363589) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 8486466157483194499150) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810651) (lf 7674566188674247294990) (lf 1810651) (lf 1810651)) (lf 9445881521099733975230)) (node (node (lf 999903581619568790) (lf 9371783754641110941742) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 56630151028807) (lf 1022398488668962828) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 7969786155846221561878) (lf 62129454227497) (lf 62129454227497)) (lf 3244331))) (node (node (node (lf 1187973) (lf 3441009) (lf 1187973) (lf 1187973)) (node (lf 11476967565) (lf 1080966172666970166) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 1022408385884373028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7674701309857208188966) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 9060319286) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9371909862027747311674) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022438076188426328) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1153042465382170712) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 1144031961552699399) (lf 10805797013) (lf 10805797013)) (node (lf 1548469) (lf 9298140915524447191126) (lf 1548469) (lf 1548469)) (node (lf 6241787937) (lf 999917874062229518) (lf 6241787937) (lf 6241787937)) (lf 3449251)) (node (node (lf 12013854883) (lf 8855419035764380090414) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022405085873045518) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 140752387751958) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 7600896326860307644468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 1022425976996937748) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 7969840204539308245024) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 1144027563506122806) (lf 26941189349391) (lf 26941189349391)) (node (lf 131955422773392) (lf 1022420481317765168) (lf 131955422773392) (lf 131955422773392)) (node (lf 9445818463007429755056) (lf 999920075367219248) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253525) (lf 1080966172666970117) (lf 1253525) (lf 1253525)) (node (lf 1098981675319459988) (lf 1080977167783411788) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973401625) (lf 1153006176397639692) (lf 5973401625) (lf 5973401625)) (lf 68727329366109)) (node (node (lf 846764701211852940) (lf 1144040757645852677) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 516157) (lf 1080983765390327898) (lf 516157) (lf 516157)) (node (lf 128108474179749) (lf 1153018271562596372) (lf 128108474179749) (lf 128108474179749)) (lf 3260687))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 8043708256622689763380) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1022435872735952918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 999913477223612448) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892722831) (lf 927837185984806919) (lf 13892722831) (lf 13892722831)) (node (lf 131404458762415) (lf 125352379449398) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836819) (lf 1022424880303865918) (lf 14832836819) (lf 14832836819)) (node (lf 2023651) (lf 1153049060572987452) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 9060679756) (lf 2214797333) (lf 2214797333)) (node (lf 11511308763640348606488) (lf 125352379449420) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 122610245001371) (lf 1153040261258608652) (lf 122610245001371) (lf 122610245001371)) (lf 1720444884832141374)) (node (node (lf 10403111055) (lf 837765192095285294) (lf 10403111055) (lf 10403111055)) (node (lf 13624729795) (lf 9298240003512342544486) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1153035863748902932) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244315))) (node (node (node (lf 335879) (lf 3506535) (lf 335879) (lf 335879)) (node (lf 10994520702000933650442) (lf 1035926878395613236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858267791) (lf 1022413883174158368) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 1153035864822644772) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 1026919677798285319) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1135009369000869946) (lf 16174686383) (lf 16174686383)) (node (lf 990910679371776148) (lf 124809469542470) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852564533) (lf 1153035867104346182) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269907) (lf 1144027564110495822) (lf 1269907) (lf 1269907)) (node (lf 9224218816401005428890) (lf 8855419053356566134862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 1153012773601722382) (lf 140202699612375) (lf 140202699612375)) (lf 141304291885296)) (node (node (lf 1318945) (lf 1080959575597350958) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1022407284762116108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1153024868766679062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 15906250917) (lf 113254932774966) (lf 15906250917) (lf 15906250917)) (node (lf 62127843434573) (lf 1022425978070679588) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 999907980068044838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422740499) (lf 125353386082358) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 9298140900131284402234) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 124809469722716) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 140753059430504) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094669) (lf 1035947770123173978) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 9371972927815693402198) (lf 1564735) (lf 1564735)) (node (lf 193520221159456) (lf 140752387686414) (lf 193520221159456) (lf 193520221159456)) (lf 3383707)) (node (node (lf 10773348921001831055364) (lf 8855473078959908634670) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 1022420479036063758) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1153018271965249562) (lf 893027) (lf 893027)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 837768494790950964) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 124809469132820) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 7674701306558673305632) (lf 1958059) (lf 1958059))) (node (node (lf 1206973497100812292) (lf 3441023) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 25841409253391) (lf 1080981565829988406) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 1022438073504071728) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7674701321951836094524) (lf 958515) (lf 958515))) (node (node (lf 10256777027746147745798) (lf 102262634921991) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3691307031) (lf 1080981565829988428) (lf 3691307031) (lf 3691307031)) (node (lf 14564384921) (lf 8560036924712169029644) (lf 14564384921) (lf 14564384921)) (lf 14020088513050138345532)) (node (node (lf 990895282450497676) (lf 131950456012912) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 516129) (lf 9372081016405773746266) (lf 516129) (lf 516129)) (node (lf 9003074083391570215076) (lf 8560136008302017871892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 9371873829932193398836) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 140752723296278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484325) (lf 999920074293477408) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 1035923578652311557) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 126451891093558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787605) (lf 140750239850558) (lf 14832787605) (lf 14832787605)) (node (lf 2056403) (lf 999917877283455038) (lf 2056403) (lf 2056403))) (node (node (lf 729113) (lf 963883579015348302) (lf 729113) (lf 729113)) (node (lf 33539064422427) (lf 126451891093580) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224362949183415074970) (lf 7010429358823966933006) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358953151)) (node (node (lf 14966546575) (lf 981880382318624814) (lf 14966546575) (lf 14966546575)) (node (lf 55530505183301) (lf 9372081023002843512934) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 140752387735572) (lf 62129454243941) (lf 62129454243941)) (lf 3227941))) (node (node (node (lf 598033) (lf 3359083) (lf 598033) (lf 598033)) (node (lf 1400971) (lf 1144013269855305780) (lf 1400971) (lf 1400971)) (node (lf 122609439695047) (lf 1022425977802244128) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194319) (lf 999895885439959078) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 98964099989511) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 8855364999165921312826) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854576788) (lf 1022435876628267088) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007269) (lf 140752388145222) (lf 2007269) (lf 2007269))) (node (node (lf 12550627475) (lf 1080981567373705302) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 8855473096552094679118) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 7674692289463813898254) (lf 17114587355) (lf 17114587355)) (lf 17249059056)) (node (node (lf 1319057) (lf 8412643134799017001006) (lf 1319057) (lf 1319057)) (node (lf 118211393151171) (lf 1022424876948422668) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608659625) (lf 1153029266813255702) (lf 128108608659625) (lf 128108608659625)) (lf 3309881))) (node (node (node (lf 7379454317793767374980) (lf 3408249) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12684927117) (lf 126450682921014) (lf 12684927117) (lf 12684927117)) (node (lf 5436465169) (lf 140752723410980) (lf 5436465169) (lf 5436465169)) (node (lf 141303419363537) (lf 999920074696130598) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 8926462006) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 1026922977675739194) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 127558584352872) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 14832328845) (lf 1144034161180262490) (lf 14832328845) (lf 14832328845)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 811075) (lf 8559964871516177481748) (lf 811075) (lf 811075)) (lf 3260681)) (node (node (lf 125906229436579) (lf 9372080992216517935150) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1022435872199081998) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 8560145018799807512602) (lf 909411) (lf 909411)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p28893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a62c186411e990aae1558a5f1eaa3dac52e8f570b511b2e7ad88988b53183c30c873d048608fc7b58a5d0d960aac52f8f610e0a0904322861f0e6a22643bb888b0b521c6a365c6cb0da6166c52942ab9ed6297439e823f0482191430f860f041219a432e866b0cc628f452d89b314ae18bc507837f0556287c1c8865d14b619ac4d982cb1d1a1d0474542ab8dee1c1412782e905560d0c2d4c35b05110aae2be87e30fce1db43b887d110a2219415585a9088e18323bac7750fa93dae307861f0e7a0dd47124f638cda28f27aac381141d3c2e383873b113a1db43f1824f05d23c4c1d18342909f220c429476f849e0a9a39ec2091eaa079c39e89b3043e19843358a5f14b6295c377857d0c8a1ccc44f876f10a6169c2df8a530dbe213a430cf0b0c191f4e1e985a88e7b0a4c39e8a5f11c2198c113473d9eaa3d8439e8a490e12079c32282090fa628f432f8a5b1ed6218430583831ec53dae149861f0c1e0a2414780df05c13d863798a0e90c30d6c39e8a490e1219141b48a1f049e0e2439d889d0eda1f8c43083430d5218341ba8a5d1eaf18dc51847d3852623843e98a5b0cb6089a789c73b1eae0a9a3e9c73d14921c243228209141e0e2c379873b113222843bb877110d61f4c40c8f611e2611dc5184f138c8a3c4a39ecf5503de082439e8a570cce196c33286631366296c52f8a0f1ed6191451e8a5f0de61c1c39d88a10ee21f4c40c88990eee21ac23e8f131ec13d9e17483429e2717f43058677052e113239ec73d0dee283a427c6190c1e3c4a39ec5a11eaa079c30c860f1eda1cf45298f670be2104436f859e8e7b1cf452e8f6d14b615f47aa81e70c8a08242df86d30b4e213c3bb886b111618bc38286450c3e183c38d867506b60b241444f679eaa079c30c860f0dbe166a39ec57d1eaa07bc0f3864504121cf42d385bd1ece294c2df8f6d14b53d9e30c860f1ecd3db62d088e10cc2089a7b5c61f0c363daa39ec8530ede227c39e4f6b86ee0e2450f816d06b11cf6322861d0c36186430784a70db615343648ef90e4e1cf452f87338e0e1cca789c59b1e26167a7aac8e11ea93da636d87269ecf1b642cd4f658a4a10ec419889b10113d8e39d88a10ee21f4c7b0c2cb054d3d7e0ad83589ebb20cc7adc89b11153d6643987d29eaf1f4c43988a09eab088433382249ea7013c11086671e793d46434877e9e9f0ecc1f34317807a08fc0f38206861b0c3435a83169cef013c12082b1044138e6256853a9c6b0bbc1a84e2d846239da715ce2b1c5a0fcc71a4e2b87ea0ffc7154e318b5a102c7a545af8b0a16bc3144e278dc60c42712c241047e0a2222fc45f1c4e0fe471c4e239c4638c41f88e269c470fdc1fe8e2288bf10041fe8e2487db117c1f64f4d8e2609743144f4784b23d1a7a5c04f044a00b41f44f49880e115424c4f478cce0b027a2c051081601fa7a1ce451e8319c471d4f3f8b0a1c3c37d86c88f7b22243de4f3d847e013c0f382249e6f013c12082269e5f0044002800100ca0f543bc8801910e2002795c41500fd3c5e2fb87211e03222c3bb87e110ee0d0c30486ac8bef17dc2fe86ad068621e444187e490232044306877310cd2e86336846e82d7059c0b5802e9723226c3f04b5f8e0e0ba4379834b1e4e1cd2581cf330ae5125e3b6889c8927124c03b8496957b11d420d843a896b12d42a0460187be00ba259cbb90e0e3cd45db8b0311161ddc3f0883311322af45c885471e7618045af86a31e0212ca55ec7110a9e2af2581cf35176e2ee43838f2b14aa3cdc581836f02323cbc5d086331e2e1c62797c6e3040a0c541778f2e96070dbc36586d317420d7c102811916063ce617783149e6f2cf431b854b0e3d3cae36a83631e553cbe7978b029e6b1b6c3218f0d8e1a0dd478e4b79839e0ad40e64abd82ba1c1c79c853d0a76108c2568f368b33160c2cc49f78f5621f43ca44b39e6a1c1c4c78abd16f21bc439986010c8a195c5c889f70e22108c05e854108d611bc259840707d12af679a8abd1e1a2e4255ecabd0c013c060a6815d1722151c29346018e0e1ccc301873706ee151c2928f010c022c0a79ac7071e722e442a38f3b16be158c5bc86f1093e3cd279dc7070caa107c39986a30a493ce638385590aba3cde5bc8b5f0de23cda786c7111e193cde32a87329e6b1ccc30185248fe71dd43f94f339e0e2102798c71f0bfa0d0a797c35f1e55155638884ad0aaa108c29c4f2d8e2212b42aa84230a812af63798abc9e573c5c38e4f298e0e3ca2791c7071e461ddc4458f150fc61db444e8f298e6e1ce434c85f50e353c561a2869f1e293c9e44e8f25911e1f8a791c7070fc222641a286a50e6d3c8617383429e3f154c3934f1d8aa61cba78dc6430db61ca278cc4750ae53c5e2a58b3c9e2b0d1c2fe871a9e2710442f84f118e0e20cc41a87770eda222c44e87190bea1cca787c25d06a93c0638987070e663c0430186570a5227dc0a6826306b13c3621184ad0a813c2e44788609e131b3431b871a8c031aac30286011e120d7c1a14f09870e2af2783c89b11313c1608c83109e071b6c3974f01957a1bcc17a898f0e6e1ccc1bb838b0c8a19544fb8b5f04c602f416382c30482089277fc53f0d8e0d5a77ec4a70a7d3bee29f84b5896612d401743ed876e0fb277cc54d0a7117ae20d83d3089117a62f4807d0bd5) (q (ReplayFast.packedGroup 6 0x21f43df4f5581b601fa78fc2d70cc20b0a26fc70d0aa63c0a26bc4d70d66137a787c15b06d23c3a78ec70f0cd63e3a77ec70f0df6198c3a64ef98e160e1c39148998e2215347b4425384a607d23b6c70d0db63c7a39cc76d0e720da450f476d8e72287c0b28a5f0eda185c309860f072220a67db874c9037220c41447398e723bf23fac4a71df11fae424881a8fc3039c03f47d38fea1faa39cc7e114621c2c39c8a5f0a961f4c445889b1066157c7aa8a488e7318f452d864914621c2c1be87391132226c445854b0fa51f86518870b0fc2297c7ab87d31116226c44c863d14b6192478e4f578a923d5c2538a489cd3104c28347e186be1f8242ac87310a91f86518876d0c26183c3a586b91eae283c1748faf14861b943a883770c82294c369870b0c5618543908f171116127c44d8a490fc239a42a04f578c2a184c2a185490a7229227aac5650ace290c51e8547083e1dda39ac8990fc21c1c39a86a506853bf63218a5c9cd305341a248359722222a409c70b06f23d9a3e9c70b0c561c64369864114a51dde24f85248edb190c31e87608e77223c42145378e260e3c33586290a6e10a42138f7906b116a644d8812871715f43e9416582ca20d43b6889d0e0e3d5473441659f8a2974383816514620e2c7df86030caa28f42a585a91492149424f8563148516a61c58fbf0caa28f42ae8164871728c41c5873b0c5618543078fc514ba1c1c38988990fc61ddc524888b0b52150c77e4f3b8dde193c399473b9f8a297439d89b304c61c4c1c58f751e76160c2c286c514a6295c1ac86d30c660ddc7cb4f3b8e0e3f1c1ad838b1eea3d5c52487130e7626cc1318f630a4a1a8c34e8fc514ba238446e871d11161ddc44c8f3b1f7e1cdc51e864506ee18a41ac8421084a3de617a8f789eaf3f1452e873b1366098c38387131f923efc44c877711163d5a7e5c6210d8614fa7e4c6450caa18a42118a3c9eeb3f141558a5c8a1b0f4c2d2438b829a3f1452e838b0a1a0dac7ba4fc79f8e05347e28a5d0e7626cc13187070e26238446e815f02c605845248f731ec6151c2944fc79f8a297439d89b304c61c1c38988e111ba0d541bb8a0f0e463f247e68fc714913f26383873b1366098c3898355141e0ddc3918fc90a9e29227b1c419083e3d8c3144fa3882201fa39dc3830cae1c1c47088dd141e1bcc39d88990eee222c7d18fcb149205b47e78a5d06da15347e64fcf8e0e3f3c1ad8f579eae1c7a7e7c16d11c223742a78fcd8e263bec1ab8eff05ea0bdc7be4fcb8706195c3838a0f0de61cec7e4cfc514ba3f1e3f18a309f8b1cc47e1c36d0e26154c36d8f030e563f0631d875e8f67221c3d94f519ea201927d1c5430e263f04524816d1dfa150c389861505563e8c52e4efb8e26189c13282671df53f062a28a309f7f1c1c78e4fbd848e17c23efc83f0fbd3eee24f84ea9f731c4c1c787509f6f1aec1a84fb58c921cca432c8650c193ece32e874a9f6318f42118f9a9f5f1bf43a54f7b8e261b1c17a82f71ef615027d6c7130a761b1c1ac4fab8eda22327d4c4770ced1f8e384841d0c6e1f8a7d3c2630c513e9644d88329eeb1c2429485270c063dd27d1c36d1e053c767aa87389ce31c1c39c4e698e46283a72fc6550e71211e32e87508ee7197c7a647238de61cda1b5c705113222743bb876d111620d41b545338ee6211a1c5c5470a190dae29485270bf61a7438c42ab8a9628c20b2c2ab0c4e0e2c1b581650eb6056c7d1416586da189c30e86150e26238446e835506a2059450786b50d760bd43978f9f1f32297c51e86f30caa14ca340c6490de61cca1b5c38b05561874389875106d50e2e15586270722283c1c5875b02b60da438986808717189c389836d0716056c1ab438b8c2a1c4c35a8f1c85571c4c12e815b1f460aac1c58e5f06b20d5436286290e461d6a72fc25d02b60aac1c58fa30e2623841c68a0f0eb61d7c4d9863b0c5216142c48a5704520844648438b8e260e2c50783690d030d5c75a82f507460e9474d8e431cee06b4740831f1bdd0e2e7d1836b8716297a155cfa314be0dac155838b941e0e0476342ab8556283c740831f1bde06b472183a506d23ad21b5c2ab1f460e2c1c68a0f0eb61d7c4d9865b0d02295c1088e5f07460dac734438b8556297c507875f0cc2196c4d98a57071608447384fa38e260e441ac86bb1f3e283c155866b0cc626cc52b821106fe39c27d0c4a9095600ba7cfc71307221d4a2d4c7190da616a4529450d82c62922283c50d0d72141a7cec6570e0e1bcc1c587349f37197c3144f99884a10840174f978e0e1c647cac6cb1f271c1c377864f0e693e462c2866507c61bfc2dd4f8f871e1d327c6c5850b12088a42fc77710be18327c5c60d1116226c42f4f898c7a389414482d7044520ee3b9883a9f0f18dc2a48f858e0e3e0438c8f8391161ddc41988991e753e0620f86550e0e1a6434e8733092e14927bfc88f10693df62148f7b884e00ba299c54308321c1c0a68533149214a43998497892e20d27bcc2f7005d3dde427889e9eeb1a8c3994f738b0e16240174f71895a15642a04f6f8de21cca7b6c893101f21cc407416982ca05a40174f6b8cea3d86446888f10d93d7e783886a9d17107438387e3913a1db441a88990eee222c2a487190d3a14923eac6490ee31c1c39a47418e263d7a39ec1ef0451) (ReplayFast.packedGroup 6 0x40d612e8356a067154c774503186ce0d5a817c77b0f9a084a130c2c3058a0984112502d89d2206c41b502b84c60d42814c5291eba1c82813c423094e153c29c5025847a08c42d3502381da4086090901f8f4e1daa80ec6430ed9406e36f8598a033151420e8776a02f152c2a78ef2a02b19ac7a950138a8a3d92808c54b201f18dc38c500d9eba1c722f5c4750bd53fd63668fe38c6e15247c48fe19eba1c627efc81910713f6e3348f529fb314547784fd781ca126a7e9c4f10a413e5e29985729f13127c2a48f65883a1492798c2490bd93c8620f85249e2f18dc2a58f969e2b09242f84f138cd21d2a40bc817103613a2233c61d08cd3c2e1d983e89dff0a7c42e4e8b8b821c0a5afc0311fc127fe3828fd68a6f098c29b489b8e0e3c4a447c7091ec922261c48f0a910f1c1478b48838e0a3cc2440c5831fe917e60278f88896b1c4425a45f78bf217da43ec7051e29143637a850c90531c3c414487b8c5e3a2a43bc7131dfd21ce1c38b5e8bd719442f545a78afa169a438c7131fc521a63858f2090cf01144ff48658afa3f62431c70f1fb5216e0278fd284a700d412947778e121dda391c7070e450d1e38583468b2315ec2c845a58afa16920fbc03503ed07e601a81f883eb00d40fa43c1806e0f021e1c0370785027e018809e814300c405040a38062028a090c0450241047e022811e824b01140924123808a048a08ec04502390436019810c815b010c05640b1808602c2057c043015d02ce02180b2842b011c10a4217808e085a109c0470425086e023821a822300cc0884219808e0862087c033021d042e019810a87af01241eb43d980920f621eac04907a91cde38387369017223c405478391361e0a412c89b10491d9e43487668ff721a43fd47cb90d21f2a3e0c8690f811e2e434878a909321a442d479790d21e5a411c8691045201643488048ecb21f43b247f990fa1fe23e4c87d0f911eae43e87aa8f3f21f43cf482b909220aa42ec87310c9212e4398870907f220c44047d991061f623ffc88310951fb63f687fe90631fb441848078fda201a3fbc83f10b91f5e41f87d68f9b20fc3e647c3907e1f0a3b1c8890ec51f3e44487f68f6b22243da47c5910e1f12356c87b0d591e0e43b86ac8c1b219c306478190c6183212bc7cf04ad01963c180648ef71e0403247798ef601923b5c77900c9005e3b580168ecf1d9c00b47698ed2005a3b2c765002d1d8e3b180169cbf1c1c72f43438e160d0a1a5c70b06950d16385834486931c2c1a447198e0a1c62390c7050e411c7e382871e9e131c1478445298e1214a2292c7090a49149e38485268a571c2429545938af6164a2cac57b0b293f763878fde9f7316147ee4f0f8e263c3a78fc2591e3d211e38788469f671c3c7d94faf8cd63ee27a9c70f1f5d1cf6027873c9e0708fc7a9470d8e1a3c0a78dc70d1e353d3e0288f4ea01719547b74f718e223dc271cc7111c7138d63898e3487db01441f64e31848638c2110c04f0441088e0278222844b013c1124229809e08a21f4c05107d10f9e02883e687cb01441f243eb80a20faa3a7c70f0e9d1d36387874c8ea31c3c3a8474b8e1e1d2a3a9c70f0ea5089e02782268a7b1c4429e453b8e2214ea1acc71306b1150638885408a731c4429c453f8e2214fa3fac7110fe91cae386872a83e316240f843bb8b0e0eea05fc04b017d16ee2c285ba82570134095459b8b06166a2cec5830b3916e62c285b88b6f16142db45b58b0a16d22d9c5850b65081e01e8206879300fc1e443518e260d421a9c71306a50d56389835486af1c4c1ab459f8b06167a397c70d0e5d1cb6386872c8e531c3439447278e1a1c9a7fcc7051ff1368e01e8da29f971c447e54f8d809e3e32804c5150e05401e04a862887730fa42c383b90d9140163648107200112c625784b1005d400e70e8ead0ae23ac2800c6230c42026c7b94fff9c3a0ea47434ffd8056008c21545a78c9e169a7fdc04b009e0b027fcc7090e0e2e7a7fbc0510a0d3fd62c48623040e0a2a7f9c57b0afa2e927f8c41b08ea11326dac3a91c8527e632b864f13f136c625284da9b4b109405d809a9b4701ac00f82069a7f34fc6d284451b4535066da8d41088a36c27f7c57d0ca61bdc7f7488d8af21cee39d888c9fdf08442d347358e0a1cd27f6c6d30c661c6e382871a9fd7197c3474fe98f66054a7adc24f10251c76382871c9e43093c79047358e363d6c39a481990e620627cac7051f2a1c6a7f3cf590fcd3f961168c929f8b3f140324fe3855e0ad41ac4fe180ca3f140514fdf8cba1d327eec65b0b693f6e2b28fb28fdf2e443f748339066226c420857290a7214c4418816909b21cc42647918086221c3c880ae9fb3193c2d2477d90fa1df40324f579eae01927b1c0651ec607d27ebc6d30c6615ec189831103e60d6c2c9871b1fab212c44188909fa70ac411147a7910e1e9a7e8c85510713f3e272893e8eff1dfc0324fc98532139445d479d91121e727e3c065013e3f163c3877a93ff03b408f49cd93fe2c3c1c189cc93ff0df44ff4fb785ce0ba450847db91061f6a36bc6d710f3220c43c86ac9f1f221c3c84f7986fa0e0453949ff86f627fa3c3c8890f0d3dd60a580e300fd286e1b1835f14353da63c388890f513d9e03281f71ec71ef43bd477f8efe042c43487a09eaf1df443e88208f7f))) (q (q (ReplayFast.packedGroup 6 0x36c237515f860207d2080c12b01ff040407f86c88f33201c3cc515d9b6a1daa8adc0ed0219456617a826506ad455e1f883af02161e941e042158b4608528aac6410b35451e00280a09b6b1e9c08e49d3819600c402280ed0efd11b640387b088cf119c23647d78cc61d4a168c77b0fae0b4243ac38306f60dfc53a407393a601cc3a8cdb51d35037e2b88ef080e701cc03e80770cde4054170407393a6390c06f90610cde455477585711de2452c2908ef710ea01e40398e9b05c219ac11e87510562451a8aac66f22aa454474d4489808e00d40f18489042a1f143dd876b0b9a07da8aac9d31b69454e1e087ed0f1d452e8a585f0a2a3039c24d514f80e614828a6c07d229701e429050d780f2435a7b3c11d0026084a79bc4a70a9e057429d49d39ece037c33789d31cd201dc03e841710ea405479b49d39ece037c80a8eeb1de215ac77984850cde452c74d82cb13b214544e9514b81c60b840c681870492091475a830d1b7e3bdc17f87011461451620583eaa02b19ac1c987509ecf037c3c886691e261d4435c83930cde3d9c1659015228a39a4778514588263bc280ac0e50cde144424d840d202a14544e28327213626ca80ac9bd065e27a27b3c0e5093601f479bc2e11d351e963f687a49cd3052c29042cd827644a206fc66f1fb61bf43a782cd01be03940d68499080e39a206fceeb01be0b2c80a8fdb116f11f424289d090eb3bac2e2c6711ded122601a85c50b7e3d9a166ce4310ea037c16782cd059640547ed81d9074e3bac75a847d090a12242b788b716be3bcc0ca8d3a90eb3f6c3c8c66f0925037e80a8fdb0cde037c8a28e9a81bf037c2458eea81bf405437e874f01be3a6c8a5866f06ee3d4c3228f37090a18c471d867701c621d417087f30456091412083ab1cae39f417e81a70362078c0fa8e031ada1eec0438790a29711f47754f379fb6418458a901513a229dc1088f369ed718bc7b540df9d36076c33780df05c208ac1209146a2930fdc3be514783b607647758e81090a12241d2804716be3ad413c8d3a81bf037c06c8eeb1a7635dc23e8485222145160738499228701f41704f379d363cdc74051418c5e1b541b1871a899308d401a804502663d4225cc4b909921b2289fc10b227b1e7c3ca410382061b2289dc0ed021544e60f58206a26f13dc290478d8b2e17ca031c06100be018c0fa87c30f461e3489ac10d001a027a899d11b03e944c627b812aa25f1e2c051512d8f12027a895c1e303ed44a6077810aa24f1e1c3e3512588aa13fc1f2512390ce44863d4911f8f3a042a88ec7c50f75446e3e187a2a223020c88851198f0e1e4a873c10d21ce047a88bc07309294456179802ea22302bc8888792a22703d40aa811f0f561eda888c78701411e163d98784a21f1dc4793cf27068543ce211855d0a81180625890f30a0a04a4300510d848a081a7b5cf6b0e31442e09890fd01ea1e543d5811e9f4700fc7d15109817a0e52883c6eb0a2a13a2882c2e9110d440e7ea8590a2031a941a150ff81ea047287ec087015d43ee3d5811c9b1700cc01b80351b1543e61ff8ce4991b334c64685a319e543de3bd87f70bb543d62fa8718a1e712c428450f18dde3e4c7bb8864a1df041c01750ed849e0aa2785c4051e1543ae0f181f49e6739c47998576a1d30434873c79d0f51439632b8770a1c716a440450e1846e3d4286fc6cd0e390d4e1a983550d76187c3a650dd813e436e3c587a0a1b30b9c1ae8344a1af01cc17050d59ea24352414c6e70e6d0e3e1c78828a1ab20bc28d50d38c6e1c7a859c6a30c061492815c263216640aa868c25d0e81433e45188951ce21cdc2fa86990e3143268648adea19b0ef4865c5112135432623a8ad2a18f1b9c85750c58dc61b2244dc6571135430e33286ff07c616ca860c4170be542fe3198afca17b0d84434509d8dba1ca21a4d09d06911c862fe8720a177096414650b984b20b0a85bc205062942861b390a0a16b046471350b383020d62858cf990c5142be38c86cb0e6d181e3038524a15b0d640c08350a157023401750a98de61bb45e150a7840a0c32852c2050b35428e37f85b4a1430bbc1a9509f86d61cda84ec60b0a51426e371811909b542663c1888aa12f1df43ca5095829a14a2849c2111ce942463669010a11f189c146508d85d20d12414c66b04c620a2845c3732113190c38650878dc6046426c5085880a0f22841c4d909ae1b7c1e45081894a141283fc4a509b141f6039849aa0f70bbc188503586d240d2140c2810c5141e610290778c82167a83ac1631f9941ce32183750e5d41c626e814b081e1482837c7150ec141b6200823d1eaf3d5c246506b8dce1b3478850698c661b4c38c4e3584ba38d2833c26520cb099c7d05063879614123fac7f50c2a2262830c6fb0cc61d2a788cf110a4a17ec30187190d961cca82fc5150ae9417642188411f563c1c38c85f50e65416e78385250c061cca82cc5bd079616ca82bc83b0a4d4156365871aa0a7199c2d9505187660f92827c54b202211d47cbcf97112941362a584750a9e3ba2825c71b106a0d12824c6630df6102420b85b2a08f198c37d85bb0b66090c2f950459c76410e71984451aa541061218220a07f3dfc292503d87821fb4032463f8c7e1b64393503b9c7a38cc2728dc6a073098c16346ad90761ab281bcfab10fd) (ReplayFast.packedGroup 6 0x4772908c4332221454e04280cf1f8a4842148c43122a64842143c2870c2e0a42923c0490efd44de0a29136a23f27dc08e445d82961172416c51b223e20b2922c40b07d1490e20b8520a483261c103523f81da04bc2709122a47b03b4097879f021548460679210a477021405052398dfa1584903523787e60f5291ac54f2467129c29f51d78fbe1eba890c12f2242475a918c14b244d48be04180c3015d48b63a1875aa45705142905229848e3d1229dc4a70a75489e2098520a29301248a45225886a0282911c4132443039424a521f876a0f2290ec049075e40f290dc1372251486622280ae8eff00cc3bf5217806604ec1ff877ea42b0ebc2d183d6a427020c908c4310141483e36d872aa41b1294287445d8072037403f445388a61174314520b8826126a904c3f1075e0f541e087cf1005481e3348752a40b0d741bd88689fb71b3438d42b98ac23f6a157c2af057218a2901c4e5023d4806077830102191e36208878ca1c300d409a8045080643820fcc22d03c607e28ffc0f501ee1ab429551fd81260abc05f4f2b81ce3caa8fdc2b30446009405f51f9806e0fec7a846dd810e02b236cc6dd0db2081a8fbc3a5073e32a264bc3a10736325a8fac3a50752325a8f9c0371ea147c60488f72a217031488551ef989a15c462551e98c4647a28f6c04b00ce0b1c17051eb818a2ff28f4c28f221a0a328f3c67118c13c3632186b11e19028e21880cf0145479617f810ea3c704bc8ebc0ed02392cfe2df8b3e94a3160c2c28a4f14a6170c52851d3a3a633341fc8ce49fcb475c7f28c7ca3c30c0c87551df8d0e17a2712ce250449477606591db810a027a886c5830b1244328ecc0d5018e2ff28ddc1b3058d30468dd8a569817476460882fd1815476617f830118e1475e11b823318dd475601b803518e9474e20083fd198947460f18f62a39f110446f51cba3961de28e6c0cb01a62f8a89ac77d0ef21e243ce9134a3971e7408851c9806600dc60a51c78f4204328e2cce50ae233ca8e1c08d017d467e338919e99033204651822f1925320611d82331901468620491a0a383319c8dfcce30ae233c28decc1d0ae230628ddc5bf14b546e60618f50a36f115c1f351b58b1e31728d9c131023d46c63fd87aca35f01240228c32a35b1adc36185850b0e142c284845507cd46ae681870119e946a620b85ee94570ccc51551a7a34e15c42b78ceea34f33842b68cdea34b160c2c48247040d220624f852680df01bc03a80e101ce22028d1c7f70ef546862c2858709e20fa28cfc29905a146767928342a33733d4674857118d5466620683c889fb00ec27e519798fa0c0461051318ace1594209914f0931445e2068c06a14b0ea46514fb398ca0ea464f4c0781c2126a480c317057d237e070849491af1f143b5484998a60c04604482f98d60ea465245b199ae33c42728c3a8a070b5c34744fd81f6023c7b944d38eaa3eca260c4150d12039c24c44b98dc2429202bc04500ae352202cc60f0c2e0b0a02bcc05180e011c6ab80491ad613f42d884b901fe015c8988d7080af13042c580471aae301460380491ad613f42d884b901fe16b46bc85a100b2015c38085d7109220bc8cc91170255130628180471aae301460380491ad613f42d884b901fe16b46bc83171aaa134c6b889010e02237c18082fd1a86358c26083690d921ad60f782f889a7011c6ab8c05180e01246b584fd0b6212e407f9130897301246b580471aae13f42d68d790b62140c6038c050d6a1b7c18b8d5509a635c425c84cd1ad2235c6a14f4b862e261e3208598920335e46b48d550b3a261a27ec0471aae01246b58c07180a2404112802903de465c27e8f4b0255465e0248d6b008e355c4808225005244c46b88f3d1aaa140c36f84d31af2102c2f744d38dbe261c3808d6911be134c1808d42a26305148984901809235ac03e8079120235c427b83e9005604aa480c0471aae090c6bc85030e02237c19389008a0701246b5850309fe35da281d117232e1b8c0238d57009235ac6038c050a05445e0a181451aa6445c6b85199809235ac02a805909c213dc28d8d70a32f04640248d6b0812101403d86e309b61294255812a930f1c042c7898691af0c042c788d68a0704ac01580ff0b620fa227ec4fd0a061b22892c3a91ab53d2e03d80791e95445e0248d6b0ae235b46bb840708aa449427f802b222e04aa883c49f220d46562dd90410b65464e2cf82470b3112d6026804b03a9099e0b684b504cd3dee2ec87f70f45099e0b6826706b112d63638f7a84cf189c1328267096946463798770a31f1e5c3dc50c5894a43128c6c6f1093e1a5234bc49f23191a562a38f108a6b1a5c30786948a1b15f4286452d8d8e14b429a8efb06b146362a387191eba3c828c5c6eb0a8e14548c4c719230f40dc38151858b4a1c0c1e585110a09122611b8488a307383c1ce8e1ea303224c42586729ef715042148f7aa2ff0f8c37f8504a2fb106c224511584b6097c88a517b8ee218141a151798dfe16ca8bbc5dd0cb61a328bac411079145ce2a38f2122e320ec44a871ea2b3079c11050658d8e45648328356a2df109c1e4516d840a1904144487b8c9221ec399516b85e6044c188516985220a340fd825f005d459e253854f210d459636a83610e35458e0a6834aa14b19048524f5f9ebe19ca8b0c4930936)) (q (ReplayFast.packedGroup 6 0x4ce62428a24892f103c26e434b86961814305849686e3190c1b853378a2a15ca99ac54f26194cce7a784daa663189c160530387c6143a51dc65514750e1e174838726054cbe12c82c0a65b185430e868e8b6f196c2db532ba0a216da2f0c5e10dfe196c1ee85b290e7195c439458187961122175c58105d61e0a0a0c14102554ca69469054a2f3199c8bc53278c6a2172992c63d0d1d4c4e32d9312a32319248c853238c5e1c6284cc57b213241a21ddc3df0775416620d867320b21122990c2430579181e448888b10f23e9430347219e4a3eac3908342a63f0af41218260a62718e4989531d882a125298dc24f10bd099e2af8266a6331b9c7da53178b0a17a4681430585ce0c12887c3890cae093c88753158c4e0b0a989c5dd0d1d217e32c841b10bd4b6620f92d8a623187c14645998c7216628bdcf07172245ea987c6550e654a461b09290a3f709048fd5275818e49d2986c15d1c713c8e1be8f22a6170e9471453099d621c0475b53078dfa1b2229ec4230aba14f271cc5591c710c1e18386c8a60b12b42ab85409ee3156425687110a1206e47be8f70a1cb0e0c8724fc1912a403a395c72b1f821cba981d28d25354a4694888689f4f19847d352998cc24a62980ce4125ff0ea474c52fd8e1e19ac7d3514380ee450a3a7c5650e9d4ace2af839102da4aca97dc6fd0aca3e7a97cc1cb0e860732969c0ed025e4b4a97bc39325eb159c90352f38cc616ca958c2cb256120464089260a5e311c423352e38dfa19ac97152ef8aca1d4a976c5670fad4bae16592eaa5c7159497152eb8c9a19da974c6fd0a094b9e1c88f0ea5cb19ac971c3930ea5441605381a09e030d7c1bc91048bef0d7c382837905d21be42fb8f010e354b865c886089efb3df496fc6210d913df61788f7c8c1318243548342a0631f3c40f42ef85de40c296ec4010ef90d561c68354a5b7106c42e52d98cb22172967d0fd027a4b3a96bc04f00a216ea3e5c2130f961eb2882c6ed22094b5620e843aa5a743a408e52d181de0432967c401212d4afe2be92bea59b0dec1278346a59702d407452c98dd21692846c37921194b1e2be865110b94b16295860b068d4b0632592c0a58719b421186289c370e8c1d48e1aa58311dc33952bf8dea21e23b4c7c30ed107c617881f0a57b198c37d85b483e3096c0f850b78c6218b459c46e18dc242da95dc6ff1f714ae620d843ca56f05dc147503f876a10aa71ac3651c693ea63258fa8976f2edc52e832715952ede197903e97572f045d585c1176d4ad62e58bbaa5670d6430f86270ea61ae42a052b18c9a19d2955d2ab14be0c9c56652af8c3a1502956c5c3174d4aae199832f14254aa6026804b03a53eb67d686270a79464e8c985f10b3140fe1998a109edf3dbc24f903f11394a9e31e8692816f02dc23352a58de63c1c5c887710c0a204a825cfed11162e4478386d30c66412c1a386a50c0a1dc22c9c6330da6164a7bec6c705e63df42a05293805e014494941f183f607c2951c3952543056c94fc2ef20694a761af824f1fda20d4409529b86be1c6c4458b9106fa1bcc409860520a94276445860521394a6612c863d0c511dce31e84230ee540a620e85492051415682a8770a17b459441a90bca3ff128c8ff46018ac618028c8c62f232120b609d882ca43b0fc490e4105826604128f6c06b23d90ee602883b8911f107444748898cae2222940c403250149de0619276a423032490849d38262274a8a5c41722954a5e2068494a527198c9495287826a4a1a93cc13924f149ce2069272a4e3105c938520182724802926c0c9249948660649218a42b0ff490a5203826a480a909c0c92425478611691e0a3f703648fd5295826e042a888c0c3222108561198214a2bf08d48af4597848e165a3c6c2470f1943ae11690ea80df184403751e98c2247a2286c6510a1945de31c9176a04b1bbc81245a78dde169a433c12f10cd2196377886490c71bf4431485b8482216a8acc23f22b1015e0218056a387035c8e147d78df61f5a83cc6e120f1414620290509e07079c7814f4f880a3d3a949c6fb232949be179926ea32341548c850bb85ae42ea396c3750e594a463e988970e394a3e0ef81dd00fd42765c8834286e30dc484e44978a52125c3b8528d8bea17f4887528b8dbe1672944c40708aa0faa943c4e501ea04828fec0290255401e06c80bf23fa401a942c5630a0d02c600880b0a50719b423445978b2e081a940c23d24ff04fc3be527d806e1fe43be800b078149ee30f862708dd49e61808110a4ef10d4888527585321b72823d0470bd149ce01f80e100fe00841e452718d0a17ca795c2491e55026604c80970c5149be178802ea4db116c935c0db092949a631b841d0a9210da933c6fd1fb9499633583930e99498e17882f31f313d3681a8f4d02bf05840af8f72a4c3106c21b4f619ec219da92fc40707cd447e87e80f5223d453e7c787a7015e003408e42c580ee453a15ec2c50c3e0af2154c64d05513b8e449884d0b293b66317916490e7093c4394d6f9ade3b8c2228ed8a4bb196c2d9525b82aa1ecc3cd512181da448292cc12f2275475e3ca86dc820b0cdc8eb811c8207041408152578866495604180c3014109be1378628a4a7078c1095251875e0fc41e0524f881201fa926c0872431492e01880d3026201143bc92498f0e) (ReplayFast.packedGroup 6 0xf491447f5809a01442874775929a25240174757894e43ca395c16d25661aec36392ae8db704d488946cb874e0e84751438b80a2493a177c65906f208441c5885110b23c943ba8f5b07461dba133cac504ce2c1c12e86cb172e058c17793f884cf1b6c3658b970e56099c5e087570a9e15545b18b4309260dc2395c7f517821b6e1ba86db0d962e5c2a682670e551fd64cf899d0fea22747d589fb06c2296c88a8ba90da640445a149fba7da152c5a147f58fea099c5e18b7b0d962e5c805855d16c51fd613386cb172e2d0c3fa8bc10eae405a3fac2670d962e5c3af87f484cf4f9413345418846129c2a0437188ea152c77442678d962e5c2af901520c22b144fd8bb506e2099c902835f27f50dc61c282110ca61f9c3e98f5910aa225c3b78fef064e16f452d83a306e212e47bb8bc09fa3107c3bb8fd107151b2e79a93fd14b62f042a3876106c61b2c9f6888b1f4a2e449738b07240a27eca0090148d972f0c9f586caa60b1c248b986a725b11b2e5e193050d964fb29fec36f27fa053494f8b0727fe2f042a3835f0ec24fb475a888b1f4a3c1c9828bc3280315942b38b7b270e2d8a9ffd3fd029a4a7c9ff53fda7fa2f029ffcb0706f22b129fec99d133e151c9fe852910762254834911517514ff620e8b42a7f7296c1b88bc0816301943be88070f2a02c41eb53e38ca64f8a39ac6570e694fe61938a5aa7ef152480753eda7da1c7a9fac4a727e7153c29c53f18df649929f7c66908dd099e4cf899d04ce157c5628b07202a3d6c4fd53ed8c6e2d0a9f5c38115894c163918ac49eef3fb45d445a79f263ddc2d352e1880e0fa21c5c6f507154b7e38892df0a813df63718711095a155c37e8f7d26091ad62c286ff07c6199498186c90b7603fc35a40bb884a02ec2374f8b86f63a32443c70b0e36224c44592e121d91aa62bd86331f163fb221fc6a70d361a843548886887310fc2fd8438a5ab16142c185eea53718dc2a492d49e4f1b4c94d47358e6a4fac34f8f26a7d71dc434c8734a7d318bc38d460d8af618d420d860ca7cf20ec451883d0fa64ef29f2cf350ec14f8e1c28f5b04223f9c153426585ea09941ac43c5878a1372293c5290a4e180c3518770871719441c553e1883e14a277fd159272d0a961528efea7bf19bc3af53dd8d561a8c34e835f26530df484ed28d2652427438d53db8dc600f401d8312a2c720d49ad476585c6458a02ac79f0eca015408653d98aca1d8483053d78dd21bb456053d58cde1d829e9c04723a1458e1279162a75318cc2a593a8a55f4abc3a953d18ec20ae29e7ce9d073a3b22804c6eb2011465632d9194a79b194c2d250bb8c7a42ea98dc70b263546163749184a7973a3c2c78e4a90cb170443253c9865e2aba9e3c65f08c94f1611a8592a0b73e9482d53c3865e2b1a78ccf19165d4f061af8a6c91af235c10c53bf87021c8a9dec37d22014eee32b83831ce14ee63658e70a20339c439b860522014ede2af92e4a1db093c96c50e981da04bc874504b86fa412a316c6491ce11736165864d0e0a18b42bd835f06f6093c7f688931116225c7ac884b10ba2e443f9876f21da4bac95892cd075608cc06484430b9a43f409e9096a76b0d7c53853b38ace3c4a9d8c3e123290e1e3798386a75f108c2a053ad86be1c727f4cfe90f354c66374862f0b8646228d1c5c30b7e2eba2ecd1a30bb12c0e98c8485160514e6211855b0a714ea623a93a8a75713540c384da9fc318dc2a286a30d323f8480950cf8a8a1f8c867873710761a8c80953a98da61c6439d8576a74f436c92c53a5888a379a978c57307964bc29d1c63b0eaa1db29d0c6f11f694e7e253939aa73b1ae49cdc15d21e54e6637387328b0312942c092e8a72f1b7c2cd53958a8e41a29c9c63b0ed94e460a5807f0812104c2334b058d3a1c62536cb05065e29b28e8c22d23a13d9e3d587c91ecd4e3e04180aca71b0da41aa46ad8e12406424f86aca7171d9c3dc815286ab098c0ad8354862b1b8c18a538982b640d283dc6e320f53f0641d8fc0a70f127c79053858b263f54834537387f60ffc934511586de046483c93730dc20f1488a538381da1dfa8b6c25905ae0dbc8b65381883a21728b7d16f02ba14fa9bfc3730c76137a9bec49f0bed4dee90d90db23b94c5e81b8fec9f4f160c98b47138e263e9a133c39104cd4b0e38892c28e9f1bf43a750b78c5e42da9bccf4500fe012c2335377808e45729bacf350eb54dce320836f023241e4102828f0dc20f14052926ea6e301d42f9536f883a151421d508986ea42225d6c5c11759025604a903ea6db104c24a472d8c861cb2979c6fb25e54dae123830ca6d33dfc3bb44ed809201142765367807a00ec1865365817a2e82408c41b1021498623a9260a6c7210c2b95361906a3d6a339c64b08fa19ca9afc08722254d761e5851125d1439e07690e6971f41e45c7535b849e0d0a7d4c6311f514d6616b8394a6071bfc98153578e621b6c2a9872aa14f0464853535584b608829a9c3b307914d4636f8986a69f36ac9a6d2590f361e9c43351bb836a46ea281c63d0cc2140a9a5c65f08d14d262099347858a12529a2c47d0ced4d0e24286310ced4d063248672a67f11f45a2517d88ea45f299ec3bd213542c632f90b08a77153c29d4769806a1da40fc52db8c6e4b6a99dc56322fd2c4e23e84851625)))) (q (q (q (ReplayFast.packedGroup 6 0x17b25d6c13702192e9e1d48c9a959b08c418f8212958705647b949b5870226da485c5850b120a4c1518229190d242606280d117e9241e311861128151d0601d93fa8ceb00ec5de45918b8216fc133434f985a03e460742bf8c32188c0b4c04b009e0b1a0afc34f02be0afc0b48379064e288a15fc34f06ee188c362874082d3057c1a7837f057e0d3c1bb8168857f3c341a783770c32188c2c285911e7a0afc16b875d174d164636286b106264f6c1a783770c32188c33a804f1332164416146758d8a1ac418993db069e0ddc30c8623058e012c2c8c11301723dca0afc9b50b22057c5d689c88b231614561858315760d3c2c88f05073a328a2c8c34f06ee186431189a9057e27240afc909121a0d3c1bb86230d8a21d40af8358869f18443588675120e16444178cb3069e0634393434f869e19d44838591196620bc2c18abb0d8a1ac45678bf70b7a3fb4449884d0b2607cca0392aa920f19d41a78909121a1844358835b0e52311456745918cea32cc1a78e250cea0d3c2c28ac30b062aec2c8924f1599164633a8ba70d1216f42c1834f15761b4c319827313320b24483890b198231fc64a8fed19d208d40f18893112e21343f9859107560fe409e80d30ef61f34109829311cb0da41ca46758b0a0d3c5618583157632f42de88e506b63c3456786331fda224c4258c2f05921a1c33a8ac8985f188c3088583069e2aec7868acf197a16f4472835b1fda224c426859303e60a2c36986330b220ef436186b1031e5042472ccbd069e30bc71285bd0b0a2b0c2c18abb0da64e140f988e505921a1c56486471ed530be1a786110d62150c3978c2f159d32f62c2834f1586160c55d8cbd1e0b17045664c2f921224346174cbd869e32f4712cf0d159d32f61a78583157618cc3698cbd06b63fb4449884d0b2616440f98e250b062aec36286b1232e27fc5094e258326063c67c8beb086a2a1a65ec34f121224346588c4586be232453a4c2f8a86151c9568ab091cb188c3088288869f0d3c47289b5175b0b5c5d3c5830b0a17a45d649998b0a1624120822491cb266430c86c30c461b142c48587069e3fec19388e5185e2e9c62282c1037a02e40e1802f022a041a622c5851e7a26a485281ad21dd30be7868c2e91cb4f6c4724c2f8b7a1d6c5fbc6190c221a3c5d64bbf807616242c3809101f600ba5d3c6190c460afc4d48cbc936b3c343ad434f869e2664193836f136926a62c28589048608924ccc34f133232a41938ba7185e26a42c28589037206b40e18c45274231645fb808710b6031464180ad0f2a1efc5df910d21d631c25dfc6c50d624f6c187831104ea4faa5d3c6230c2216142c4831f1c4a320a4d4c04d009e50aa4ccc5830c2226644d48da311ce302c26f89ab06c24adc49249a993323c345d389a914c20d744648b0e974f0d8c7a646758c8e19d252ccc2b187a168c61949998d8a1ac4782434f8b0a16241498229069e0e54642821121f22664654835f1e1a2efa4ccc5850b120a4c114834f072a3214108832714b226641b98bbe933316142c4829304520d3c1ca8c850b0608445d3929d21f10d3e36290350b0a16241498229133232141a781a719060e9462a499985261614a1182111332057aa15cc2f063e320a87cca6d0422273a5dcd42d19a12ec6a158c5e975b340c5d885830b0a099c5d68bb899e733cc201840119bd33ce87c8cf2a85f160c2c39198a85b33942d18c8aa85731542d18c68a84b50946814ee38c661b4c7719068a8530ff42018cc6a84f31d40fc8c869e9b23941af8f4ca84b32542d18cdca84724344cd8211119550866818ccf0b1e31fa9fed1b518d14ade31186c50c224adc1ab48c98c461b149fe41698c461b142c48587119227244658379139e05a41ac541f881e5052a0ec4172837092496a541998f22f5c2188c74a82f2f7c2198cc4a82b160c2c383c8a8270d8c1af8a22a823065426e4f4d8c32188436286111446239c7a6540f8d861ac426d540d8486088a877c6c30c461b1430885890b0e0a2c0c780a502fa43baa05c0a5051d502620b92d4a80f0614189540580ee01d496a4bf797de0e945fb54038d861ac426e54018b0a161c27b83e8a7ff144426d53fd82be0d5a8dad1b518a54fee0c1816f20014fe62a28b9ea7df188c308828b05ae0b747c64b318a8e152c59852ad8b12161c956407180e201b435b86c30d8a1af4358818702ea40129f6cc7f0602308a5d8c58517614ab60b58fcaa14b42946344bbd82f204540c7900097632ec42e585bf17792ec62c18585255a2ec2652c67119494fae07c9000a74347d462c83a318ad479e63491e718ad4c6665983a518d54ace36186b1255f103c26c51f19ea21e243d0809f001a4a5207ec0fd23e1493e2e08d02a453160c2c28075092217b27aac4131ea946063178f84a1e7390477785711dd141ae1658e98a02f15bc2b68ee49fdf0d7c38f4f77893e41aa773c6370d9a170c8c0900e9db73b9c6b984451db53a2e3669318978716f42cc4bc19dd63b7c2228d76976b1bf425687f49753108c9f74b9780d201b45b1852096f711d45834b638dfa12943fa4b078a8e2c1c9b14b439e7629b2583cf7f1f56404c34e93f6958b1ba47454a5b92420cbc47649fb80d201b4290499f8b7e29b24cec6630df64b5a4a4c65f0c2a11443464859a0322bcc9d08af890a3) (ReplayFast.packedGroup 6 0x1d025fcc5830b0e0f24207856b18c52f7e6818ca519d12f2ea17803f0c32188436186c50b0a01447a78f0b200211ac26884ff020d1aa618f88f2885b338c2228cd681f7446404f409b8812500201dc03b085900f635b86c3009a0144285403b813613846658585234213d466191af186200ec025804f17f2321c01e8c5d026203143548ccd07ee168c11988ab0ed603ec3d38c47177f03d408f46a980760afe035806d25a900f601d804f190e01ac0368ccb057e33248d08cc3007a305431086c30c221614358816f030a14fc39786a90b464b54666403b807a305408c803b18ba060c0c291e8807700f460a803b022a3dcc04081190136332c27a8c31057e33242708131177e311c07a9113023e1ea43c38bcb17be032c2a280a09797026c66584f5186204c4270803d182a046401d81151ee62efc62380f5023e1eb43cb851d2342330c0468bf9249a442c8e78cc4977f00f460a817902ee47a25d3c5610eb5242e08c91e88d5325dc2a38994885b0afc36186b109a90afe01e8c15030e10b462e409b999600f460a803b0c42188c15f804d01f206bc0dd81c7038a3dcc62e8cb70136063c1cd8caa857f30c407d86a9188d03ee665803d182a00ec07d820902b207047b98bf9196e013c15f8c87121626a619188b08d53332c01e8c150076188c362814d0d52060c0c281b3036a32ac1ab8cb7067a045452d90008f7b012c85546a998ba10b4664803d182a15bc2b68cc50536331a216c03d182a064c1d28caa85a31a2c8a8429b8292489a14ac0f91ee5084e34285e88413012c5df40638b0a161c970403d807a042411c823519361f7463a403d80c6331409c803d186203b41098bdf052a04343d082090f8230ba14ac30105fe31d413f8caa842700f461880ed008a018c6628139021200cc5e586190b0618440678209021a0bec18082ff18ea1f7418b91a51936321c66691d30d223c3418f867116be2ad41688ac7085a0a6c14a86a8841303b40228cc5027200cc2c285870f361e843d38f5107de474c1f98cc307d21384090831f1352321a01ec063198a04e40198209174e1e84622821317f2010c3bc87bd007a31d4180810d002607d201ec063198a311401982090272084c5fc80430ef21e1c5d387a1009a042436285890b0e1ac401e8cbd05f60c4408680eb01de00bc623808f17be333c92a4cbd82121f7464d8043027200cc2c18317234a321c8cf8ccc8427018c6628c45174e1e84104804d027200cc2c18cbd19363d8c63a803d01fa311c077810d05f60bfc18b91a51956321c666827f04262f7c3c3902e9ec72e9c3d08063198a3114104813900660c04086800700263d8a65ec1090fba31d490081b7188d311606480d317f206ac62e4ba780c633143e08ba7185f03540648cbd19362fe46438c0f84820acc7c64ba780c633141048139006618643088f510092011c0218cc3190e2fe45d3807d0812102c7c68cc7199a0acc3808c9b0d2219c41334ba78066018c662820902723d440218bf90092330c2c2858707ce118c665420987de0ffc1f98c0f198d018e08486c50d62018c1b7831080c7082462e8ba7041231740318c4701de04e4617810d0f421f0408487dd18ea16142c4839f196e216c8758c86841331141048999190d31160318c4701de04e4617810d0f421e2c64d8c45205e2f7a622cc9b03120e8c6554c2f80c6311c8528139021200cc35b86c30d8a1af42c185850b12161c358830105fe31d4655803d0fba081c8d28da3062e09fc64d807d199a321c5ef80cd008e476c3c4877d229230bc66191b72009018e0318c4518b9018e03180c517f206fc6654063827200cc2c28589074a0e7c1d48cab196e326c139817d10b631d45ef8c870602078c03193d2a14b160c2c2822b047a08e46668c9b0d1210542f6509784764522622c1090d861ac4622502f819a476a7b5c79d24353d360c584dc9e0b020c04f4bad81de2eb2712c3030219333ea0b8181199132f666280d5019e034c64d8bdf18ba062413a8cab23c231d2622c17509b930b6061938e8427011c1198778841332f41048c2d042630c49698c15030a060c3438bbd82324432343c6230c220a3a109c1ad035632dc4858bf884130824109813d02663174618804d01f206ac3a04213977a31143438231008e333c13a8bdf00621de43b587870f8a084c007809e999f011c63a91d503c640ba622c687041200ec11880470c42188c18f831b186232dc02680f91ee632f40e181b9013631745fc8c4704ea04f462286dd23aa425a343c5830b0a0fbc6678687199a474c1fb80e70d16330c7a48cca988b03140e18bf884131f74104831f1862305463a8301027247240238bbd199e47442c1858507de30bc3438ccc985f0fbca1483f7181f500466147dd8d8a1ac413983112219082660a8139239208c4104804718ea078c18082130f8e1f143de87dd284e0cdc5de8c0f0ed617446664c2d85f6443463a83011859303e2c1858523be333a5fbc3ef2836474a5dec231177a31d40f18bf71936303c6178c5d0f8a2b346228212997b0c7c622c31b186206b465b4c2f981e31743dd8bbd18ea078c875915f185b0bf460a81851955303e1d280cb195609e45ef4bbd977a326c5fbc0d1019a0e8c62e8bdf031232aa5dec27304ea32ac5ef83a5072e030c62e8cb703622fe2343c2490d0e)) (q (ReplayFast.packedGroup 6 0x30f46498c7d052a3084622810d0f421f048754c45984209d463e830304f232c257dc34f04ea0194046804b00723dcc0758ac30882116c22b8afa9877005401b85830b0a078c2c7876302a22e1a57dc6c50d621adc36192df069e303c0298015006e188c2c18585192231ec6278c3b19ae33fc0f183af0b1e168c90a8b871006070c3b1835902a22bea032c41500c92b0e1a7808d009600e47b98c0f01822b0c05f844108b6115c6228c909213242408f4c4581d6016c622831f023931161a7805f0f5a201466b811b002a0ebc1ea92150b6233fc209806498630ebc1ea4ac3869e023402580391ee61b0c362811b020e0ad456180eb069e303c02d811d063e0c746424ac3869e0ad4149818f181e09d402e87af15860c7c642839b19052b0e3e68ac3073631cc9298c849587320c9298c708f971f2c08e49098f5a20141ea434f81a21b0c36289091586012c04680391ee60d3c08d8c31193e05fc0c8810698632b0c484804b0a8600e40468f73002a0ef436186b1022a13721a7c04b007202347b98015077a1b0c358834f021213740ca91f4983b20143d0403ba342300200ac03b283e005260ac0cb24362f2e86d923a93c726645ec49d387e63d42271c3f71ea1005601d8c4500290c4664082751fc9005601d942f002a47144f1803b09a22f2c4e98015027a50bc67985830b0e153c1e48405182a0c4466f8c1d17ca034c0bf877f01de3132188c5430d8a160c35887010ae246f45f18cd102fe06548f78cad062203bc17f8a3114a62924416863509c6223a60ac03b0b06161c1e48405285e00540248cd30ae233425fcc0ef0efd2f2e11e822b0b0a162411882251925274e00a813d007650bc6798585237e47145fc91bd179608f460a8cd31e1613fc4e98c36982b08f400a80cb006201248a491f09797005401d942f238a2fe48de91bf019600c409e8cf30ae208f45e58c1519a201243bc879d24b206ec61a4c15802a00ec2c28f0b09fe274c61a4bcb802a00ec4f1942f237e032c04e858523de30546688f4f08c62f2a60ac0ef248d2fe601d84d113c50a56026829493c700eca1789e2958703440658bda94ab01240238c8894a330c466a49e3a34e00524efc22b1f1a3f92424c0d323d503f630c86212386072423240b9957e16fc55b4015807603f400a8ac3017230523a0c68b0ec102e60c281830d86421c8f4403f8e4a1d8200ac0fd007650bc26180151092062c0c3941500fa101401f40718b0a29444ef85910b96295201fccf3009600fc2c4858713c600bc0d881ab036602e48d785b11f1a32445f48ce319e230ec67f8cbb183e08cc1918031019e04ec811401581fa005401d8741031650545fc807098230c748904bf9835e3002424cc450075084e2c18585042503f601d801517de160c2c39175285e03f42658c6318c213445fc423786fa29b207ecc6918c21004604884917aa033c62e81391822314c6078c55008e31a411b8035007e1de43ce80fd2252310207ecc0f18aa012c2c48587012203f40178c2701d64ddc19181bd18b531764248c11188f188c308828a90933024424812d025e04ec6138c63081e148427a8c669093012c2c38589007e023401780eb181231846348c1118a608dc62380d518ae303c62a81e3109244cc0864c4798d23044629823718c21004623804b0b0e162401f808d005e03ac3bf8c08988f160c2c38049210a317a608cc47182a311c634942f099608246318701182209d4139819c988f31a4a1784c318c61c0460884d10fb9304630c861123ce1a441334ac3899630524f1c04b0d861b1456181ab020d277e2c28c1114a110b635b86c3036606ac28740f18c32160c30885850bd2506c349401580760054078803b0152277c4f1858508823d3c21680a90d86160c2c386b1283e13640c583c9035e01c2617cce5088a336251cc12f21cd277ea17803a9217061448540f18b0a11047a78c5f088a03c200ac03b002a277c51c8c5e982f11546334bf98ad631924efc03b0b06161c8cc89de9587055c56149df807602a44f189df031630524efca39182e277c06485830b0e2f8404183c9182a103c669813b02ea312486e912897931e2c04f4a398b06161c84249df8b06161c8428cd0802b02a401d801501e2277c4f1c1870e81277e622942f19ca0fdc31083cb0c3202a423486230b0a28e465c89df13322ee464582c7054627824efccb919ca02a430c86230b0618442c28691193a0b0c14e89df13c216fc4f14a399832188430c80a908d21b142c285890d622f2442d8bb90fba31e4189830114712f266728043015232748ec823b16c206b461a4b61825e4e0a032c5830b0a0192079c3f524fd03c62c1858723323182032c6891e610056617803b08e218841e58619015211a462285830b0a16242c383c900fa00540328b5c802b160c2c3803b08e218841e58619015211a45fc8c2f18ca0f2403e84d11812154c2618c4518d2318c5e480c9008616142c4801516c201961128bb0802b04ec01983f30da641a47718891046e485c032801501e603c440383d7257e48da622c5830b0e45d2617cc2f007530c667784e5187130be05480c90b06161c6178741079201c40d78be90106027c88c9218985f062c6174bf9815200ec2a1874117f130be0c18c158d86160c2c386b1255e0f223a0c5830b0e0f2403692b3022a) (ReplayFast.packedGroup 6 0x1a8c7da442d8af61b5a1f3c49f22e50ee6317871e86af18dc814434f869e237419388fe869f0cbc19988cc852b1abc35c84dc842b121474941f78d9a462a0afc083018603ec9c74123809e012c313861d058d044e2029352821b00c402191b880a7457c88d9200807315848bf401981fa00541de86c30d62006401c8c270316060c26e403b88aa311201cc01901fa00ec0c1803918c20324086403981fa006401d8183024609d46298177188203d43628623031e0d5c62c86110d6206443978053002a0ef42c2806527fa00e45f780870226317c1d7815f133231545d881e314da0d843b4415f8b0616142c48ba50396216c5d8411381fa305c62240398b0609d400a83bd030601949fe86c502ee188c0c7835718b2184435881910e5e161460780390f8e2ec40898a6d149e0d845d24123803200ec07e818318ae031c086cbef022a00e201dc019002a0ef436186b1007605fc26e403b803203f402d8015077a1b0c3628107007200ec6048bef01da03240638c6118ae09d4032899918a64ff462a8063032a3164181810d223607e2031c015077a500a01dc6c3003200541de86b11e9900e601c85890b0e1ef200cc0fd002a0ef436186b103ee033400c803b2756315a01dc03b00ca0064091806303ee030c07e85851332057c1a78215186e30f452c8294869f16146318c6917620a563808abe842b3c344cc80650246018c2c2874123562afc5508c8d09ca16c40d98bfa82bf26647868741187e0c7c64a41238d6e1b0c10a850a807707dc06180cf01fa31845fe81b319c5006635b86c50d620a5435e858508120ee427081f7019e00ec00c80cd193a030c5fe8c0f191630d418f80cf01fa31840618bfd00b61adc0d881a5024632e497a8c4b0f52057c07a80850f6a0df40a94295803207dc06180cf00762ff407e8c610c3218840d98464803300ec0fb80cf019a32740618bfd181e03f463080c10032105c2048ce5177207dc06780cd193a030c5fe8c0f191630d400a83bd0b06161418f8ab314fe163ca0c910d02321f7200ccc0f1916012c0a58c35002a160c2c2858707ce006403f824504920c7c63c8ce51772163c55940198c32188c00c80bf2376338a01dc295244600ec0fb80cd01862fd422d8ca0807707dc0618295069e1f1c01d434f869e01944cc842d18062fec2d18bf2869f01942098999069e10b6209842d1cd10d3e00a85830b0a2fb46018bf3063e23ec55988f90b1e3dd41228bf0852b104c0fb80cd018603f40608bef18ae0a5422d84990d1631aa14ac0fd18cd085620391ac83ef07dc5f080fd17aa00541de86c30d6208540c384d523422fa210ac6c3002a0ef435881f717c22fa48d084da841300541de940e83ef03f45ea8be903ee06cc5e641f783ee00545e883bd0d861ac410484dd01fa2f540638bdb179e016c0c68bdd21ce0bec181910d17ad08260648be3018e2f6c0328beb01fa2f545e780ed002a0ebc02d805f077a1b0c35884e709ba150c0ba8bd3010e49648ab879b0f421ecc3fd81550786163444741f797a207dc27084e517d22f941048bcd01920a6c5f141f783ee2f8c5f480c9179a082607e81b317a907de07e8bd5002a0ebc5e8805b00be07dc5e680c717b601945f5816f17a603d408f87ad100a0f642d189e283ef03f45ea8015075e2f441048bd301ea24242208187002a0ef436186b12446135207ec05f0182005406580c5069e03f48e68bcd00ca303c5f58bd90f8e2f841d785a303ee2f4410a8bd301ea0a541ec846d23650a563e38be109ca2fa45f2845b26d908560df8be883ef03f406580c5179a07145f440fd869e034c10a884904f2012c6078cad19160a540fb80fd0386175a0fbc27518f213f48f08c1881fb034c10a834f002a09d463c81f70b1e3394424804b007202347b98279195a030436186c5020e03f42ebc39b197103f612480390d6e1b0c2c28587056a03f40e492451e8a0524284429581a608541a7827518f221246078c8b009600e40468f7301d609e402d87bb0f821e8414a8c35063e36d214accad00720a520fbc0d3069e09d410a8c791092303c645804b007202347b980eb04f232b402d85d7197207dc3dd87c10f421ff461a8295852a389460c47fd80b60c8c6da41f783c601740fb45d781a6085442481c919c508561a78999018a08542eb887117f600541a78065180609d45f8858f17e6168c5ff8c030b0616143808ba28baf031410a887117f600541a780651806160c13a8bf10b1e16142eb8bed13322fcc2d1831f1565175e2098015018a08544388bfb075e0d3c0328c0304ea2fc42c7803900be0304026814500fe09045f985a30bae1ff41e145d783c6017c02e87cd0f861fdc10b81f90652175a484c05b00be2422438c0c5042a311422a8c008f8f115c6224215842a1ac40bf8015077a012c27e86c309b908560258039011a3dcc1a78c0f00ca09d402980c10d6e1b142c28ac315f602fc14982b510e230846228215038a307c9728c6f18ee31cc0af85a3046d085607580150c421b0c3628585184a041c6148c2b186629640c881e3075e0854536853f18761f1a622c5850b0e497a60fcc21011a0d3c01c8295038a307c04680150b1e012c01c8f7301d6303c622830304f232ba622c05b021a1e843e081f9192130861a7808d1586012c01c8f7301d6303c032827500b6))) (q (q (ReplayFast.packedGroup 6 0x1b9c28a857309d213ac1e583f307622cbc5ad8b95160619942d98b990b7a177438186cf17190ec63bb83b107ae200c3ad879d24b236e224bc54327921b9c39986030a2a149441b881b09d60ccc9df875b25a636e2190c32f154503de2a785531ff2129424b80f7065e2a6207bc4b7097a12fc24e86b30a9e150c19086cd0dce03da190c6cd113e227441f8fab20d2403c9918b2716562f0c80440f781ee1ccc44590f481ef209436686e70a2a13b4275905d09d21ccc39b85750ae617d42ff813107e6034c38c878311220c8407b883f224204748048dad0f5a08f48f944978d9a1b9c24e86948017002c02a8c7502b202940cf4055892e1362005ccb9220a01fa003c08502a500160058009000e001402a912c926300c40668f5091b3011494383f5203d22fe40c880f157a22ae0af8ff086cb0d841b2488781a61c0c09e906c910703d40aa47cba0ae1c32056c70d0e6e39c441d90b2801f08f49e2400d845e3d9c3ca80ad001a003c3e5470d914618b4386882904cd1c8e203845724d51c3638688a310521c8c4418aca8e47228c41488950a8e221a386c8ab0e4618ec386472391461c8c41487e906b644041b68a70868b1aac1a248ab8aa6228c4148543112a221e39b8e710e461a642fa87191595220e451872290d30dec43448778d3e4fa2434c35f110d203608c831281f748bc04180fa901327dc91747ef84be02940ac8da488cb0eac3f78868887f119420a91608553105424d42a7887e093c382862f0c9a0b2c38f88931116225c7ac884b10ba2e443f982a9054e4bac95892cd075603242218233259d1c263849380860b1b5418247ffa4c2438c2f547739cba39542d18e468ee30d7c1be8771113a3c947d5871d0d3e220a2cac031006a00dc72982751a6110e69989282860b00d401983610609097612e8f3513250976498825d128622ac01a80370c6e152c21c8ee3101e260444990110daa32bc46c443d8c663fb47ea8594887300c401b92b884bb00c401b8439126218dc12e8ccb12e909764988637087209744c68037002a1c4421184a70ee64a6453688bf0dae4fcc4cb4439926218dc0188877006e10e44ba841d087a20343ff8595130220247d2825d131a22ac6668caf14da0d8446c4595806a00dc3698594999b18f44558037002a313c84a903490ef333c21cc25d131a00dc00a87732781097643b825d087121de2a58930887324c43178031006e1c7c449880f090a10e212eccd314da09741ad8931199a25d4211854f10ed334e1b088d9126222ac01a8037195e26042a58ee2999f151c4ba4ccd8cde3334536862f006200dc2a4841d087a20244078fa511264fdc34e86d50a5623640a6929e999b33344558035006e0d8446c89310a923b8c6578980999b26343178031006e24c4665c549083a1c7c7b6843c99930d8c1af8a14998f03d40a94cc5863e4b4a661d1e106061f043d08c32902f1bd41e98651083e127c40b8448869f0d3c7aa48c9869e232265ec34f255932ee1a78f7c99730d3c947438b869e0e2a65bc34f20e932c61a79390995f0d3c88a4cad869e4de2655c34f216132961a78f7099430d3c9494c9f869e498a64ec34f24dd05ae1a7816a99370d3c795452d869e14b2648c34f22d132361a7906699130d3c8324601869e1802643c34f200932161a7900098fb0d3c7ba4c7b869e3bea29bc34f0a6d31e61a78fcc98ef0d3c7cc4c75869e3e82639c34f1ee500be1a7802e80ff0d3c03f4c6782662fd262ec70f260d313e1a786c105ee0bd412e90b086a30d3c83386c720ca0d440a68377213d3136162920a8e534ee49f446d98db21ca23f0c34f08261f82622c13302390156019805493a701244e940f3809203ca61dc03527a530de38490ec984b1b4c61240bb8ac602ea4ccc545133130d63198f26986704bc8ad4c3181de4792615c3f1186130a61169252984f031436e472b80ee48a2257c3910e550eee25783ba9753156c5d44bb58dc645aa187c6e3061d155e2ab8bb4984b1c1484c46078e12181a610c70923fd27fe37189fe983f1c1496d4c198daa4a4260bc70925b130063668f0097ff0e049524bfd882a3f4a5fac03724392fce02791ec91131bcc4444bf1869e105c1248f748e0310c493e878901420014008870093a7034c4e94bed873e38721b2cfab1e4a0b9c8b285fd068505861a7929f06ca1b8c08c81611e7207ec7d04be58de24ca243bc16310ed2f8637f92d697bb183c30a846897b72694197890497a31abc359850a979b37842228de489bf0db426f4bb980a2012c71b8d51088a38ba5b0d0191fbe17aa57dc1e300a50c4e371831287ab1e5c40280af00220f52561c0ed240529fe1d783f10785214e06580d31a69143e1e99106896316944298448843f02f4336838d207102ee1a7866d0dfe0f8c2dd93650176087c7cc84b10252143a168c41305a12966065923a949f192c425881908ee41624f1cf350eb9266624290191f4a210499b490987520e7471048ff87f60f0247cc135023d23763f487d31076225c29588cd8bf61c7a380c03708620fe481e434f8e020d3a438c4451dc121266bc8ec905463a0a3fece57060236da3dec24f27c51da62a987268d5b1bac356473586be1b5e1c486d68e030dbc9b346d7849e1cd22ebc8a110964d022c7c04516c1163620e85491edd13f6022902089cf) (ReplayFast.packedGroup 6 0xf460a1804f176a0c34095823f1e7a45640ef917907ba01fa19bc5530ec1004e59d82c914820bec099801324b203b43cd87a30f4e1f143ef82cb059e0e8c2c78acd063e048419b82190dea0f4428c86470b4a215c42a882b110a1c0c34e84e8959b39ac0c481731a3e37d40428a1280272cec95081191b220b3c1ce83a31b52367c6e0818902e6343c6c18085013e1e243d587c900261d0c6de4013863e04cc1ca8293023a004c5664b3b82322cec6bf839d035a36a259dc2cf05f60e7409c83a302221e6c3d08f8f0f162cec6ea818902e6344c8ed8dc2967706b473981ab0346359493a8dfe967348fc2904b25881244da587c03720792c0e272895c95f30c7c47d4abf87f2454a53acd391d9e3814530c085075e0a420a0c0f90281294e222924d0f3230aa526c0cf0ed61df47c78789245e11d40504a41846208f411c8e6094770fe404182908f4b1e9453f40b1808611141f980b0944f08f496e4a2384ce121423e8b18801b0a640064a13a74e027a4fcc1390efd27de4fb89f91a7210bc69849f9886210cc76749f79d9a34d421a8ee893c31d2c0da874c932f356c2228e909327342c2228d32853b3a4c69a8d6d053a3af24c6c2350472392a4c0c3f90e0120ce28a8833270d25d60af844c90df21bc339496f86be45ca4b6c40d0935250e24f902d270d24e636a8f16917f09642c186410c510c1e37183069147151492a4899894a147426d434f80960d3a43dc40d22a121e6310861908d10b0e222924d0f320f5a04bc091012e0b0a412c03322690006022914f015e00043b5480781c24a5a401c3f1075e111490983d70f1f201c3c747ed8566401a3c1c2e706ba1b545f2446586f60d74232473b910e15d238cc1ef04491c5e18e8dee8dc30b9c1748a128a9b153444c861524651b4605b8cac8d7f15c46db469581b201fa327c64914751916027824300fd185e8618a048c0f1934325864713c1037e06f8eea8c0743242ffc48508fa2b422fbcdf71c0619c4704457f890a2c2a0b4c6170c1e05a214ec29d02bd0b9653a82e5144514ae20e85450a5113ae2fd869d0e2e14921c3c6d506c20e1a26ac6cd27590d1e1278389068d12fe2af8f36897b0574919442d85ce0d741a143c38a9605621a8c5770e761c7a190c66f20dd0bae2a483c2846f1b2426a83bd0029058649e8485134505661c086f306be0ba45ff928d11163fba0a7c07b20f903de6f384311a29024e5ee8692802f024c0b0855305d6005c1a88b4d161e03dc4d5835d14c20d6c36384bf062a07ec63a80a520323e944208543064205645b5819708ea075c2bb40f78aa6024c17584bd01ee053c83c8a6081ef005c1a8855301260bac5a69019106e058458780f70a9e3fe424e8bb3085a08dc530449786de42d2216c55301260bac5a68bb30c6a005c1a89019107a1f4c41c8161161e26ac25f8543159e3d6c4098605092e22fc5b542eb86a2058400b80f7012612f424e8543085a14ac1af8151167618cc27582ea8a572b6458084ed8da63f8a275c6c7097e150c049801706a212741b7831502a245cc49e83211639125e363836f06420c52216d07905d6504c0a842eb95b2332451a86d505ce0baa1e1c35f02a10d460b0801701ee024c2a78553097a12742a18b9f15f20d445268ab105d230945c74351893a1b542fb8ab0864307ec3f78c7485d7181c38e41618d8e4e220a8c63722e240620a7c333178d005e04984a5154a153c04984a516e22c9420e897112da25bc2a98b8501ee3fe425b84bd097e12742a18351148a0584448888b1f4a14ac0a6832115de10b417582e9029e054443c857b0afe1d9c00b87a10fda043c6098c1b07f60f0a216c6d320f22dda0b0c637094a25c47f7816115dd0d462528329170507fe0e881d503ba04aa07bc093094a154c2a781ff01ee2dc437c8ab083ff2e1437c8ace81ef12940498fe1164a1be45434093894a153c0ff8351085a024c3788a271fc22902049c42d03fe0d4404984bd094a1274359854f0a86290c5248a31092e163443d86d30c9e099c52980f714ad10b60ff80930a9e154c7fc84a50d8e12742a186d509d6125c5968637202242bc448888b06ee3c1c39985ff0cae21e44f882e720562bd21a8c1ff012612f4252849d0a9e150c1a8826720f210b2275c6990de2125c5b6442d885a125c34c86d310f62cda1a8c4bd094a12742a7854320f210b41a886d3092f3c448c68fe1164110b65b68b2d17161bc431b86d3215e0e045564351897a12fc363854f0a860dbc3708b8b166e1ae424e86b31fc23c443f186d31e761ccc32283b106a210b477c8a6d01ee2bfa216cab701ee2afa1d8d2d713210c861b38c88846f0b9c21641ff8aa6024c5a4854f0aa6127404981ff1076404c5cd41ff894a154c45181ff11464efc55141ff8de21cdc3998f3b06ee1914363855303fe27e4815823683ff0ddc35c86c70aa64b5c7bc8c8d215903de2ee85988127153c2a980f7093a129419086e7096e12f425f86b90a86125c44f889d1146206c41f8f7f0a6614542ba857309d213b4275847107960ec40499013127224ec0ff86cf0da22ce46578a3283ff145480485c3110d024e28a86b3165e2d6c5818b99012640242de85c10b322e32049c65f12fa12ac36186bf0d661b3c3688b8d149618e42cf81ff18ee32ac63a809308d113ae9c38f188763)) (q (ReplayFast.packedGroup 6 0x3a3c6cb8057047a04dc01b83fd23950016005800502ea062c0c684c30026046407b810f1d0e3a4c7478d971a4637dc61880cf08622f2a07bc00b000a063485a86bb0986046433780e319e20b8483c80f7082e17b45f840f78cde002c2618553000a063408c90b50d7633c43b080e305c2052c2ca838b254205d40c582fb20a6342438c80f7040236dc7768d351dae04e411e8049104908060a580e30716342433782011b0a34446d78a611b6508060a580e30716342410081b3036202f43018e071d6a0cf4763420180ae04e408887a10f163d4411e820081ef002c14981750316046417d805b091636dc7018ecd1a6a3b5c73e80ef02be455c6628d6d035603da271c5d50b9e171c5d143b39a6a3c146b642019a7a028c76940058016130c83c836f023219bc1868201218200120f8c3a51b41067e6a98d1d01062e3a002c36f002600140878d0e800b0dbc08c830d0016130c2a982fb04ea4f542ca819f1d9a38ec7768db71a6a04f4429823d07fa001489a419f83e2214c1d98d111b82067c6d743b3826e04443d0878b0766028c9858ea483e334746c480cf03e112a6025869488bf0304669804b00fd085610a8c1487bb013c03f43b3874a34aa0f8c45f1c8a34747148e3b047a04e4380419f827a08f41fe8700821f19bc19b800a81bb0c8c890400b910a19bc0f883b306de002c1ee90868017004c42b84e30016348c08c836f033e365c0f881a5034633a2005c1190026221442b84e31b2e12a40f8814b06de1b8c17d817101ba17dc68980ef03f6043c005879b00963e3c66f44e38952215c0f8814b110a12e41b781190dc6038c1c584e3033e06940d48d1303f6002c0368021079228ea689c36f02320c32271c36f023212ae13a830c89530dbc08c8201061907c644284b906de046433781a1014e07c49058d1283e302941b78119210e135c25484ab09c60f2403681f09a270dbc08c81a1002619bc9f2830d04ea2ed2687ce13074a3a1a684cd091dda0fdc76b4d0988020fcc7704d078186033c6ac4ce999d21e243cf92591ba1341692c81110276373a679cd5b2222348a678c245061933be3cd87a11f1e1e2c917847724a933a66ad8e9324ae3a62058c5a30161337e0a5838b1d26356c9268e9098ef31dc06580d31a4131de68c80cf1c1d2e8663b8ba0984b30946a680c31a31334e6698cdf019e03246824cdf9a36030c6a74cd38196034c0628d08999f0e7c7444ccd882619bc6cb8dd1029e2ce2665c39f1b2932b62b78e989943012c06b807e991b03146b64c899446172c5894c25819603146834c1b9eda49a2609cd971ba2348c50980831ab52ffe7218eeb0ade3bca442c66f06de2212439c8c7120a21cc4d5467b8ada3a5233cc67b0bea19e25f2ce1317870e7c7464bb59c262ece74c8b9f8ade3a4a442c1190dc642d418686c711092e3e68e8d891426371a59dcfed0da6440a009c36f002517b659d85ec96ef04cc6c04b7185922dc251dced11dbe35dc7758d3b075e28ea59dc66725ad004e3378013167604641868247082e429c2f94b7187463ffa59dcb3b092f1b1c24b4b3b8cde004c08c909b0f1a0dbc1864acd875238ea04cc70f0cc6026465048858f1a137218ac7191e7a0c5242bc66f27c9138e02784e290570444619813b1bd11f7e0218d448f8b031c0668d048f4703b409045b99b7215b46dd45198d723c4c00b44e3993a00bc0f3831483e307c40528c7488bb370459c8df0876703949058119210e135c254840d09720f221b9c04909c5004e009867102321b8c17d866f08ba04e408887a10f160ecc1b981750316063485a86c7012e0e8c693902f1bf50dce1d9845d02720bec08887a10f161e6c7c780130ce20b2408c866f0a320b2c167839d074616e43d1837302e61d842fb91db1a691e8e0cf81a71d3d16e60c481711d3e37ec0d886dd1abd146633783b306de14621d9c3a9002619bc1d985530b721d847a045b98766154c22e813905f604443d0878b075219bc2d285b903024f5468e902f1be516e61d9855307524f541d18e1c8b4b0464371819505760f7636390b487670ea400983b30ce23d0433783dd0b490ece337836f076516961d18e1488bb0ea4009867102321b8c337845d0aa616e40c690b50d8e169404bc0e5012d16e633787611b1111761b7845d002619c408c866f0a3216961d18d9a8a3342d436386e3023201547eb445d8cde04641d480131b1219c46c383b307bb0dcc3b043b3a16a1b1c1d94097893625b404b43d18b663c0c2dc43b382321b8c0d0911709b9004e1b780131c350aee6039117012f104c26d401387a20464337801306e606240b983b3012e49643d0878b057640bc3b08e08857706241b987611a79025e3378dc11b7a1d0c3ae401387a2004c0278119216a2ed418686bb0d8e0bc4781823f1e7a45642d9845d012e0aec1ee92590f421e2c16783a31a523c146b043dd8746367a04bc2c90232025c1d9c3b324b21e843c5839d07b9117608c86e30316015422e43b3873a36a204bc1190dc605d404b84dd076600ba1eecd2d205e37fa1e8c01302320bec1ee8519027204443d0878b07a206240b981ad1a2640bc6e143d182320f441d18dd488bb11748434519835a35fa1eec01305f60f7409c81110f363e3c16582cf073a0e8c6ed8ea1035605cc6b286dd1bfd0f7608c8d7f06de) (ReplayFast.packedGroup 6 0x34f47768e450462492a136cd231a7a19c469a426990ae19bc62680950292490c2638bf9030a08565ae856f1745025604a8553042a025426184c50a8619bc62688570ace157c0c6826d04d207240e28efd23f6215c77e8511130e02e458a8eec84db157c626841701e209ec13642698cde043e8a68a3b04f609a43358393058e043c0e58225028a47f2136c567098612dc262870f0baa452c2cf8efd0cc61bec79f830703d60e4417c826c842b02543378c4d031a065414a88570cde072477e914b16ba17dc484882b042a348a24bc4971b2d0a5604a818d0cde31340ca85c7000a215c26184c5052a05140e392430bee2d740a2852107de215c921805705761e344154295812a06343378c4d032a171c42b819e812b19bc42b809510a60a543358a3a812b215c3968094852b39a4207829513c102563378c4d012a1abc35c80551cd21d1c5da44979b8219c46db409590ae4ecc9328c130332125c33784930abe018c42b870f00ae2ed43a48391050a09fc13880a50c5210ac7fe903f004200b46c583c5012a2e8a5dac85712122ed2609d14d0cde215c9d984930abe49944f0814b1cd206bc0da860f0cc6490c207901b044e02e49e74bf99dd23a643388ef497df4f2c74e4ba59dd241ac45b4ba3959a3a4a509cde71b6e284c69a4b8f875236220cfc19f18252e1e16588c70a9622d20cfc3a9033d2dce369904e96bb3d0c70941518a8e054229cc4a70a712ca62e18b288b9f08042e74b158cde288c242847d162a3a2c58d41078d8a1b0c0834b13993a389a376c6eb0dda1ba454e46bf808a1afa446c7df0c5e223438f4a619c4627e460446418c82464a380c2490951173e38085ce92db09ac13e8628817325b410084e30171290630a908e8d2b183c98843c598ea0f122e5c5cb0b862cca087d049021d0fae09e8694850310241f5426d84da0a0251dd0d722861482401c327152516be00a8bb117de318462f880317a9043e38792bd25e6043c2d743c58dbe0f140174a2d8dbe455250dca1b090a28c250dca1b090a28ca50dc485145a3a2c4cfca330a8e28a2141c47d152909be141826e85f33ff417c44658cde17b430188b7059611924b6c7df0b96170c31786cd16e62e1c34b8b5c910b151c2a58b2c840f490436f820690f7460c1d48cce852f0a5c0af4853833209e40cd482b8752332a412c7df14360d7c4cf47dfa3464ad45d2478d826e2fe2395c6d527d11c6620b8fbc8b9b00cc01b80311a190f46920913907a1171e2e685c68e030e7c1d28e9e8d7f01243ef4695827204cc6bd45f38472163a2f6c47d2671175620b85f3208e01e428c45cf9c3e0e5c70a42bb84720aea2e6c0d118ed171e63b80d5019a346a2d2c2cb116d14662048fd289c7138c6ec831f1cdd138e18e831b1b95125e2b391c2820f041c63942618cd609821dbd27d076e004601b877d0f1210d49128011207910fe04180311f8d0ede3c4914685770edc15d43d18b121b221dbcf4b14810aee11a823d1c91043e1db83e4812f08d411e856f1cb10246027824100fd004e33786e30232004c00580050122025c15d810f092e06ac1e842bb85f6004c0488005001619bc3718119012e043c24b843f02ea062c6cb8e931a4637dc68280cf0f421e2c15d44978926036c4b6845b0a32136a15dc4852475025e00581190dc619bc15d810f092e138c04b84930d72005c0d78f1289c7043c00582bb03160244002801302320bec74a8e931b2e356c691813b19de044224bc10f0576002c08c86e30cde125c04b84930d724ecc00b4497821e002c15d818b01220014009811905f63a4c6cb8d5b1a4633bc68242bb89c6043c005866f087e124c2208091000a004c08c86e305f6169400b82bb1d2a365c6ad8d230276125c08845a588820bec74a8e131b2e356c09d81110f363e3c062807321fa06ec6fb44e3821e002c337843f0926110404880050026046417d85a51b2e356c691882b092f1e6c7c7922e887f004c0488005021e0f4674a8e130ae23a4a1dac48508fa24aa18ac66f0c0608047048ec9067a3ada157c6bf1b7102c62b88ec0812b19bc45b8603090a11f458985cd1635024633786e302320244005818d216a1b1c04b800521361aec1868cf101c6062c2a7855305f60b8485382770526044c3b0878d20a6342418a84e3012a0ed41e88d111b7236dc6a18db31b82364c018813f0161025636286c100960abc64f809487a304e402b81f1076b0e2c2458d348717033c0618d6c83e300cc8e54091800a0464371866f012221ec24b84da812319bc08c800b0716001417d810f06de33c485a830d032e1b1c84d85c701220f440f840918d8a1b0402580d901220b8413b8c9d076a0aba1e8c2fb0232002c002838b021e171c09b81110f421e2c42983b3021e002c002805705f60464337838b06de42d435d86c721360c343c685c7026e04443d0878b0066214c678843f1ea2429c08983d109c70c5427182311d05171e71d8e3d1b12347419b813b02221e84242912e8b2b0e7c6d544ab873e3af2241d13d184d10fe1ff84831ae2495469b438b832a12aa19bc0cf01a63472100c66f191103de0698c8c800b0014337800b0826126c06d80c100ce01d48a884930dc6046425b8097029e130c00982fb066e03dc3958ccd0be2490c59284f5194e1bfc33290c5193e10fa07bce9d1c26))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4a01fc00b0cde00fa1eac86707aa1eb204ac43f012a348c7488e8f0bee356a21fcd3d1dc23b4c2fb8d78812b173404a823b087e17cc09b8d111b5e350c2fbcc2b01061e6405745f380ae1df4797876b0f2a20040578c2b1ad110fe02b8db31a6635ac09b843e8bdb482c24980db0ac607321a9cb5d09c217dc1a985e9826203d408f92490f51172e43384851049171e3c38a588b4b03d48d9459f85961ef205ccee91dba0fcc05c45578d8a313a279c0cf130113be3248728899b18cc59d42e58dc20b92258c35f209512be09787a2892f08b489543bb8aae32ea1a6c55f095d0b0621083ba853b158c35a42158ca212c20d2c6471dcd03763718ca4801703740c7800a81d313cc27c81cc801703740c488572602215c074851d0a3e002c2e580f992122e3c0e18b390752371a005c1a510ae03a44c385cb159a002c337826881d319bc06e851d180d037606e818501ba132c07c81a510ae0a7410a80e909e62ffa10ace39001627dc27a8ef303d3267c5db8333110903a607c80dd0996215c26681490a3a2ffc10a85c713ee158c27885f325fe2e7c0f482c10b76191407492cb0392169443d42c18cce16945d141e98cde07a214ec0dd030a03e442b800b0c7e19bc10a90c10bd2090c7c88ba304d3288c19985ec81f303740d2866f08263f5c905849300ce036c2b181b7039a13e407c84ef09ee321426681b90d92215c1a682c105720e520dcc61b0c4a11ba06ec1b910ae147428f81a503be276c06e8269036206ac2cf4269834a147c28e88570372077c4ed80dd0cde3f5c13481ad09ee1d144388497053a0af4322859c892f1fb474984331a450a762d2829c84d3069428f851d10ae06e40ef89db01ba19bc7eb826881bb19bc7eb856309ea06d40d988710c3e037425d807f0b4a4c8424b49db90ae1cb24c3c56308ce13dc0e648b78dfa4bba441c5630dfa4bd40e1920c90e335d469c8ba50526057a412cf6914b11d162b1846709ee07520e8c0e5093106e60d28198836f072c27a81d0834b05e40dc81b7034a215c0de89090c3d06e60be817902e6215c412887103721d12438c857033d209642b8179035206ec0cf48099a7236ec6ba8ded1012219a3f6ce93132e33ca3a6ce8d063a37423a3c90917c91d164848bc31c211c662b184668d7f021c44145cf904a173a30fcd971d1a30446e845f39c26371c7198e290472319a2e7cd53222234722e5cb9f1c25171674c839d1d89125e24b85f704da04e48948433019e2f2a2cfcec71b7e30446f7459d9dd6171474d44bb9b6e3af46088de688f719b498a928284d312ec6df8d3b1bde3a6c775847b04d217ca06ec04f057a2e1c06e44bb9a763bcc6bb92111dd50f162e583c48407080c51642d585aa0b4c03f42c18cda49ec5d081ef058108a68ac822905e20c3a25bc18f021d0f1659f8b36842b08545fc430b9c1a2bec7054295882e3c5213dca3d065e281206ac0c901aa356a0abc157052909a60668d06800b00140fec85700e5067e0fe819e840f1fb473c41fd896e309204bc1370262360204ac3fd07ee3b2a047c33902a5001604a800502ee159c04a81bf0abe0014265866f189a02540bd8857012e16242c285830c321adc8d088b70e9a2f7c42d808f177a2f7a04bc005099a132c337827b0df6025c0f4c71920ee17a204bc27b03fa215c04a800502f6483c0dd86fb05021afc3a38745099a132c3378c4d029206a429083ef03d2167466985cf0b3e04f477a8eed1a7a3b4c04b801083d3046479e914d099619bc626820702b607a41638a3b04d109ee00284bb099a025438786c902f2001425d84cd099602540a488570e1e453492181c10e9a183c30f901b051e0c2c1e841fd812a05e400241579bce0c7c73e408f93ee5084a128b32800b19bc42b8095000a070477e914a800b0254438817f0ace215c04a81c11dfa27ec33791310abe06a4438808f0a2205f478d8157000a07f42e7827a83fb28b40fe83c4916f105c82348719e6a21c22cfce411c8a20942cf4871812a06a43378c4d037e334c42b81c11dfa157c2b3800503761444337874914460ccc50d482b9c8a080471d48259a3a39042198e3a8fdb0c7c6f147c58a9615144f940dd9d1a374473180dd1b2d09a6134887a8e9335b469a808314251c9e4388eec84c33bf41304315862a3a72338ce1d0ade3aca2ffc6b10d8a1b0c64344b781a21f121a9cdf11ba219c46f343159cc6168c74842959d2639f46f382951ad90036063800c852b031c099800c85071ed40aa427b9dda3adc6e082ff1435025614a809510ae3c6c3378c4d0986150c0028567096e0c541c98283147609ea18ac8570cde3bf48a5831485070ddc1c883930bda22dc2ff8c19064e0a0a14ac567012a12dc0cd81490a42490c265866f189a001442b831507220e4c8a18294862b215c1a993510b9e0c54776459f8b3e2d242e18b408bab1f7c2cfc8850a8e2ca225bce69081e41240a592430cde3134002809510ae3c6c2b381b506a64d4418a8ead104a3bb2183c93b0a8a25f217cc9db0a8e275214ac26904f738ec75683a71d2509a62ff88b70bda0b2c1ae8e86821f2dc468740b994ea3b7204ac09504d219bc62685670abe0524290904907de490c26384cd0996215c387866f147609e413d898724ca19ac1c987270d6e05040c2810f0fda02e47418e091be2) (ReplayFast.packedGroup 6 0x38ac6c48d531b8e41141ea8e3296f308cc1b94b7782722dda11ac235047a39725b8c1c70e8d01c67d393ed00e12d762528407081a1414357889894a7294c749487b90f634da529ce911ab63a3c5298df6967f16b4a0646b3894a1372285c6c70a150a161998a7084e309c414286288a131abc3598508900726b419989c4866f0a4c1ca427b84f60cdc40148dd86fa237259dc4a526664ba226cc4a709b12cce503832f14852ca62038fd69643157c58ac76120292b3e193833315412b361ca8ec690df213c2fd886e956311f441941f7a01207dc43f85fb26d129e62de83cb25e629b253ac475267d293e1f98f56947702f478f47098afa194c3844a2d805a0fa2511ca2314120cbc5244a2b8d9a1b545214a23866629241938aac9437119c20586148fbf1f7c5d54a138d72136a4dac6cd0e0523761c189b490fb1b9c3788aea868b4f741be88dd10fa3d741a24a0594220cbc52e49f7938e0cbc4fe49f38fce073a4f0c83521a5276e590832f14f118265c8837b0c124c6a4c3c6df0b310d161a292c4854f0dec15349818c62293a10ac3d3042908de35b823682d705ac9d749498d9a461c86f4909a4861a32480c1490a31239633082d7254d23365f68ea28c2b185430e868c917f25249a5488d8186447a29fc39f1d810d4e890925906fe0d4c3cd452d8a5a14fa11bc6b10d8a1b0c11b487b9a3a15c469a4871917e096448040df81be390a2f2c5e70bca01fa433c085010e342a415cebd0ad63b12412c4110c89202609a813b1af90aa6073868905511ff6077925b25a11b2e3658e8707363a323f6c68b0eb91f2e077925b17591f1675a83a71d351ef635f918f21f912ae18e8c448007487c2554001a29e00043b58795000643ea255c11309551e8e21184928baf175c316407780ee4dc23cccb49065e2a123a4c6cd218d1d1640384d68e53127c3e54711a77e29ba323c6470e211b8637090f28cff19fc77947119d5e38642b88eaa8c8f191c2b6856f1d511c0612d802e8dc3405c71e856b1c751ad63888fb08cff390c2b68ef08ccf406441d870c8c8f385c2b58e148c830e04534463f91163c1c9df8a688c4b2b8c23a8ad68c3f036c9b645cb8cfe172a30dc63d1f3517de30a861d0d2517ce1978ab08bdb099c1978ac88bab1bfc8ca45cf802a10d42178be28b9b28ac59b40f18c321844078868c8b971a0c31445b39bc637c42d18dcc85f31f1417c45758cc24c7c34744eb882e104c34844c58cb6178c2d944bb8a8e2caa255c65f08dd12a69e48b9a88cb104c936445d882e104c29a43bb802a0ff41f88cd8866f0cbc1998a0486172f1c1978ace85bf178c86142db8096014423342d9873e3b1214ac2d905b601fa134c2dd05be01fa0f4c54703d109060ae83ba840718dc2a5847506a1080638f84eb0e39067e2a3819e83d34f741be80ad27ce22742928fab1199073e1bd935a833f3e047c1871c81d315d4299870c81c7227405640d997a62f3c5eb8afb17b102e6a12898280170dd405c8563033e19bc005818102e6173a005c0b9001619bc07180bd01b20b841208f9104f20924115914304e6435c2b1819f01d21d8410181cf030a06ac22e84bb090a0f120e7c1cf09ee34245ff819303d20cdc2428e0704020c2c6c442018b9a00242e541e9895638ea074c66f0172038c05e876105722392071c0b9033e158c071818102e6215c5ff40e38172067c38c83e309ee102402885630882002c33784e11e5a261c071814b031a06240c28cb117e21d8422e880904061f7c2a585d48173067c07484f109ea147c00580130cde1d8428e933503d207240df8701095206cc122820110a6063c05c42018326130c25d845d251608020f4c4f109ea19bc3b084e103d205f40c0817902e60704262859d0ade12ea0f4c4f109ea004c337876103d206140da846483d319bc3b093350016004c13c8cd304d2064c05cc4cb017227dc0f442698cde09a43a440e98cde1d84039866f0ec2067c074817303022ffa074c0130cde1d840748185052a06ac0d8846584d212ea14ac00b01d2061433787610a3e147423284f90dfe0a54775845d04e628b410044658a3a147c00584a50fea11942f681d488cb002c28e80e9094a1fd463e82450a3e06140eb80130cde1d8427b8bc106d20b5423287fd04f503a63378761001603a45ff800b0a3e147425482450e02004c261928b001617cc0e78b7911c917ce33781c3105609a425540e98a3e129428e81b701d21fd42f6c2d511c9173e3b08bfe8b9b04f45af8d3a8b9736fc0298e5a8b3b35d476e8ee9088a2022262ce3b2086173a161c62f1ec20ee20cfc66f0016104c8a840f99f2e1c7a01fc7c70bfd002e005818d007d02561f982c2807f002c0c0803f0016065404a84170016131c262851f01f2362459c8dc681f3002c26280950cde147c20b84c70bda13842ce80f9033d16766e88df71a46365c2e58e92898b002c2638b25098613147098df31c66362468e8e2901de012409c8239019a0fc43bf44c589ea0ea474d443f875e0fc41ec43539f1e30b2136c80107b103061b78316812b002c0c6866f04da124c86184412416036c060800b0986131401f8413098e301c238854306b6144427081810aa617b41a98b25012a223421f43538926430c209864084db09b427a88570b3909b60058195007e002c1368181031a)) (q (ReplayFast.packedGroup 6 0x1862e7801507fa03f42b7823d17c604f41db40478b12161c004810700c50046060803f001200542c4858700c6011c14d80d918d203f408a802f010203ac5f5843501421e243fc80611a0633fc16891a109ea328c1dd91af04720042030c01500c204c41e08c3d075e026c66c40eb8b12161c07840d9807e011ca0e8213105d011e01f800900c6030431186110b12161c0238c69283a50241238115005e02941454047808e15bc672404781fa00240318149002a5074a0284172812191411580eb0ade338c6458be32342011c09e80d881d7063c8fa40d997f60042060c03f018203ac06c4107822a03c6052802e81d700241688cfa81b300247d940c1802a002401f8063018233e41fe85890b0e338408a802f010233dc8d08cd5075e0a440528be681830024a0e8fb2817317045c6403d807a0afc028804f009a00242c28cf9191e335452885748147160c2c289371266170449740718096014443c8015057e3394601842f185e24aa032c5850b060f1459a85911679014e81883c0807f1af411b80098aa6002401f86c30d6e014c0368e690fea01942b2875a80cb1b0c00486b7007e014c0368e690fea019c032806f8ac61252032c623001200fc36186b700a601b473487f5031a18640788bed036a2fca029cc15007f154c004803b00d2019c036803f098e14840298065174e1252032c009007601b401f84c700d2148402982bf00a2012c30c861110f20194348806f0e8603ac608406f801200fc034806d098e14843ad805280cb14442c18857130a26844a68b731269014e27082bf00a20eec026801900ce012c0368053092a110461f8c0519ba0f546114053857e0144027858300a6004c6d180b880a701b407882bf00a2013c2c28c06807f00fc029874100122f940298bdf0075014e004803d057e0144027804d0b0a33d461f94251606337201fc009041205ec8cd804b009a4be43ad403b857e014402686b70d86160c2c287f513f616c44b2895b12ba170467f40098aa600ec01f80090e823402004c009030e00ec00484c7238100fe01f86230c2200240c9828c807f0644004c03f0012014c0c6812a807f00fc3118611051a014e0c58008807f0634004c0a3001204ac01f4009807e09cc05180150f1a0024032807127de31ac68193ed01fa04f41fe8bd6801300fc05182731e1a06043c6803b002a00dc1de8bf700de0b5c9f789df01b2002406080fd027a014a051c17f007e162413a81950f1a188c2c28907020e082404d83bb014617e411a8c411812314c57d8c54846b302c07e813d074a2f2a051c03b1e1a01be3b08d00807f4e840ca8bd903021b0c3088619046a028c39287610d2200541de86b70c461af42c186b106de0a2c1e8831700de0aec03e8209229a1254270844107d6026c01f43eb8776295427583eb1882298460443eb802a00dc09e877d0ed61e2440091dd1856312211ad3a10c4618440ca8bbd0515030600a8c61181204e427940a39a0200ee1f580c10146019401d8193263101967868740807703043ee84690d0e03043ee861100e2028c032803b07762f0c30c817f181e08d427a8908846b1f74038866f23562f1c00a8037077a31ac681942101fa08d487b44698302065406086c50146039c35b86190c421b0c35e86b108d20822051c0a307d7062c0c381750bfd04ae3ee86868147154c09588c901820fac051922d18210fae2c18585283a477c8cd40a38c32160c30885850b121a346598c6b1a061f7c8cd80a306be468442d942514d904ae2a980c101d7064c139819503021e343628313002a0ef45fb8bcf0ec248b43ad93ef0012304c5f291a107d6051427a812b038a159c0758cd30b5e09ec4fc839f1a7d0fae0048015006e00641f580539f8a014a5e7c6c5062618643088c248f1b507410444eb97aa2f4c5e780fd0f1911a6232936d190e13d423440c1818213ac311861103220a325efd22d17be316c62b839918b113ae0c980c18aa603042758bed8c4618440c5828c89d70634060d3a1181a08240608181032a082435b86190d861b1435e86110d621d8434884eb08ca321a060c19517b206048d083bb0b06311c0608c8114aa2fb2606c209082e4b541238195188d2f7e64b8bdf193101c6362831300e1028e1cd8cc080a7028c06c4009808e00246378c0d00a6310a612c68d00e10c1e18385470a9624b260ac6c30d6200541de93aa8bff1adc35e81b3035e17fa609c23d0462324a608d1f718b60e5c62c4c0f814a041a05cc015077a160c2c294210171301ea12898e97f700541f883f919a12fe620984950c3e019c33a4a61802a0ef4077878d14c12fb66358c230f1a31425e1cbc3181e29525f2c19304112f7e64b83a719512f6607e8c57019a2f52051c01523b6028c6254bd798fe30ec64a4bcb98e230ec6414bc7827e04f46314bc38092010c5fd4bbd86de469221cc66d08712ed60368067093515d62d1895c89d7186430884ea80b301642ba44d9894e41c426c4469828a2c949138468921305149138908949f111452740b181623af25d5c6e30d760402275c4f509d648aa5d2c0e51e910096012801b0046097c6554ba3880e237a5d0ce75063e37725c3d03b170d20ae7598eb10ad63ab222cc82b1d81074622c81d08d271a4c29a865b0bdd1046841841109ad284e3578a12971f1a545208468970f) (ReplayFast.packedGroup 6 0xaf415189a88093398c15e82a31175004600885cf1bed00f63c3879d0076348c92a80488077060c1668d968023004474d4015a436365a008c03d1c26004403a807d0076005474c80f3092a2e7a01dc1171a4600f4709801104561c8c0e28e931ba204b49254015807a384c08b8d23006204f400880571ab600ec00a8b711ba100ee6ad8057021e064c6cb803b0882115488884811d2500ee115807500fa1254749803b08023a3c74e81130bbe3d3a08bc03d047e3a6c01e8e13002201f407988df176503ce7098455176500f601e80498b96356a01ec4511ba204cc12d822b00ea01f401e8d231d3606d4746874d095622343d487ad08821e1c086849524aa11cc749403d88a237440c481831d0e365c17f92d300921d32008c5cf1bee00f470984511ba203d407987a90f6a00446918e9b036606d46ad8e8d010e06242968e8680233a6c0188e91007a384c2e78df708a2374407a80f30f5a1e5c11581b3036a356c3a680c321fa493400884411d26488c74a40f388a237442558e8d009306d474d403d80fa01d41158e910b9e37dc08b8d23049200f46ad80cb009203cc74e82471c9617fc0658031027a075c7a8810f0f4248042c540f383ae08ac1fb810f0e8e064c0e185c8807b032c018813d007a03cc749403d87e600f2079c049092a110487e87950efa03cc2fc4249822e348c06580310b9e04f46fb8e91045601d403e8e990bce356c6568e93092a110488890fd0f2a45241248e9c8bcf0e7c74d81c91d19045e08b8dd103ae179a11fc195021d045e2e78df71d2204f40eb822b021e063c6cb8033243644843d0831f0ff6274c7318e93048608fc08b8bef14fe3a3a2e7c5f30b9e384a2ffc3f50bf30fc474a84c31d1d17ce74d81c103ae1d1a2f3cb711d35173e0d48e9a8b9b265c2e5c1b31d35045e40391170cbe045a00ac0cb045601d403e876b24963e3c7498015245d17266e8858f1b2d16c60e38e9a8b5f132c6cb4591a3ba348a2c5c1931b2d096e2288dd101ea03b412d8df68b1320b42e080ea89930a1c34a8a4110e111460d78e9a87af1054322435380fa08ac1f283ad161d09c622090fc84b705bc6cb423788aa41420f1c1bf0382356c74686cb02fa0d4c691412d87fe0fcc1fc8e951d223a3c23184f120a1045e08b84511d35045e653840d088205ac138823704da3a1c725825b0992044c1e48e91075a078c03c812d022e365c18181110f361e8440087c123c2398c11185a107ae0fd474a814b021d078e74380e1264a49cc412822b1cc6078c17e81f50f821e8493c8d970306043a264cca701c21034136825b046e392c1388e8702d61104992858b2626179ca068e63092e1eec7c784c91f4632840268d5b1ba2330c6cb818302ee384c6fb80c521f9132620680691972329c138810e800318f400044b781da132418091c6849309241238e4b027a053405484b71ab637dc0438d97060215143fe44b78492075c25b8d23086a3a3c265867a896f092425b458791f23da44514585891e286a2c1cbcd1a8d0b7607387e105ba482a1c5c38b16bd15d679a8b488aaf004c13345378c2e2832296c33d198d13d607a8323023900f60418031007913ce20b936b00fd13ae6f2831f1cf511ae6ab831f1a9111a61088e80879f0f3c2e490f088cb01347fb445386be093c434869b0d3e305c4f943eb9e4a3eac43b81ce87b3151c1af900d0a490c5e43a88dd062d097e12f870087a304d40769122878b1b348c442bf8c6e0afa1e0d2d31b7d0eee32f846a876f18dc3198b34868b0d8c50140258c72009218bc9c906f2273a188c6370c662c9a168c37d0c81011e02393888283050471342bf8c12222a15dc35f06c62872153caff065e29aa10ac6f50429009612580fc80030004012429b80022eaa138c00104e10a46000896c851700042e5426f80021ad2136c0010c3504060008100846f000413740998002026211ac00118b908ce0008caa84270004389420980024bf20f4c001258505ae00092988257000422941038002040a08ac001218903fe00080fe820f000429b40fd800218a207dc0010d9103c624e906281d70ebc1ec40d98be62e72060cb0b1f0a2b7a05ccacf1665028e45f846681430d7c1a2409b8aba05aa040c52d1f5901c62098b5c80cb030c07d406386be3c8a030c35f03d1011e31e8556807f15243f18fb50d3210743518fc10a4900f60218a4c807700cc55f4011826a2362004c35f054d0006004800100c6060c485400180121614008804f00a20afc0008c6517623c344ca854b1265000601e8011000200ec033806d00121af4051823713f600fc03785ce807f0024008803d00c605dc7868fcb060d00f6008803d007e006627089fa8003004415f806700da002467c807100020056220849480030afc0268c3d0096300c098804f1926002467c805107760064020801524ee2fac188831f000100fe15f80510776013400c804f0082002400a80371872323c66a8cf9026208cc1d785a304da1daa008c04700c2002465e80c10022018c01f80150c221ac4040843500ca2fa439784650ce9020602380610012018c08c803f23d20024031829b09c200545fc86750882116c3e3920919ad01962c185850a9615145cd80b91729018606080110012018c08c85bd002a0ef430c85830c22011c2e780650d22443403091b50b99))) (q (q (ReplayFast.packedGroup 6 0x4b9c52f865707063f0c52e80cd1492433c51840cd9f7e22747d58a310a962384869835b0a9e32da023c1370e62041450f80cd14922384518812d14ba1d647c38047147904de52f810525ce287a096c105143e1ce426f4121907222842738524820b041479a8a5c820b0d7c08289b3019a29242a38a0f1eb61fa43e9883b112e0802082c105019a292497181179486054451841058e2a1d6a066c0cd14ba1d6c3b0834d143e28c41af854b141e434c449888b10322e444098f5b049626cc13793b725c628f437d8a430bd6295a066c551211101de7c890c300ee191204ac29d1f22430c178904080fb458c38d40578f4a042a00cc04f009a3524235801900ae025403e8d42812b046402b804f009a11ac4674057812a355402b827f04ea358c057c3a30021015e17d801f012a355400c804f009a11ac6ab82311a9204cc0288d6b00ae342c01880af1a8612bc17f87ad1ac609cc00880cd12620dcc1f88d790b2e35a2057c019009e01342358d49026602bc6a9818502de358c6a5886701ea35dc09087a90f6a14b40da8d66815f02bc1d28d62815f02546aa82732249025600c804d1a9204cc18082fd1a86358c0c2818f02f2064c6a98d0b1a9635d443385a522261ea42a285c6803301346a480511ad6139400c8d70811f0b84008407da1d212ba024c231063e13f2021c4e511e500f62038455092900ee77e8280806b104c46f40158b5611848a2401180761d1c0088d5b03923a6a008c0111bee00540e08e9a802b00446fb80151ba206ec74d4015802237dc01d8e130152046c0e986cb02f2078c6cb4011802204640244011802a00d432c803b1c26045c0968dd106ee00441c8807d0f6e1eac01e8327065e010c50f407d809200ec7098117025a37440578015006a196407a8377010e1afc0a980431ed2093c32c803b1c26043c1d2808f0ede1f447bf8f2500fa204c9028a06811f00ec709865900861ebc3e683a5021e093c07a831f0462023c9028343020a281c17681930a2a085c6568816811f1fa441d80b900fb406452c818f1a45010e01e82e9012a0e943b78fe726b500d601d8e13022e04b46e880f502620ddc02480150526021c0628043221643f488f87bd093e1e543c986f90f561ed40a9832705d202541d2832b1cc600d403e40118076384c08b812d1ba2053405481cd015e03d400a8293010e03140088569088243f43c983950f6a023a008c03b1c2604b46e880150526004429186bf0f6e1eac3df803d012a0c9c1958e63044245640f081f51c9502be0a680a9007604b40e685651ba203d40438e1309c216943d487b502a60ce408b8337002901d618480fa809300540438d9701de01d46e880490f361ecc74d8153038e3e2a03acd9701de00ec7098087018a01d43ca87b7015e054c09b8f6b0f5104de00a824f0cb20534054803b0236072c1bb80ef1c2604dc0198087018a010c2d2803d05d20c9c5d687a103861dbc3e883a52339070e27084410416083c7a8876707de0f341d683e51d21005601d8e13184e1e543cf80150076384c61387930f0e0e9474381c3131a392c0968dd10f2a1eac01e83190b4a1be40a680a903960ddc07a81310f6a021c06280430d7e054c193849f0069070e13f8590806b1efc01a82530efa0d0c28987e51d2a206c26584e907e23a3a096c5b1022f00ec3a340f38f2a03563cf921a812b0c7c01e40758f3e012601d80151c2500f609890fe807711446e88e9b035206cc0da8df71ab63a34043803d1cc60c8c01d87950f261eac3da91e31b2e14b40c28e86807711446e88e9b036606a46fb81b51d1a00ec01e8e6300923a540a58d5b0546138436e80d5244e3a4a024c3231ab60a8c270813509ca13d474887af0f5a1f343cb86dd00ba035410c8e930b424a2201ec04f002232e401e8293007611446e88e9b035237dc0d98d5b008a012474a84e51d22101c20584051d263a7474780d5006e1b74940879480933a6c0da81b3002200f4130803b09c206a46fb8d5b010e11446e880f5082610247498e9108f649342b487930a460a0a01ec04f1d3606cc6ad81a91bee004401e8e950092088c2d080f30826103c204807480933a6c0d481b504ca3a6c0da8e8d0022012411340759d223a4c74783af012900f674d81a91bee11446e880f5036a3a3401e87ad095500f601d84e108a237442728e91007a3a7474d81b51d1a06cc0088075080e3a4c06a90e100fb45647254075836a06a4110802d04ca0fa4024cefd062d00f62058b3f0b5a28b201dce9b035237dc2288dd101ea01d474a88f90f5200ec74981b31ab61eb43cb808701aa02bc23a803c80773a6c0da8e8d0366356c01d807d009e012203ec07d01e7004465c407d88a2374474d81a91bee03d403a8e9511f21eb440281b31ab6021c022801107de105420684071d1e3a4401b83af01d61d9c2d0831503c2089201dc4511ba23a6c0d48df701ea01d474a88f90f5a20143cb87a90f3a06cc6ad8087008a004403e83ef082a10342038e8f1d2200dc1d780eb0ece168418a81e104460a4c616803b1a4501f674d8563244101d62288dd11d3606a40da8e8d0366356c008814b00fa03cc072807481e73a6c0d481b300fa00440798051197103ce74d81b31d2603542288dd10352356c7488a530b9a0fcc1ea85ae80fb104c207840914a501d61ee807f1cc6) (ReplayFast.packedGroup 6 0x485c9a684e51c59059e1978046811f19bc033806b05260b2c04741378c964d1207fc41f0d3e1aac1ec40b7a186105c7c882430dfe199496b84a52606051403f80b7094a4c0c0a290c30dfe199496b84171f22090c03f8491069e43048b081b90dbe108421280fb01fe070c01782f50539040e1b1835f008e2b54575892115ea3f8c3698caf15fd00e601c92e70ace00a4334874b0572405435c939b02060d6c1978137161a27f45dd835d0422011c1148e80826f0d6c1b1835f008e29b44e5822908d1040e197810302ce3d6c4fe89d9026e27a20b3cad515d62c340a88af482071fa441d810302cb2d245c090191735040e3e988970fd220ec442871f21a617ec4ed87771659026e1978327008d00e63aa856709a61abc31d87688053026c01c866f02f24b8c2b392f70df61abc1c98669017a42e412c864306ea41cc16982c71e7a0894147802902fe07fa01cc5670136405405e92e300721d541338a9f02ca2aac0818a8082cb026c9ce92f68073159c04d92f70d7202f4971803915962a8c54281650207145480c8545106e3e9440d884125e2441a04dc07901333cd40bc4079a74600e44e380790dfa1b9435c809b0ace00e45518a851596026428a881b020615147788ef31f76131c8908dbe813700e437e8aa3150a1ae439f8099103600e437e92e714e61b942b3809a8207409c557409b95962a8c28a837b204e2abc2a28ec31d7e3eec26391211b4d026654288372032059203cc0790ace00e4334870f1f3e481c269837714e6271c56593d715822a14385824f0afa194c04c8ab90d9e170431a833314221b8c04d81030f02107455784a70eae1d9407d4103909e20fc9e690090e060f2c55185112101026e01c87e70fca1c2441f8aaf2012026c5514099959624141998caf142101e633486fb00f218e42ee8eff0b6901e62b390610eaa00e45428acb0df62ae42bd86cf01322abc03c85e105be0f8c86184a5241a141493881450da101e69768391007229cc55190190d5a20dc17181671f6d00e638a803902064b9c4db835f00f226e44de8151037a129c4df41bd937205449cd89be82071c5406ec179012b0e4c51d40798e2a05e4973803925c626dc97189c506be48e41bb88b10dfa1c3c25f89bf0a8e13544458b9100f204541718c9f0686092c1364079866626b201cc17925ce01e491c83770072025408184bf1412037485e41038dfa48e41bb870f022a0b8c04d8aad0d9a0d7c03e80dd8c6e29ea04dc70f0dfa04541788567094a1fd491c853901ba026c26182c0812b12fc53440398a8e00e4538809521be42440f640958ace29c437e86690e1e02541998a00812b224441f889310aa1b3425287f505261b8c08a8095193e29b432991850b8229ac31c80fd14c6092c31b87088073151c91c83771832093c25286fd09c21104387835f037a437c4458b9106860b8c3528115046a1b7c5058103141a14dc01c85bd0a2225220decc19008e0454171935b0fa6225c8698a8280f34b9c03c81bd03da07bc7fa93b483df0d7c53341ed86be298a0dec56725ce05e403c81bd03da2a840a88a8283db151c1bd8c19049e437c448888b112a206c7d28b910a660d0c17181ed140e0464449829313b618dc3848a9d0df607bc7dc9159062507be2de85dd13fe2a6a0f6c515220e1ddc2b983cb083211c49e341bd94ce05445314079a5ce01e425f8aad14d22a6455486ed06f60d7c28a81bd0b7a17045538a7b097218dc85e8a08837b25242a58a7a80f305e414992e7013229a454c835f155a1b3403c85bd0bba402498b8aa680f305e431e81790ace4b9c149809914d201e437d8fb922b22ab4366835f15321f5c33493970d222a9c73b8fed03de22445118167907e059a03cc2930df63ee48ac856701322ab454c851506be1f5c1bb90610d064e5c1888a7b217a3f6c2a58a09112a1b8c299807882cf05e437d90090b7a3ee48ac880c8133159c3eb90610df61c3c2118541037a059c1dd8ba90d0a1a0c14583e11f7207b404c41039fda224c42a86330ca6170438484cd24124b22080c5c113fd01e637d85670e1e11c434286830af23ee497981d707c2113c22b828b03da4d5403c8101039a040c04c41f5a6c21c720bcc567162a074c0bc8ac703c70cbc1334179897e05e497381d315e62b4c9e88ae9123605447f182bb0da632bc57e417983a6159c0f1817903ea12fc107854b0975083e1af8f5b0fa6225c94e837b1832434c5178caf166907d60f1835f03a6159c0fa8aab0a7215045408543029a434c41a92cc83eb074c1af876105722a7c0a88a8083c7074c9fa89ef0cd20d7c4eb856702a2279c3b08f5283a71d842b3807283871b8c64e80fa82f32ed416d4165a7362aba09bc15113e104b6096813706ba281209bc12d14420ccc586412d86c60d7c25f941319924e7c50b8105022f1b3402341078c96106c23b844c820b18dc32a87050a964044449888b101e20647838abd1fe2397c399815f05421a8442f4047808e033452e87390ed903360668a1f06be0414524815d055628c4869888b1e0e2e440838a5f0abe14ea083c0cd277a287a082c0cd143e28c408282eb14850416023810514be0ae451e8a310c6e033450f92e308a626ca082c0cd00c2287a066c0470e72238406689b302ca297c7d7838f1e3a041c1ad836d0dfa292408b8a5c819b)) (q (ReplayFast.packedGroup 6 0x1b45d4893f03f2254a012d26700d201b4012895912f607e629085151d8100964ce804f004a07fc0fc86cd132223148498902804b499c028804b0c4e4d2c012893e83f3499c4ce81ff009e39d47f188f3117608444ae405381461c1407b800f00860144027804b00a6255c9a5893d0832108c091863712fe232c4d386cd27ee006465f8e75054a224a029c00f0086014c0fc81191b5507e602982fb001e010c75e80511d760fcc02580190192013c73a804d1bba028c07b866f008200cc0978c331d8e1e6c3d08f8f10462de47a890fd091a3b241178e010a9618dc0088ec50e9219f4298815680a7003c0218ebd00a23aec1f9804b003203240278e75009a377405180f70cde0104029917703f236ac019812f040e1234527881f045e08b43c380111ca2495413a8d2e840f012c00c80c91d8e081c3ca90fd1c02152c8678ec50a6225dc49c88d4840f013491e8ddc83f3003c0218ebd00a23aec1f9804b003203dc33781ef03f23ae426584d108b107be064848d103a207c7c7878721fa495470081771a5d014e010806d1b46394402983c91d71014e0278e75045a014475d83f300960064064804d1bba0ebc0f78dab03f2014c24641f9885e10c476281911a5d07be1f980c90b1d03de07b80a2837b012c00c8051009a06f207bc00f008603da0ded3a51bc503de0de80510096006405580931782110407b899d0abe0c6c0dc40f78126012c00c805101560a8c5e084410ad203dc0ae8123246906f693380930096006402880ab0546239407bc8cb070222c2055cebd088a3aea007c00f014702ac5ed409380960064028804f1cf2111473e400f80a2010c025800f0126028c4ab8bc1003201340da81c1208a03dc0f784e10ab225fc2a381bd03f211146f38e03010e169407a87a90f0e1ed40a9835f1d5a06541d941f9934e1b340288ed70ae2085a0f7c971134e1b3428a8216814712fc02188630086024c05141b98442240a051c99d0cba1c3c382801b004210ac0518965127e276c4ac895d0d9a106c31b93f711264b1c125863d01f9028e4ce8715009601440128937125624b449986eb17820f4c76b81b5060e41142b88942804b006c010842b133a0144012894112ee0f4c23a8ed6804b19744ce870f1fea3f8c7c4895313221a6c36988390ca2307c01289888127003c021805100960b6c9a584230126159c4d3893d12fe3fd42b1897081270b6c9c985671355003e021804b06ee014400782db26961064211939301262694414889d1efe25f418387770ac625aa049c3770096014405185bd2696108c9c9865f01261cc40ab88290dce1b3444f883f0e0614440dc892d060e3ddc1b589db029a07bc81a9358837322747d587e31e120ccc1af88d5254224520abc97b126e1f8c79d87370dca0ec2007c0432726003a055c0432725003e021804b00320ddc027804d041a397c450889f113a20fc0558157001e06e42228de71cfa0c7c48241b980a2013c02682071209003e373884d0caa1c1c021804b00320ddc028804f009a01ac03681b9001e16f42f789b50cb62f84112844507fe336c73c8207046223dc453863303f10896028804f009a3b5c6f38e7d09ca1aa2007c6550e0e0144027804d1a1216dc12e89830af618cc00781f91bce2be473e41f980960064028804f0082013406484450886378c73c820710c204cc14f88d683732154021804b003201440278041009a01ac03685a1079e40942f785b3026607e445481b904323b5c0648a270ef61e243e18043009600640288ed70192013c73c8535092e1dcc13a8f051a65086622285a31cf906e60dc90f083f3170443281b9888a3bb20abc0ab06ee397c44e8fab114221344d289891fda06e40ab899083730d6c028804f0b6e196c2dd85bd0d76164c0f982fd061e011a055cbdb008645dc0558991065e23ea055c0ab02af010c0ab88e51189055e021804b00a22f040da904503821bbc32a8377074a055c82a86d70daa248494f804682af0ea437783770bfa226c1088902827f07e488e8c2881570ddc72f889f107e228405585bd097206e2055c04311ca0f3c377857d10aa19540258019009a43c44da85a7204a04fc2228de7063e22c41998043009600640278041009a02ac14f81571876307c72b838b04ea34d2106c37712a620a444e8fab12aa254c366820d201e24aa106c9550a9624aa0dec04b003201440268edd1bda3ba47028e41088a442a021c1bd0e2a1d6c021855f00861d0c4ce81bd0e2a013c020804d0ec219bc10c8565044a22b44c8897b12ca240c4a985470dea0f4c2718fd1270e250c23f8479041a20e441d85170ef6215444a87f70a1a41a42ed4225808606f410c8565133a0cbc110c6ed11e623c447d88f507a614542a389428433159c021421792ae413c49e41bd808606f479a875b133a26542af897d0aca159c4b589550a2a205c23a893a841f25fc48a8389117907fe027804b0cc20b1a0f7c051009a1aec28541ed8c620144025880f109610ec9a1809d05922e3a0decf35134906e6199832f119d010e025805108ce010c79a895526ea2d8c49f81bd122206e424f854711e230044a941bd803a012c1c8815b03fd06e625f89408087012c028804d0b064dd40278b970a0e35bc0dc8ed509d6010a0dcc04b00a201342c1804f008211fc2b585711db62ee40c38d4101da) (ReplayFast.packedGroup 6 0x104021809b133a241401481b880871594232404180d20102010c00f0d0a01a41b784b9216a1b1c0108041a44e15945cb4021804201b41e4909a807f003c0338051009601b45d4849480730c7c736401b80a2013c01f4019801e019c0368019092a267401c80248033006c4bf901d135600640078471008625c425289a700821444843890d0652239a021c00f003625fc80e89ab0032151c0288edd009a37b423884e500832c1c49e4019a03a26ac00d800f127a01044c586d30031010602188e7004a40744d5801b12fe010436689a6808324f431b80170a8e003c238901100820124449899b0b7a203c4d392690dd243341e24049801e11c44c3893d077a306c8084043934e0ca4486404180a2013c012803f8bba16da00cc9ab12fe151c4c5906911163e94449880f0af622bc025801908e2019c028804f009a01ac036841d24d24a6c80c8495077e030c4b88f91134e266c2f786e90b8216cc6108e830266012200dc01b0aba0072012cbb5001d0076813801b801e019c0368494801f01440258043001e009400d801d007e255c5e0847d008215640288ed7037a01a4036897109ca148477240418086003c01280510096007401f89571782006c23e81bd011e00644bf856909c2057c69a893d0a8a3ba40c8934d1b6d00fe0128043001e006c047801d11960964025801900a22f740f48161127a25fc318854502be223c38c849f12e1007601f8043001e009400d808f00a6022402080ab003a24ec321809280830b24324805100962f7402083770c5a2284425934301271db449d4089807e0224021800f004a006c04787150c5e0c1c04980ab0cda01041bb874902ad02ae058892a8127022438a83070086003c012801b230200744964053807e0224021800f004a006c027804b1e8e024c31780530096013c15e837700a210e400c83b51cfa3b5c05582190bad024e021803f04b2013c025932f0c1e024c0288439127600744aa4093803e01ac1ba86d9051100fe0448043001e009400d8649011e22f445a801d090a151420e803f11720484463837503d90226021800f004a006c04780f7116a010c0078025003603dc091809300a2012c5e08441011e00641da8ce71dae111c04481698a9e12f2044c64900960064027861d0a5e4cbc39682c9127618bc04486768247023c028804b116a24ac211928281ef010c00780250036023c00e80b10aba0b6a058c6310c92014402788b9090a39f476b80ab059219dc4358f070d0223c2055c649009e012c7a382bd128a0ddc7c985a31ebd0076021800f004a006c318808f009600640de8093083611dc67380891f52007418f88b081131924383886d10d62184783808903ca1a043168f3b04360df43e48256803b010c007802500a2012c5e0801b08ee024c0de8631011e006402782c9059e0af41bb81b50c5a4114450815f02620e9c425801d1d5a4b0413f80a38912395a029c933007e25da00ec0510096264c69a401b80a62684028804b041a014c4d0801d0036007c0108775014625e449a84750a8a40ca051c15d0a99014e4d1801d0036007c01080530eea028c4bc904d1269028e030819f12360d8c0ad929f11b5014e16d856305b6268c027895f0aba25e4030918d12361b540ad821f11b64a8c850404180a2012c0919282804b003c0218041004a014c0fc894c80a701cc2b280530aca0014028804d036a159c6ee8ebb1f9e3b02029c00501be028c025804d0ace072c1c980528147037c370806900a2012c026806b00da05fc0bd81c108be02c45c340418086003c973802500a2012c00c80ab00a2012c5e0899d0146263c48d8565072601044af40a3809601445e081bd012611f40288ed700960064033806b0aca0e4c00282e100223f247724053811e22e2020c8c305de23f2012c02500820dfc47e4041804a0ddc4ce806b00da17c41bf899d009e012c48181ef11f500961bb802500a623141bb802500a6230c05188b9133a010446040a385b6156c2b088bd117622d44cc88c480a7048c0b48208804b2674028804b00d601b401280530e2a028c2f880f7118623042e180191dc23bb42228179117103de035899d00da028c2f8804b01ee081c00c82a3012503de1bd891a81470094462837b1241014e0128053014603da029c053004a267400e801b003e0084035806d0be2083c10381f90ee9081e4ce82070b8607e44a2420f80a2012c45c88c7041b2f743b6420786ee013c025884883f3159c16d41ef8b862122029c02500a603de459808f1235014e012805301470dec4624053804a014c4ce80a3008301ac03685f10081028e79a899480a70dec461404180a2012c2e18727003100961bb870f024605a4335825901f9003e02180510096003c07b80a3004a0104029884703de07e4091934b12a60cbc47841f98ace23c445c8385122107be7ee86bb21a1014e787804b00a2014c9a581230846083c0f789251166195c38c858d122507be025805100a60df44d387191fea25c2029c957070622e4091816903dd010601280f7001e0104029892a83df084c1be891080a70144025934b127a048c1c188b4808303dc0078043108e159c49540258086003c07b80a300a6499c0fc80250cde014402780410096013400c8ddd1d7a39d475d80c907e607bc2468dab104200cc09782310ef907e603480510096)))) (q (q (q (ReplayFast.packedGroup 6 0x3cd40fb886d10d63eac2d4817303de2b8c8a081bc83df202c2428631271a3cd414981ff03de35b40af8abd26de152c57b8013025907fe24282931d5a09e40f481ef8152041a0b9cf35271a07dc4368fab03fe12146738ceb0c620a4c0f78ebd0402106c430833b06823ab47018279030205cc0f481bf17fd0806318837d03f22daa0ffc6310c92192c0758ae503f3152c7f741f7890a4e341648fa92686192457281ef152e0de475e41ef890a33b479a829305920ad415b8d6d03d2057c13c82911d5a10640f7886d26860d7c07541ef890a339c318870b101610ec2a1854b01d6218419f8e0302e207045ff40eb8c92192c5b5401985260cfc1a08ead1d7a09e415a81e8800b4e3479a82d709260b4c16492e307262c8400c81ef165e2b5c5a28b231636001423e80eb026e19e431590b70b7a0134519835d03ee2ac45a441f78a864e5c80d8273078e014c32340eb968a192c597841f10d616a422483d301d62d020f7c1ef16aa2d945ad899916d107be14982c908ea07bc5be8b990a8a20cc13341ef88ea18c4325813710da21ac40585a903de22ac9b741ef96de17ac5ca80eb8ec23bf200ccf3516424b8c9c6801901d6152c242810303de192c1af82c283df12142a581ef05d60d7c1dc82c3111618145c88813151507be242854b06be0ee4161888b0c0a2e444098a8881d74b8c9c689db01d62c445688547093e0d7c1dc888b1f4a2e4429281ed8c16204c53b40eb8c5e04dc4368fab002633241f3872b1451006600c8ad3163e2c5c595849f06be107c1ec91730daa0edc0268a2e8033040c00c8b5705d62d4200cc637003240448b281ec8033106c23a86370a960a4c449888b112a203c40c8fa5172214cc55e815f00320d7c226860510262aaa00cc54b0c6e498455e841b08ea2dec3bb801926e611342bb844b23ba19443c780ea83db1a740f6804d12de291a0f6c6d30d3a25bc5c441e99a6a057c6b641e59302224a0e8c41b0c9618c440788191096217421d8ff1052e04da0e1c6ab039d040e79a8102837b004c50b41b9865e29920b0cf351619040e25f810282b31b3428a904e82070564586816115ea3e2441d88950a92138408190d282b305640d38ff502c1069e1978a6882c305849718aea82c34b8c0b04179893a4cf20b0c32f14cd033636a86cd0aae03320acc0dd097e2bdc586815925c62bb20acc62515c6055e2a28832829b151c100413f93960cbc4db41238a22413a052c62f06c645ca021d013154d009e33293b08047009c01180a50085022e045824f049a4e2a090c62f06be0dec00482cb02421fc443683ab0ade4baa090c35f07d503de32d85e3043a428a05bc3e3016d02ee174834281634e2c29440ab8a8e1b340fb400d801a070a050c00d09e5024e00682dc811f003412f4089801a1792040c00d010101fe006829480db0034134406b801a0b52034c00d1625019e00680ba80c700345f84053801a32e2028c00d196d013e0068232809b0034657404b801a327a024c00d1935010e0068c9080830034300403f801a31ea017c00d18f100960068c7480430034017401d801a01fa00cc8810a5210744ed400f88fa0d42006cf35003a003447183271209003600c801d001a0df41af800f003f0e1c0b3400f919e240c36a82e70dce4272006c00d0032003c025804d003e0ddc1c08383039612d447688b104c6008200fc00d003a007c2a1800f00ce01b42a38a230a7a125200fc01d003e026c467401f80321cc436a83630e3a222c78388291242240c00f8f9d071a2312010c04f009601b416381ff03a1007600e8021004a00640078067009e012c036837711ba0b1c0ff866d09310096012800f00ce01b424a865f1769009601080251ff6003c033806d05ae126a012c01d00321cc41ca8025003e23b2012c0250de60ba401f88c7078622d201fd10f06be2f6a012c90511621cd431b88ee8043007400c8731001e013c025836f04b223741ca8bdb004223b4458835f1d4639946ae87ed05323a12010c019003a0964398839511ba007e027804d0eb62e8200ec00d253d006e3e28e42801b006c52d800d06da4d5c00c400d8036003418381631246152c487401b801a053400c800f00ce0144027806d06fa0074012804121b21f4c4528f930042006c24c86650b761b9439b401b8e62014400f803f003621cc2ea84b10f06256a020c14d0032018c471403f84b20b5c3308ffa804326542a38020804b00342a19088804305744bb401d801a150c8458021003a0c1a010c00d03520dbc2a1908b001e01a403681190342237c1838555244e459a006c15b02ba00340a680191e6a008448a806312f90086010892306d64efc476402186fa02843868729107625ac2b18024801b00340ba8021034e3b0a010c01902b60e041be88ec801b056c52d815d029a00342a98019008225f40ac88f4801b4aa41bb8021001900969f0802480431f4c4528019001e00fc7c989770c5a3bcc0108978807f1f4c45287e91076149a006d2a906ee00640078067009e012c026806d007e0104021872d1cfe37ac6b98e3f0262003474b868b0935010e00c86f305d20d2a020c0a117b500fe00c804f21b22354845836f12fa0d7c2588159068e399c4b9813f040a3932012c0a112a90086028804f0d0a16da00cc02126ea0062010c019004a003c3aa8021007e) (ReplayFast.packedGroup 6 0x3ab475a83ff006236840978033008a32d43d08f51096e08c411c823d1c9e39b47438eb703ce16b459f801504ee0fb415680fc8093023475380910092358c0688dd70062368407680a31c3a4a543d08ba30f163c1469540a38122023475384072441024602480d1006e3ac46eb80911d4e13942208d63006236841ea80371d620fd4753809188aa3ad2024ceb500923a9c046c0371d6203446eb84e5007101262318037009206cc801404981b607ba01bc0371d6900f6241921a806f00dc0188da101a2375c1959120806f00f401b8ead01a2375c0188da101da04bc022877f07de0fcc1fc8ea71d4a13c473484c30ce100f601b8ead01a6387401b8ead019200ee0d98d62806f00c46d08413006e37f401d81d7032e237c220808d1ac6031407990fc807738740a5841301a2375c0188b391b4100de01b84e1007300c46d080d1269a375a01bceb5035200c46d080d11bae4484209810f00720c7c0738eb71cda00dc04840398552043a01bce1d000a00c46d080d11bae011411e8037027a3a941fb8038806f00c46d080d11bae01141fe823d027900c601e817301a2375c07a8037007600c4752403b80763ab40a480d11bae132c75892031d6a00e611b8ea6806300f40c18d2b0062061c759803701a2375c07a803b1d5a03940a48147008a10d402487891d6a028c7588413003a033c099822b17ea047401c877c814700ec756803d030634ac0c38eb3086a03940a4814701a2375c022813524060fec753840708aa00740678352809310d401e925503ee358a01bc03b1d5a00f43d48787006e3ac420984cb098e3a9475981831a5602140959224806f1ea40688dd7026a01246b1810d1d4a0fec3d888310f9e03d401d8ead006e10542038eb71d4e13940518a7f0b82146a01bc0d11bae04d40248d63021a3a941fd80370f5a00f401d8ead01ca051c022801d02de08ac7a8416f807a0604095c0cf1d69043601d8ead081a49b475a4049807a012406181808093021c0688dd7026a1eb43cb87a901ea00f401d8ead01ca051c02286dd0526043474380491d6e43847278245003a10342038ea51d4e00dc1d780a316f21d8c2d08e6d03c2088a086c0d11bae04d43cb803d00763ab4072814724ea39b41eb8eb7080608ec0868180807700f40c38eb51d6607e46b180c9037a37f4043816f01a2375c2658ea5007604ac69592250f0a1afa01dc03d03f2358c291803b2422060201dc03d02de07e46b18149088211142b48ea7036a00ea0fcc03d03ef06cc75a416f807a061c238882a829300f40b78eb501a2375c6fe80f503ee052475284e1007a07e475381ff030634ac0428eb31d6203446eb88f90f5220ac3c38407019e48920ffc187007907e66fe80d103ee052475283af1bae03d475884e1007a061c0c18eb31a5610d447c91b111fd07de0a48ea5007a131c28e8eb31d6a13c4753816f030637f46958085086a033c0f4c14f244905262658eb5025634ac75884e1007a05240b9840d007a03446eb813501ea23e43d48787030e49b47598d6311464d7a0dec16f007905ce0b78dfc829300f40c3882a8257060c01eceb51c3a04ac75881490996131c7528eb30ade3ab401e83fd07e23adc5fe8ea6807b04ac7588149007a38742638eb30ade3ab40708413003a08ac2658ea5006e00140688dd7026201143be879502563ac470e84c71d6615bc7568413000a00f4046817711be358c1388dfc807300e4753412b807a04ac70e403d9c3a05cc0de84c720063ac475a80d11bae039c0f484e5007a3a9a0f7c407092907a669581e91bfa38740688dd7037a131c75884d11d4a0fec0658131008a16943d687b123f220c419a851a83d305ec0dece1d1d6606f42b68eb0837b3ad40a484cb1d4a3acc6958435033a06fc6b192550f121fe492885191d4d00e60688dd709963a941fe8eb71c6200e2002c0cb000a34aa0c0c1831a55034675a81af01a105ce1d48010829f1e243fc9250825715b40c88eb281a3071c46640bf81ea0114069915c811b023406b80bf01a2053c31e849281a3096465a812b01a2140c24940d181ae4c72002ccb501a603440628ead1d0e358c135827d025600148e140bf817e053e22d8eb4827b387409e80330ef21e743b587a7028a375c0768c331bae387409e83270239033e06780c31d5a49b46b140eb8cde053a051d20308da139421f4019883e127c1ec400585ae124c79a938d000a1d7405180eb00322c2c56f8b091f0e0dc42a78af280333cd416b829302e62f145b2865508ea0df47758ebd1ce20ac415a81b50382227473e8d6d03d238ec7018f2504ea309c00c8e570f2a10b43df90ea82e70b5c0b98b6707862a420b9c1731126203c31b854b052611d41b88abd013a07a415a82b31d7a39f41af83791d5a09cc0c681811cae38ec7018c29224e47720b9c63703f103ae79a8b45168e2c5c569835f06fa1954738889d1f560d947f68a2f009a2cd2051d38d1e6a0b240b980a31126222c4258f07172203ac5688ad70c5e04da075c0eb0c5e04dc58e835f277903ae0758b4d06fa39c2051c173271a3cd416b8293059206f40f780eb169a2c6c1be8a751d7a39c477582b1056a06d44508e7d03d238ec425827503b2076c051867883df18bc76c80131992289451a871b026e0df434c869f22f621aa0decad72282004c50a4173a71a)) (q (ReplayFast.packedGroup 6 0x12404981190dc6129483f80550a3e4dd403680ae81272bf49ca888b1e0e1c42024c35f0142012404940a18a9603ca049c35f01e60d7c0208233009a2c048348893101e2b94369863324c20ef409180d2809301041af823306b601249cf80d88093004c585804d160203cc2a586d3201e222c7d28893101e18f408c901915de0124238849124d20ef4069851f01264dd40508fea8093013458080131616197c08c86e300923b8c0f9830c80930ef406988990a3e4dd40624041846a08cc1af835b0082026407982250c06124c052809915be4f94133815915d20834536822914de084473e404186be03cc119835f009201040bc84bf037203c456e41b9a122224c407854b0c6e1b8c0ac926115ce0ef408c8db082f301041af84bf15e90106024835f0cba08cc02081790aca06e457087ef009506e620e80a50c6e074c23a8659034f20542c0417986be08cc0248041046e0432020c6cd27ee222c7d28893101e152420e835f0c6e08cc1ad8777008203c456d926102f23c82078c32f0051010605286fd0aca03c40dc87ef00fa0102078c88b1f4a224c40c841d08ea196479080f108910126119835f0a22069c101832f00922dec532420386be08cc0d3865d0a222dec57087ef0096080c11bc04d09da2bfa0d3c4bf15ea08e411b93f5034d08e612081a6846f12fc56e815915cd08d6009823386be0d8c0b3c1671401074e2a38f7f1f562c1479040d581aa1e220b1c35f057e4242016cfed206e00b20adc365113a0d8488088351e5104360ad8b83021a2bac0e98163008e0e1c550416382b62e0c101810d15d6074c1b7800527ca08cc4f481630dad08ce0868aeb02b62e0c0e9916d16ea30d45504203821a2bac1af81d282b7056c25f8b6c82b7043457581d306be258c4b0854702b62d4c4ed863704062dec869917303b2076c2888893093a203c9309373077a435484d8331008d058e31b89da82b7043457581d301ba00a44f48f5b13c2276a012c07d004904360b18b6d03a6056c973929f0219058e1a681630466222c7838b83277e2a82119c1d3253e28ac119410d945604344458233a022276a086cb830a8e3c1c08680ac84633dfc7d5814c8457177411541d18d4e0742028c54f00a105ae0b5813e845f0154116d16f09b908ae32d86390dbe16649cb915925764caa055c547093e3c8441b881b0156441c2878a788097159437e870f094a0454006804b07be220c23740f394c60cbc56a40eda6ea001204ac0950706084a02ccded1dde03b40d181ad035638147628d75010e03cc6dd813b01f60df402c40ed8cfe071c0768ec4844f03bc7f492d0844b040c56942239e6a4f0a051cf350145037679a80dc82cb3cd40b240459e6a0112096cf350259088679a8798843f3cd4185421d9e6a12a210dcf351641086679a89f6842f3cd44e642139e6a0be204acf350129083e79a899e841b3cd49ec42099e6a2eda103cf351fe5081679a8ac084033cd453941ff9e6a2aba0fdcf35154507e679a89ea83ef3cd44b441ef9e6a259a0f3cf35175d078679a8b6883a73cd45c041bd9e6a2bb20c0cf35173505ce79a8af682df3cd45b7414b9e6a271a0a4cf351529051e79a8bba82833cd4565413d9e6a27f209bcf35170904d679a8a1081033cd4525403f9e6a28ca010c03f04ca02041ac842708520bdc0104131891e0eea097c3c11bdd04ae37181190a9e13640cd411d8136200a087cf351ef20c2a086c381154103f62bf8ad880e711f4226844900e6475a07dc0ef1fd2042a079c185072e001202cc3770e9e016408c92aa80b30ddc3a792ab094a06ac09383770e9e1b8c8438e350026015427c84f7062e17b4029807f098a0162076c39f1c81039e1de935081cb004c02340d38232426c00b84d681a3013402140a5820604fa03ec2f103f60c3a03ac6e300e901ce09b90970ce500ee01d8140808701cc55a80431572039c06940438086029454d8073156a197437e856525c61d4c55b807d138102960528ab901a2010e0218aba81a3029455c8ab701ca2a9c9fa80d1151903960528ab9156e3fd453e40d3a7462aea052cab700e62ad49bf80d280e73cd455c807301ce2aec2b28a9b00522a342af8aa7093e0294076407380e60392076c013141501ce0738abb064201ca073c04301cb3cd455c40db8ebe0012021ca7d01ca40444458f071f4a041454680db154e010c8c6849d15363cec2b18039156503963668ab681b704149cf8a8c80fb01f4069c333141501f6366837700522a341c88a6b06be1c3c371836f000a1cfc069807d0c6e29f2069c2e301fe03ec55384ad153603460ac8a7c819f04646df40c98c6e1ffa062c06d254d02fe2528234816f096414686130991028e04d8345176d025659893f91699024631e828e811b0e94002407980da4c9202fc31715990176378849f20b6222c38f85f50bf63dba01bc6df006d00b63678ac480470dbc0114027805a009a024c09500f1011633781d280771b0414d4039816e45fa01bc3c701121662019c7171d8d00c618e8d80802b04c405f4005802a00c40028e1c80633ad401d80371d6203446eb803909ca3a9c75a84e1002a017c02e80311b4204bc06480c71d5a3a1c22a8ba52512130433785a122763adc9848f7a802b03446eb80311b4203b4097810b006e3ac40688dd70072139475384e10092) (ReplayFast.packedGroup 6 0x6402480a1112a14cc4458b911f4a22443ec88931096206497380f30026192c317801b00120c1490282e713aa084c007841f069201440394049a5ce03cc36a8013001326bc02488d311a2002200cc62f0036086c00c869d0daa004c8b98a2880334b8c4ed821b25ce03cc00c801314520ccc03d40c1a5c6276a00fc15b003d02e61c180a6803f03040798221003e03040798a0301720882060c2210e620dbc06041439a224d3468a40e78a2a2522072c9271252221a03dc1d9008a03940d38b9316b2074c08681430b7a16fc5c58b2d01ce01ea0e9c0e5034e2e4c9738af503b24b8c4f8801b0b3e2ab20d3c0e5008a0764973820525c6069c2a381e4834f069c288862f0a8e074c23e9362834f107c02292e30c0e159431781d308fa069a102c1d925ce0434022862f040a2b8400d80d3019a4df2102c62f003608120f2c94f15c2254400489e481cb01140ec820d03ca0392115c3e702a22c620f2c10d03ca2c640668fe283cb18bc066869681cb198c37d804503b24b9c57a81e506c203920f2cb2d16b218bc05681e50e3d08161f3810c83b306042ba804503c211dc0ec81470f222d84086856510ae3baa0ecc04503c215d40c086fb0cc60834086849f130220e480941c381621c720b3c36720f5038e0718204816f0d6c05b4133a6ea3b1a08fc0f526ea04cc889811f010a1ea4697879d030606246d58c3101d9056e9508098824303cc49389290242274208ec09d03c501ce0ec8072804b000401240b986fa056a04dd26108ea0ef49ff85788133024c10480b1097e288c2a392e70132026c38e888b1f4a2e4405c811d03ea00a413d81c31e4102e61048093097e288c2a380b101321c744458fa525c6037405c938704f5026e115816681274aac10480b10476288c04d8fe31f0e152405c827b094a158c01c93751de603c4049423b841202c49cf933504f602e4805889d1f56404404dc09b14060ccc541422b81360a1202ec22b00b903f633780fc81b719bc06d40918122017203cc07900b90316062805c806f00dc02e40cd8cde0332037c06f00b908e64c3805c846f239402e40018002017210dc66f043508d63378b288467497402e422f8c2a0172044c08900b908a633787a28007000c02e42258bee017203fc07f00b9088e2ea805c8433117402e4215a65a0172107c66f10b10836337820c8407140c02e41e3a1760172027c04f00b906e678f805c833f1a2402e41798cbe01720b6c65d00b905ae31e805c829b18e402e41318922017208bc48f00b903fe347805c819312041df843681631b5408b40a7a5ce029c10c40a3865e04f2007c62f0a8e003a04cc01b041101ee2a580c880ef006c7ca403f809200fa012c36f004901be2c28130806f01ec01b405d80ba01bc971807703c6270a03bc06f00ee0d6c04c816b029a4b9c0518a6f152203fc055c1cf0fa601b2051c06f00ee0d6c04c814d0146246448b8adf015618dc07940ab829a05ac20f854722e61c7c25184a11126222c9828fa5049a094405840a386b6093c40987d3112e05341bf816b0a8e3064869836f145d01de0a693e5014501be02e826700de05e42f6814d094a05ac03b80ab0a8e03da055c88b1e0e4c3c79d84b300720ca4548407780ee222c78393991e76193c25980398ac600e203bc14d212228ba037c16b029a151c0b6806f0bda0534049816a80df0174055816d0a3e1474026807700de05ac0a680610bd905e613386e721522b22055c0ab02db0d9c0a680c1803603b2055c05d015617b2037c14d217e01ba055c4a502d6053400d809300c2067c99d8ade80df05ac060814c80bb01bc973805c80df0174133809900de02ac28a816b029a3fd4375849f0d9a151c00d801907b208c44a589470bf6210c43f873b01f102ae1978a9e80df05ac0a68ae901562b7a02ec16b029a151c02e8b7f00de0e0454f405d82d60534023816b029a151c5a3801b00b905ae133832f155612fc0a6939f0a9e278c548849306e22a020a6c22304cd042e37386f10219015e09d810b0f36200402b83fb0b11050e23e821510de1432091c3a51c4103de00d90de81e33c3c1bb92e72542150c95582090a9e01bc511408188aa13fc2b4403f807e151404040e3951e2a741f38aa881a704340a08aad07ce2a4a057c54b0a8a0872056c885030215142ba402182da0082053d37500360da400240a380360012050c01b27d1024e00d823100c222745a1406f803608c4071406d907a225c0a6405183b6122c2bb404780360542020c1430075006e02080a32542006a020c01b25420144020836300920d8c02386cd201e222c783804100360d6c03680d90dce43941aa89b080db0d8c02386cd201e222c783801b1e1e0ddc05692aa80a34b9c00d40498a96083a020c01b06b6014200dc2330dc60464026801b094e153c117401b80360d7c119804d15e21b4c020901101e501061af801b0c7e012200dc0490466004c1af80f30036433c1c08a6e803701b4049863d00920d7c0798233009a01041ad87e31e764eec536813f0bc242ec16b80f7014e062c9ba869300de006a049c35f01e6012402087e3277604fc16b9375002221f41cc873680db01049ba854706be012403682330082004c026809302321b8c1ad8cfd1de615a400080f3004a1f8c26e80552776487c0b5406d86be08cc0208013009a))) (q (q (ReplayFast.packedGroup 6 0x21c29680f50f6e1ee43d58797177e049402d837f0db900de000818309c24dd400a8e011bba3b14697808701ea00dc76085870db500de000818326ea34bc270811f09e2132c2a288a31d76053c75c402d8002024c98681a906de04aa015c01b021d00a606f84c30025007601b801c804748ac73481cc803f4c7411b401580024dd46b3400d82321b8c20688988003056c04c80010012029425f801514e20804014801f14d2299447588e90d9a424400d917311260d5c25184a1001900560008009014a0dfc197802303b6058400d800b097e00548698893101e213457a841d0c6e247c48e832d0656046417d8103009a0dbc153830d019207cc8ac81f10b26363410885d8804700240008161001612fc57a8047021a129400d801521a6225c3f988950a66224c407863702321b8c0b683ab01360b24570816b0046012a00ac54b0a8a05ca006c08b2609000604c81190002006c00584bf0e1e00341978379001202b431b90d31126222c4078b911eb602ec125860b0056011c08686fd022a159497182f305e205ac026836f009e27d44f280c916f645cc00a8d9c805700341bc800100360cbc25f80ad0012434c4458b91017609547ad908d0132046417d89f1009a0dbc1c980dd171636645ac87cb2751009e8698f5d1ec90036000801f000200340148099003612fc069802701c6034408c85c1005a040426685110d8e4cf2013c001004e151c7f78893101e00a400d800b097e003406986cd1f56026437d8049151245cc24e800916f643349304027801a00a4000801b097e007c54c80d315160564004401f8c6e0022006c029000212fc971800d137e2a2c556816300110036005816d116e0ddc37e870f0132045417192e30052000400d800d01562712006c0010a8e1bf43878099022a0b8c00d86cd21be1c84449888b102a203c5c881cf068600244dd85fd0c0a182c23a8975157900061048001003e1bec06e80270019000600f870b001605b425f870f00520374004816b00020824025804d06de081c03e80430056013c12580510146194c197818102ca079c20e932710710146197814680870464034401f808605040218149003e12fc02181ff00a2002200fc01f008607ea028c47502ad010e1978009003e12fc08680ad030205940f0849f107211d4104800b097e06041b7804d03ce15ec31a8c37111e047409e401f801605b445b837725c6159400480510a8a01640a5801f049e196402e8043085a04d2021c475094a1c2c02680430af618d430688110a660ef4865857280bb11d425287e70fd22064299917d26ba15ca02cc20900164b8c00486fd0e161c3c08a82f100b2017411183cb0146093c19781e103ce196430687eb22f9016697180a30aca04643718b3b0a221bf43878115001605b4971873d05d2002445b837700a21514270832f03c2051c23a86f7042215cc6c78845269a1f6c1924051897e0872012c54b0a8a05ba006c00b0e1e0004012800c80931454375882710fe441c38183cb0b7a08ca00fc0290291006608c8098802b128c24f882c80273b4469d84311dd5003e333832f03f5002e00982090012002c0668105019a002c00f801901b2006c9f4888b1f4a224c3828547002a0022005c01f0032006c00580d90c92036c00786990daa004c1b48a19007e1dc2007c01f0036006400580d9001e0114277400f8032007c00580d90092003c00f8019001603649c682d0801f006c9f4888b1e0e1a043ea86f1001e019c54c40498032007c00580d9003601249f4888b1e0e1a0454540498daa004c51b404581722372007c01b0c5e464403b8aa88017006c317800b0a8e1c7c449884b008a003c32682cb26860022022d38d003618bc2a3871f11163c1c00580450c924e643408a70808b007c9ef801b052618bc2a3871f11163c1c7d28893101e002c00c8ae5017a002407e820f25362bbc0af85631aed003e053813e8017004c022854700c2002c00f8009003601840a88a45064e2a92005c01b0c5e1c7c4458b91003e0ce417281cf27be036c0058563009202f400780df0cfe06540c98d3b01d6057c0388d5300d64492007c18d001d012619c805e808b004c00f804500c228fa022c01f064e018454b401f801207f4242862f0036152c38f889310964bac40c880f008a00642b280f910ae01ec0d28515003e27749f88b4e803f2af40af8106803300642428008803312fc9ef815d0032153c91a82291dd100662a58008802b12140e88f20801f002424280591dd2046c3c892850ac608d433f40098442002400f8b4b065e2a1a004c01b097e00240ad80f3065e2cb40568015166e013405881f5001d00560ad80f3097e00241978b2d0da64a74007d37d01822762004c029001205b400d800f0dbe00542a3801913b64bec97180bf01e626e454182e309aa20d40e740198a8e002400d801916324e1c41d8895009a070a00cc01b046221fc42185470d9a03dc375851520be222c2b98fa5270e039200ac4bf14f5003e25f8a7b008600a4004816d002a276c97d92e3001e03ca00ac01b1fda2254299888b1f4a224440d8633087a151c11588810dd6145400a80e6801f00a40078a76802b417c2e885d301f200547dd400f8c66114c4dc4009a5ce03cc317801b008a002409092e30436276c58885471fde01b444587d31f4a07b43bb4009897e) (ReplayFast.packedGroup 6 0x7e79b8ef3015e002200ac00100bd0046000800726ea34ec00f81830042059c0009375003e05c40038e07004206240768183002a13840008dbf05f60c347138c31008207ac3cd8def025e3e3c66280331d0206c41ca8e771aee0a4c00880c70db90086000801f031203b40b8818b000e4dd4010401f80024dd40038d3b0002007c0039375006200040ca802a803f0004016401580024dd400a801f005e3474000800726ea00c633f803517fd00be000801f000e4dd40188d3b0002001c9ba8171006d0086010802f1de500c60008031000e4dd417d8d3b1bde060c51c8dbe8063001c01881ad0356068c01f82fb00024dd469d8e071d8e35dc0c18189010e36fc076833d0272089a01fc0010062068c00f800726ea34ec01bcef3031200da018c001002a00b600393751c85007e0008015000e4dd400f818b1c85007e00093751a3a06340ba818701da345c688801f1a2a0bfc51c401f81de06b40d58d2f10ce00b200ac001000e4dd400f8031002a34ec000817f000e4dd46f78dbf1c0e03bc01f88df1746201c070931d08263b7c7688ef700ae3bc201fc00100124dd40bf8e0703ae037c7758b2508ea130c76f8ed11856307490d40318002075c003937517fe19fc20988df1a75007e000800726ea007c01881771a7500c60009375000e007c018803f02fe34ea01fc00103ae001c9ba8bff0cfe00d40d0403182fa34ea00fc0010236075c0039375039a007c076803f006206540a140318002001c0e69375006100fe0c78d3a803f00040eb800726ea002c1ad801f002a00c65ff861f0cfd007e0cb80d72386007c1014015832234ea003c019000200c400a811b000e4dd401f854f0ad213849a68d89055e010c68888df1746201c5e88898808700040189375000e00542a7856909c24d346c48043008e3612021c4e10bd100fe0008031002a001c9ba854f0ad2138401f934d1b1100fe00080310a9e15a400a9375000213849a6851f0a3a002c04c83a92542004403f8395062e36aa018c001002a001c9ba8019006200fc2b480430a3a147c59c8dbb0ade36dc04c86e30d66201c0cc804783821652021c001007e15a42708031003200549ba934d0b7100fe0008019000e4dd4005855902ba129c0b4842700a2214c2088219268e0892018c0010032001c9ba8d89006205740cd836f012500c60008031002900de0768021005f02b4199803e804300bc09640158002001c9ba8015004206ec0258dc71b0205dc0bd8d151bda020c01b40218002005400393750042371c6c080470322010a023c001002a4dd40108d811b8a001c6e38d15010a00dc6f68193011900de065856d1bd224042658de31bbe10d40f440218002001c9ba800b038a071c0278021006e14fc2b682d8806f00040109375038e00dc0c98594806f0004015d37501190086000803726ea001c0e38e211b1200840c980ed01e200aa010c00126ea002c00381c5038e3884636819d1c82011c2b480210012152c0dc8216808f140427d8075013100de0009375000e00dc6c4818f0322011a01bc00100164dd400381c5038e013c01b8047031e16e2023c019033500de0009375038e06440ca80491b55005601b804700024dd40e280071aa6071c1cf8014808f00049ba80371a9207246ee80071b8e0164023804880b300049ba8037000e371c0258dc51a2a0354000803726ea001c6e3804b23ba3712025c1bb037e352201bc00126ea00dc0e081bb1bba00049ba8007073e371a024c39b01d900de00080a90212001c9ba800b006e03b4024804b032a013c3a286e080a3214c10a404f8002072c0db81450ad2490c913822f02d1012e00080a90212001c0cc804f036e012a027c0010212001c0cc9375009e37cc7108d1d1c7a03bc09d80f1062e0a4c89f8c2c809f00040848007033202a40e59375009e0e7c700404f80024dd4003800b01de4dec6978d3710f60e8400882a91a7a153c2b4808109c2049c69980f1062e015c03f840d1a610126000803701da04240039375038e371c6e2804700920662025c54f0ad10126000803d01e20cda023c195008737b42b7856d1bce00d46f4403780020424003937506b6065c01b81c71b8e371404b8087074e004402192d1044e1e6c19c8f8f066e309a021c30304ea372201bc001000e4dd401b8df30736380201bc001000e4dd409180ef010e00b619e81530f6e1e7c618400780024dd40da81b3035206bc016818d030e062c07680371bba35246c08dc51a2a021c19e80ef0186001c5e487b8806f0004016818d01da062c0c381a9036606d49ba80371a8636ac6c28d11067a03d406180070f721e2c7824037805a153c0008031a47e15a2016c001035e06cc0da9375005a15a42708037008600c49a78ddc808735249a68d4280630004005937503ba06a40d784e1008e021c0188ded1b02010c6f48139073a147400880fb00fe0ce418b4043800203bc043937502760b343cd87a101f61ecc3c5833d02aa228c07681891a2900c60009375035206bc2708047010e03d402180ed031200c402486db11f21ea43c3804b1a72030c04f404b87a2228c6884049a69a36e2018c4e1035e06cc0ee84f1006236ec2ce8413167100c607a934d028600c46228b770f524d7c3c388a2808f37149a68d84806f00040168569036606bc0d481b5030a03b41cb80368087)) (q (ReplayFast.packedGroup 5 0x141b7809880030264950802f001600b4000810b0e6e22747bf821d0012003c0b24001800e0004950800b0ac600bc950802d043a1c347638e43002a20ec01282931aee0024295803d019d0006003800b000200b42208009001a00440018ec5036a3bca008c02d06ee0df471a8172801b151477981b3035206bc0da8d751c0a37b4762808706fa0e0c663918f0165002e9cf800680070024057854302321b8c2538055009a08b2000c00d036206b40da817500160774010800700de05e400b800300460004062400d81e205d40c6818b0a86002c0ee800d0012005c0018021000e00d422080112462045c00081ab0032004c03f803b016d006669780651acd0046003802101e200340058ec7002201bc05e80288023002c0bc81dd0189000e0c3818d0316002c0ef81dd0042001c0bc800300220064509850507b601e200cc00b02f2077428e8078802307740ef800b0022001c16080390032018c8d48247050d006600581df03ba136c50985090a0a04a4428808f0121004604482388007002c00381790042130c2678003029a022400e859b048a03fa001c00b0226141c0d5806f000500360068563000d00360c6818b0016078c0088441035e06cc078818702ea06340c580290032006c0c381af01e200242a181d7003e00a40fc800d03de05bc0de81fb03ee195c19788891e6603a41058481090e202486a401f805a00a4333821c803335746cc8d251ba637e406190fd227a4962009c02b008a006c018806d004e05443e986ab003e073c0094001800206c401b80190016045c02981dd0262067c04482470006135c0c6818b050d000600580210a76075400080bd006600dc0cf85c501e200a201bc00b0042077408b817900f100060008132806b0004076403380020252018c00101b100be000810e805b000410f402b8002085a014c001062d005e0008016804b0004884402180024dd200fc00115dd004e00089ec802300042b4400d800204da003c001001a001c79b801126ea00240098ef3004a02b42198fd926923baa009c0f10002004c00393750029004e0008009000e3cdc9ba8099002602bc7794013800200240068011013a001c9ba801f058a130c9b68012803f000400b9375000e04646df82fb052600240068011013a3bc484d813b20a2044476f879b1f1e1e9c6168ac31aee37bc0d580b5252e00a2006c00100220274003937509c2026417d81191b7e4d346f7801f01e2002400a829300423bc409d81110f363e3c6168d77035602d4014800d092900860009375000e002c008801f01e2005400484e1013204646df934d1bde049c04e851d098601fc00992230ea1) (ReplayFast.packedGroup 0 0x1080010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28893 : (runProg 6 (evenMask 217) (s28893,get4 s28893 0) p28893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h32 h47 h48 h64 h78 h79 h86 h91 h96 h102 h106 h112 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z901 86),(R Z5313 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),(R Z6090 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),(R Z7369 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z175,Z3860,Z175,Z175⟩,⟨(R u86 Z1120 86),(R (R Z5450 u91 91) u102 102),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u48 Z2041 48),Z6402,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2894,(R (R Z7631 u47 47) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4359 u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5576,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2234,(R (R Z6706 u47 47) u64 64),Z2234,Z2234⟩,(R u28 Z3072 28)⟩,⟨⟨(R u78 Z688 78),Z4673,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1560 32),(R Z5814 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),Z5338,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z6162,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z7460 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1143,(R (R Z5478 u91 91) u124 124),Z1143,Z1143⟩,⟨(R u57 Z2100 57),(R Z6482 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z7739,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R Z4412 u124 124),Z517,Z517⟩,⟨Z1353,(R (R Z5677 u102 102) u124 124),Z1353,Z1353⟩,⟨(R (R Z2293 u112 112) u124 124),Z6823,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3183⟩,⟨⟨(R u78 Z704 78),Z4716,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1614 32),Z5853,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,(R Z7136 u64 64),Z2613,Z2613⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u68 Z1002 68),Z5382,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7485 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z334,Z4236,Z334,Z334⟩,⟨Z1178,(R Z5501 u91 91),Z1178,Z1178⟩,⟨(R u106 Z2171 106),(R Z6598 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2941 121),(R Z7790 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4524,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1461,(R Z5700 u102 102),Z1461,Z1461⟩,⟨Z2347,(R Z6898 u47 47),Z2347,Z2347⟩,Z3245⟩,⟨⟨(R u79 Z747 79),(R Z5216 u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u42 42),(R Z5869 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R Z7172 u64 64),Z2668,Z2668⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z5417,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2020,Z6326,Z2020,Z2020⟩,⟨(R u117 Z2836 117),Z7576,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4304 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1233 u96 96),(R Z5539 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7832 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4609 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1507,Z5745,Z1507,Z1507⟩,⟨Z2444,Z6999,Z2444,Z2444⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z811,Z5263,Z811,Z811⟩,⟨Z1803,Z6002,Z1803,Z1803⟩,⟨Z2698,(R Z7275 u47 47),Z2698,Z2698⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R Z5319 u91 91),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7397 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3868,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u86 Z1124 86),(R Z5455 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u48 Z2047 48),Z6422,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2904,Z7654,Z2904,Z2904⟩⟩,⟨⟨Z440,(R Z4366 u91 91),Z440,Z440⟩,⟨Z1320,Z5582,Z1320,Z1320⟩,⟨Z2238,Z6725,Z2238,Z2238⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z692 78),(R Z4684 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1568,Z5824,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z5355 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),Z6178,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R Z7467 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3950,Z281,Z281⟩,⟨Z1153,(R Z5483 u91 91),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6534,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z7754,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4471 u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u28 Z1398 28),(R Z5682 u102 102),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2319 u47 47),Z6846,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3206⟩,⟨⟨(R u79 Z735 79),Z4730,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5857 u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2639,Z7143,Z2639,Z2639⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5394 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1998 u47 47),Z6266,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2808 53),Z7510,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R Z5505 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z6614,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2945 121),(R Z7796 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4538,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R (R Z5705 u102 102) u124 124),Z1472,Z1472⟩,⟨Z2356,(R Z6916 u64 64),Z2356,Z2356⟩,Z3257⟩,⟨⟨(R u79 Z751 79),(R Z5221 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1761 u102 102),Z5895,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2674,(R Z7214 u64 64),Z2674,Z2674⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1104 86),(R Z5423 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2026,Z6342,Z2026,Z2026⟩,⟨(R u117 Z2846 117),(R Z7594 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z384,(R Z4313 u91 91),Z384,Z384⟩,⟨(R u57 Z1248 57),Z5555,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),(R Z6670 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),(R Z7839 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4615,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5750 u124 124),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2448 u112 112),(R Z7015 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3325⟩,⟨⟨(R u65 Z843 65),(R Z5282 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z6018 u47 47),Z1815,Z1815⟩,⟨(R Z2713 u124 124),(R Z7286 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5325 u91 91),Z935,Z935⟩,⟨(R u68 Z1860 68),Z6130,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7431 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1128 86),(R Z5460 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2066,(R Z6438 u47 47),Z2066,Z2066⟩,⟨Z2908,(R Z7672 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4380,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u92 92),(R Z5655 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2242,(R Z6747 u64 64),Z2242,Z2242⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z696 78),(R Z4700 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1595 79),Z5828,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2581,Z7105,Z2581,Z2581⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u28 (R u4 Z978 4) 28),(R (R Z5360 u102 102) u124 124),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z7472,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z304,(R Z4196 u91 91),Z304,Z304⟩,⟨Z1160,(R Z5487 u91 91),Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R Z7762 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4493 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5686 u102 102),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2325,(R Z6862 u64 64),Z2325,Z2325⟩,Z3211⟩,⟨⟨(R u79 Z739 79),Z5200,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1672 1),(R Z5861 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z7155 u47 47),Z2659,Z2659⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),Z5404,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2005,(R Z6290 u64 64),Z2005,Z2005⟩,⟨(R u53 Z2818 53),(R Z7538 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4265 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1205 u22 22),(R Z5521 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2180 106),Z6630,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),(R (R Z7816 u47 47) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z4543 u124 124),Z619,Z619⟩,⟨Z1495,Z5721,Z1495,Z1495⟩,⟨(R u78 Z2384 78),(R Z6943 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3261⟩,⟨⟨(R u79 Z755 79),(R Z5247 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨Z2680,(R Z7237 u64 64),Z2680,Z2680⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1110 86),(R (R Z5428 u91 91) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨Z2878,(R Z7602 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),(R Z4328 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),Z5560,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z6678 u47 47),Z2220,Z2220⟩,⟨(R u57 Z3011 57),(R (R Z7847 u47 47) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4620,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u86 Z1544 86),Z5795,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u48 Z2472 48),(R Z7030 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3335⟩,⟨⟨Z859,(R Z5289 u124 124),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),(R Z7292 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,Z5332,Z942,Z942⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z7449,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R Z5473 u91 91),Z1135,Z1135⟩,⟨(R Z2081 u112 112),Z6458,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2914 57),(R Z7684 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4407,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u28 Z1344 28),(R (R Z5660 u102 102) u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2250,Z6781,Z2250,Z2250⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z700 78),Z4706,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1608 32),Z5833,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2607,Z7128,Z2607,Z2607⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u28 (R u4 Z987 4) 28),Z5368,(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨Z1946,Z6218,Z1946,Z1946⟩,⟨(R u117 Z2780 117),Z7477,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4212,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1165,(R Z5497 u91 91),Z1165,Z1165⟩,⟨(R u106 Z2164 106),Z6578,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2937 121),(R Z7775 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z4505 u102 102),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1447,(R Z5696 u102 102),Z1447,Z1447⟩,⟨Z2342,(R Z6880 u64 64),Z2342,Z2342⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u79 Z743 79),(R (R Z5210 u91 91) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1700 65),Z5865,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z7166 u64 64),Z2663,Z2663⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5411,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2011,Z6310,Z2011,Z2011⟩,⟨(R u53 Z2822 53),Z7562,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4293,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1215,(R Z5531 u102 102),Z1215,Z1215⟩,⟨(R u106 Z2185 106),Z6646,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2977 121),(R Z7824 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4592,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1499,(R Z5729 u124 124),Z1499,Z1499⟩,⟨(R u79 Z2440 79),Z6976,(R u79 Z2440 79),(R u79 Z2440 79)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5255 u102 102) u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨Z2691,Z7259,Z2691,Z2691⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1116 86),(R (R Z5445 u91 91) u102 102),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u48 Z2035 48),Z6378,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2884 u64 64),(R Z7617 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4350 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),Z5565,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6694,Z2225,Z2225⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z684 78),Z4636,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1554 32),Z5807,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7036 u64 64),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3351⟩,⟨⟨Z888,Z5305,Z888,Z888⟩,⟨(R u4 Z1831 4),Z6070,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),Z7353,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z903 86),(R (R Z5315 u91 91) u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),Z6094,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7387 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1121 86),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2042,Z6410,Z2042,Z2042⟩,⟨Z2899,(R Z7632 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4360 u91 91) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,Z5577,Z1305,Z1305⟩,⟨Z2235,(R Z6710 u64 64),Z2235,Z2235⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1562 32),(R Z5815 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7066,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5339,Z966,Z966⟩,⟨(R u117 Z1911 117),(R Z6166 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z7461,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3885,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1146,(R Z5479 u91 91),Z1146,Z1146⟩,⟨(R u57 Z2102 57),Z6486,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R Z7740 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4416,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1358,(R Z5678 u102 102),Z1358,Z1358⟩,⟨Z2295,(R Z6828 u64 64),Z2295,Z2295⟩,Z3199⟩,⟨⟨(R u79 Z732 79),Z4720,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5854 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2623,Z7138,Z2623,Z2623⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5387 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z6242,Z1981,Z1981⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7487 u47 47) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4240,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R Z5502 u91 91),Z1179,Z1179⟩,⟨(R u106 Z2173 106),Z6602,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2942 121),(R Z7791 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4533,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R (R Z5702 u102 102) u124 124),Z1469,Z1469⟩,⟨Z2348,(R Z6900 u64 64),Z2348,Z2348⟩,Z3247⟩,⟨⟨(R u79 Z748 79),(R Z5218 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u42 42),(R Z5870 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z7186,Z2671,Z2671⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z5419 u91 91) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2021,Z6330,Z2021,Z2021⟩,⟨(R u117 Z2843 117),(R Z7577 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4308,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z5540,Z1235,Z1235⟩,⟨Z2191,(R Z6662 u47 47),Z2191,Z2191⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7834 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4611 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1513 32),(R Z5747 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u79 Z2445 79),(R Z7000 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨Z2699,(R Z7277 u64 64),Z2699,Z2699⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,(R Z5321 u91 91),Z922,Z922⟩,⟨(R u68 Z1854 68),Z6114,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7410 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3873,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1125 86),(R Z5456 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u48 Z2050 48),Z6426,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2905,(R Z7657 u47 47),Z2905,Z2905⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4367 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1322,Z5583,Z1322,Z1322⟩,⟨Z2239,(R Z6730 u64 64),Z2239,Z2239⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z693 78),Z4692,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1571,(R Z5825 u124 124),Z1571,Z1571⟩,⟨Z2560,Z7087,Z2560,Z2560⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z5357 u102 102),Z970,Z970⟩,⟨(R Z1919 u102 102),Z6182,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z7468,Z2753,Z2753⟩⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,⟨Z1155,(R Z5484 u91 91),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6538,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z7755,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4472 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5683 u102 102),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2320,(R Z6847 u64 64),Z2320,Z2320⟩,Z3207⟩,⟨⟨(R u79 Z736 79),Z4732,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5858,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2645,(R Z7144 u64 64),Z2645,Z2645⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R Z1999 u47 47),Z6270,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2809 53),(R Z7511 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4252,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1191 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2177 106),(R Z6618 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,(R Z7802 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4539,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R (R Z5706 u102 102) u124 124),Z1473,Z1473⟩,⟨(R u48 Z2362 48),(R Z6931 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3258⟩,⟨⟨(R u79 Z752 79),(R Z5232 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5923,Z1765,Z1765⟩,⟨Z2677,Z7221,Z2677,Z2677⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1105 86),(R Z5425 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2027,(R Z6346 u64 64),Z2027,Z2027⟩,⟨(R u117 Z2847 117),Z7595,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R Z4315 u91 91),Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5556 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u47 47),(R Z6671 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7841 u47 47) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4616,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u86 Z1535 86),Z5752,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u48 Z2465 48),(R Z7021 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3327⟩,⟨⟨(R u65 Z845 65),Z5283,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z6022,Z1816,Z1816⟩,⟨(R Z2714 u124 124),(R Z7287 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5326 u91 91),Z938,Z938⟩,⟨(R u68 Z1862 68),Z6137,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z7433 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R (R Z5461 u91 91) u124 124),Z1129,Z1129⟩,⟨(R (R Z2077 u102 102) u112 112),Z6442,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2909,(R Z7677 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z472 78),Z4388,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1338 u92 92),(R Z5657 u102 102),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2247 48),Z6762,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z697 78),Z4701,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u79 Z1599 79),(R Z5829 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2582,(R Z7106 u64 64),Z2582,Z2582⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5361 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6206,Z1939,Z1939⟩,⟨(R u53 Z2758 53),(R Z7473 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4200,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1161,(R Z5494 u91 91),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z6566 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z7765 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4496 u102 102),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5693 u102 102),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2330,(R Z6868 u64 64),Z2330,Z2330⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u79 Z740 79),(R Z5205 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1689 65),Z5862,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7157 u64 64),Z2660,Z2660⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R Z5405 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z6294,Z2007,Z2007⟩,⟨(R u53 Z2819 53),(R Z7545 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4267 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1209 86),(R Z5528 u102 102),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2182 106),Z6634,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2951 57),(R Z7817 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4544 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,(R Z5722 u124 124),Z1496,Z1496⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6945 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3263⟩,⟨⟨(R u79 Z756 79),(R Z5249 u102 102),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨Z2681,Z7248,Z2681,Z2681⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1113 86),(R Z5429 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2031,Z6366,Z2031,Z2031⟩,⟨(R Z2880 u64 64),Z7603,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4336 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),Z5562,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6682,Z2221,Z2221⟩,⟨(R u57 Z3012 57),(R (R Z7850 u47 47) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4628,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),Z5802,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7031 u47 47),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3337⟩,⟨⟨Z864,Z5290,Z864,Z864⟩,⟨(R u4 Z1825 4),Z6050,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u124 124),(R Z7306 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,Z5334,Z943,Z943⟩,⟨(R u53 Z1874 53),Z6149,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z7451,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨Z1136,(R Z5475 u91 91),Z1136,Z1136⟩,⟨(R (R Z2082 u102 102) u112 112),Z6462,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2916 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4408,Z493,Z493⟩,⟨(R u28 Z1346 28),(R Z5661 u102 102),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2266 u42 42),Z6787,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z701 78),Z4708,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1609 32),(R Z5835 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2608,Z7131,Z2608,Z2608⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5369,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,(R Z6222 u47 47),Z1948,Z1948⟩,⟨(R u117 Z2781 117),(R Z7478 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4220,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1172,(R Z5498 u91 91),Z1172,Z1172⟩,⟨(R u106 Z2166 106),(R Z6590 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2938 121),(R Z7781 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4508 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1449,(R Z5697 u102 102),Z1449,Z1449⟩,⟨Z2344,(R (R Z6882 u47 47) u64 64),Z2344,Z2344⟩,(R Z3237 u47 47)⟩,⟨⟨(R u79 Z744 79),(R Z5211 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1706,(R Z5866 u124 124),Z1706,Z1706⟩,⟨Z2665,(R Z7169 u64 64),Z2665,Z2665⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3797,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5412 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2012,Z6314,Z2012,Z2012⟩,⟨(R u117 Z2833 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4300,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1218,Z5533,Z1218,Z1218⟩,⟨(R u106 Z2186 106),(R Z6649 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7827 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4600,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1500,Z5730,Z1500,Z1500⟩,⟨Z2441,(R Z6981 u64 64),Z2441,Z2441⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5256 u102 102),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1796,Z5982,Z1796,Z1796⟩,⟨Z2692,Z7263,Z2692,Z2692⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1117 86),(R (R Z5446 u91 91) u102 102),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2036,(R Z6390 u47 47),Z2036,Z2036⟩,⟨(R Z2885 u64 64),(R Z7620 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4352 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5572,Z1288,Z1288⟩,⟨Z2228,(R Z6698 u64 64),Z2228,Z2228⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z685 78),(R Z4640 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1555 32),(R Z5811 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7038,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3352⟩,⟨⟨(R u86 Z895 86),(R Z5307 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),Z6074,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z7356,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z908 86),(R Z5316 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),(R Z6098 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7394 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1122 86),(R (R Z5452 u91 91) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u48 Z2044 48),Z6414,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2902,Z7643,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R Z5578 u124 124),Z1313,Z1313⟩,⟨Z2236,Z6716,Z2236,Z2236⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z690 78),Z4680,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1564,Z5816,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R Z5352 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),Z6170,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z7462,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3886,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1148,(R Z5480 u91 91),Z1148,Z1148⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6490 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2922 57),(R Z7747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4420,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1367,(R Z5679 u102 102),Z1367,Z1367⟩,⟨(R Z2316 u47 47),Z6839,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3200⟩,⟨⟨(R u79 Z733 79),(R Z4724 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5855,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2634,Z7139,Z2634,Z2634⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5389,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z6254,Z1984,Z1984⟩,⟨Z2806,(R Z7488 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R Z4244 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R (R Z5503 u91 91) u124 124),Z1180,Z1180⟩,⟨(R u106 Z2174 106),Z6606,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2943 121),(R Z7793 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4536,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R Z5703 u102 102),Z1470,Z1470⟩,⟨(R u48 Z2350 48),Z6910,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3254⟩,⟨⟨(R u79 Z749 79),(R (R Z5219 u91 91) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1746 106),Z5871,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2672,(R Z7187 u64 64),Z2672,Z2672⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z5420 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2024,Z6334,Z2024,Z2024⟩,⟨(R u117 Z2844 117),Z7588,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),Z5541,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨Z2999,(R Z7836 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z637 79),(R Z4612 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1531 86),Z5748,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u79 Z2446 79),Z7007,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3321⟩,⟨⟨(R u1 Z823 1),(R Z5265 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,Z6010,Z1813,Z1813⟩,⟨Z2704,(R Z7280 u47 47),Z2704,Z2704⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5322 u91 91),Z926,Z926⟩,⟨(R u68 Z1857 68),Z6118,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7422 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1126 86),(R Z5458 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2053,Z6430,Z2053,Z2053⟩,⟨Z2906,(R Z7659 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z464 u42 42),(R Z4368 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1335 u92 92),(R Z5584 u124 124),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2240,Z6740,Z2240,Z2240⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z694 78),Z4693,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u79 Z1593 79),Z5826,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2572,Z7097,Z2572,Z2572⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z5358 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z6186,Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z7469,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3962 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,(R (R Z5485 u91 91) u124 124),Z1156,Z1156⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z7758 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4484 u102 102),Z546,Z546⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5684 u102 102) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2322,Z6854,Z2322,Z2322⟩,Z3208⟩,⟨⟨(R u79 Z737 79),(R Z5193 u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1659,Z5859,Z1659,Z1659⟩,⟨Z2649,Z7147,Z2649,Z2649⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),Z5396,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2001 u47 47),Z6274,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2810 53),Z7527,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2178 106),Z6622,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2947 57),(R Z7807 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4540,Z599,Z599⟩,⟨Z1474,(R Z5707 u102 102),Z1474,Z1474⟩,⟨(R u106 Z2380 106),Z6934,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3259⟩,⟨⟨(R u79 Z753 79),Z5233,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨Z2678,(R Z7226 u64 64),Z2678,Z2678⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1107 86),(R Z5426 u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2028,(R Z6348 u64 64),Z2028,Z2028⟩,⟨(R u117 Z2848 117),(R Z7596 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z5557,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R Z6672 u64 64),Z2213,Z2213⟩,⟨(R u57 Z3003 57),(R Z7842 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4617,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1536 78),(R Z5793 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2467 48),(R Z7026 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3331⟩,⟨⟨(R u65 Z849 65),Z5284,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨Z2715,(R Z7289 u64 64),Z2715,Z2715⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5328 u102 102),Z940,Z940⟩,⟨(R u68 Z1863 68),Z6138,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z7447,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1130,(R Z5462 u91 91),Z1130,Z1130⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6446 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2910,(R Z7681 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4392,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1339,(R Z5658 u102 102),Z1339,Z1339⟩,⟨(R u48 Z2248 48),(R Z6763 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3158⟩,⟨⟨(R u78 Z698 78),Z4704,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5830,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,Z7109,Z2585,Z2585⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z5362 u102 102),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨Z1942,Z6210,Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z7474,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4208 u102 102),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1163,(R Z5495 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z6568 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),(R (R Z7767 u47 47) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4500 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5694 u102 102),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2334,(R Z6873 u64 64),Z2334,Z2334⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z741 79),Z5207,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1692 65),(R Z5863 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7160 u47 47),Z2661,Z2661⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),Z5408,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2008,Z6298,Z2008,Z2008⟩,⟨(R u53 Z2820 53),(R Z7551 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4284,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1211 86),(R (R Z5529 u102 102) u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2183 106),Z6638,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2953 57),(R Z7820 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4548,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,Z5723,Z1497,Z1497⟩,⟨Z2438,(R Z6958 u64 64),Z2438,Z2438⟩,Z3292⟩,⟨⟨(R u79 Z757 79),(R Z5250 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z5970,Z1787,Z1787⟩,⟨Z2684,Z7255,Z2684,Z2684⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3832,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1114 86),(R Z5430 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u48 Z2032 48),Z6370,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2881 u64 64),(R Z7604 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4340 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5563 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z6686 u64 64),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z7851 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4629,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5804 u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z7033 u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3339⟩,⟨⟨(R Z885 u22 22),(R Z5300 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),Z6054,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z7330,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z5336,Z950,Z950⟩,⟨(R u53 Z1879 53),Z6150,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z7452 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1137,(R Z5476 u91 91),Z1137,Z1137⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7687 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4409 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1347 28),(R Z5662 u102 102),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u106 Z2270 106),(R Z6792 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z702 78),(R Z4710 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5836 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2610,(R Z7134 u47 47),Z2610,Z2610⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u28 (R u4 Z990 4) 28),(R Z5370 u124 124),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1949,Z6226,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7482 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4224,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1176,(R Z5499 u91 91),Z1176,Z1176⟩,⟨(R u106 Z2167 106),Z6594,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2939 121),(R Z7786 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R Z4512 u102 102),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1450,(R Z5698 u102 102),Z1450,Z1450⟩,⟨Z2345,(R Z6883 u64 64),Z2345,Z2345⟩,Z3243⟩,⟨⟨(R u79 Z745 79),(R Z5213 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5867 u124 124),Z1712,Z1712⟩,⟨Z2666,(R Z7170 u47 47),Z2666,Z2666⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5415 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2013,Z6318,Z2013,Z2013⟩,⟨(R u117 Z2834 117),(R Z7566 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4302 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1221 86),Z5534,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2187 106),(R Z6650 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2979 121),(R Z7829 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4604,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1501 32),Z5738,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u79 Z2442 79),Z6992,(R u79 Z2442 79),(R u79 Z2442 79)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5259,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1799,Z5990,Z1799,Z1799⟩,⟨Z2693,(R Z7264 u64 64),Z2693,Z2693⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1118 86),(R (R Z5448 u91 91) u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 Z2038 48),Z6394,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R Z7622 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),Z5573,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,(R Z6700 u64 64),Z2230,Z2230⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z686 78),Z4644,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),Z5812,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7044,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3353⟩,⟨⟨(R u86 Z897 86),(R Z5310 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z6078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z7361 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R Z5318 u91 91),Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6100 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1123 86),(R (R Z5453 u91 91) u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u48 Z2045 48),Z6418,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2903,(R Z7651 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z436,(R Z4365 u91 91),Z436,Z436⟩,⟨Z1319,(R Z5581 u124 124),Z1319,Z1319⟩,⟨Z2237,Z6719,Z2237,Z2237⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z691 78),(R Z4683 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1566,Z5823,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7076,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R Z5354 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7466,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z3914 u91 91),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1151,(R Z5482 u91 91),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6492 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2926 57),(R Z7753 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4469 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5681 u102 102),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2318 u47 47),Z6842,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3205⟩,⟨⟨(R u79 Z734 79),(R Z4728 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1620 32),Z5856,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2635,(R Z7142 u47 47),Z2635,Z2635⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5393,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,Z6262,Z1990,Z1990⟩,⟨(R u53 Z2807 53),(R Z7500 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4248,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R Z5504 u91 91),Z1181,Z1181⟩,⟨(R u106 Z2175 106),Z6610,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2944 121),(R (R Z7795 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4537,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R Z5704 u102 102),Z1471,Z1471⟩,⟨(R u48 Z2351 48),(R Z6914 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3256⟩,⟨⟨(R u79 Z750 79),(R Z5220 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1752 106),(R Z5872 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2673,(R Z7201 u64 64),Z2673,Z2673⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z5422 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2025,(R Z6338 u47 47),Z2025,Z2025⟩,⟨(R u117 Z2845 117),Z7593,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4312,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z6669 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3000 57),(R Z7837 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4613,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1532 78),Z5749,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u79 Z2447 79),(R Z7008 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3323⟩,⟨⟨(R u65 Z840 65),Z5281,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨Z2705,(R Z7282 u64 64),Z2705,Z2705⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R (R Z5324 u91 91) u124 124),Z928,Z928⟩,⟨(R u68 Z1859 68),Z6122,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z7428,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1127 86),(R Z5459 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2062,Z6434,Z2062,Z2062⟩,⟨Z2907,(R Z7666 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4376 u102 102),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1336 u92 92),Z5586,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2241,Z6746,Z2241,Z2241⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z695 78),Z4696,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,Z5827,Z1594,Z1594⟩,⟨Z2576,(R Z7104 u47 47),Z2576,Z2576⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z5359 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z6194,Z1935,Z1935⟩,⟨(R u53 Z2755 53),(R Z7471 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3970,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1158,(R Z5486 u91 91),Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6558 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z7759,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4492 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5685 u102 102),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2323,(R Z6855 u64 64),Z2323,Z2323⟩,Z3209⟩,⟨⟨(R u79 Z738 79),(R Z5196 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1663 1),(R Z5860 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7151 u64 64),Z2658,Z2658⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5403,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,(R Z6282 u47 47),Z2004,Z2004⟩,⟨(R u53 Z2817 53),(R Z7530 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4256 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),(R Z5508 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2179 106),(R Z6626 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2948 57),(R Z7814 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R Z4541 u124 124),Z618,Z618⟩,⟨Z1476,Z5720,Z1476,Z1476⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6940,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3260⟩,⟨⟨(R u79 Z754 79),Z5234,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1771,Z5958,Z1771,Z1771⟩,⟨Z2679,Z7233,Z2679,Z2679⟩,Z3521⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1108 86),(R Z5427 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,Z6350,Z2029,Z2029⟩,⟨Z2859,Z7599,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4324 u91 91) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5558,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6674,Z2219,Z2219⟩,⟨(R u57 Z3010 57),(R Z7845 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4619,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5794,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 Z2469 48),(R Z7028 u47 47),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3333⟩,⟨⟨(R u65 Z851 65),Z5288,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R Z2716 u124 124),(R (R Z7291 u47 47) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z5329,Z941,Z941⟩,⟨(R u68 Z1864 68),Z6142,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z7448,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R Z5463 u91 91),Z1132,Z1132⟩,⟨(R (R Z2080 u102 102) u112 112),Z6454,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2911,(R Z7682 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4405,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1340 u92 92),(R Z5659 u102 102),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u48 Z2249 48),(R Z6778 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3175⟩,⟨⟨(R u78 Z699 78),Z4705,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5832 u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2602,(R Z7117 u64 64),Z2602,Z2602⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5365,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,Z6214,Z1945,Z1945⟩,⟨(R u53 Z2761 53),(R Z7476 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4211,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1164,(R (R Z5496 u91 91) u124 124),Z1164,Z1164⟩,⟨(R u106 Z2163 106),Z6570,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2936 121),(R Z7768 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4504 u102 102) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u28 Z1418 28),(R (R Z5695 u102 102) u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2336,(R Z6877 u64 64),Z2336,Z2336⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u79 Z742 79),(R Z5208 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1698 65),Z5864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z7162 u64 64),Z2662,Z2662⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3791,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1044 u22 22),(R Z5409 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2010,Z6302,Z2010,Z2010⟩,⟨(R u53 Z2821 53),(R Z7556 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4291,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u86 Z1212 86),(R Z5530 u102 102),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2184 106),(R Z6642 u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2955 57),(R Z7822 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4552,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1498,Z5728,Z1498,Z1498⟩,⟨Z2439,(R Z6970 u64 64),Z2439,Z2439⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z758,(R Z5254 u102 102),Z758,Z758⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨Z2690,(R Z7256 u64 64),Z2690,Z2690⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1115 86),(R (R Z5443 u91 91) u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2033,Z6374,Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R Z7615 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4348 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6690 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R (R Z7852 u47 47) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4632,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R Z7035 u47 47) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3341⟩,⟨⟨(R Z887 u22 22),Z5303,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),Z6062,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z7342 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R Z5337 u124 124),Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z6158 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z7455,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3883,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1141,(R Z5477 u91 91),Z1141,Z1141⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7735,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4411 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1349 28),(R Z5676 u102 102),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u106 Z2272 106),Z6816,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z703 78),(R Z4712 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5837,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2611,Z7135,Z2611,Z2611⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z5372,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1950,(R Z6230 u64 64),Z1950,Z1950⟩,⟨(R u117 Z2784 117),(R Z7483 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,Z4233,Z330,Z330⟩,⟨Z1177,(R (R Z5500 u91 91) u124 124),Z1177,Z1177⟩,⟨(R u106 Z2169 106),(R Z6597 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2940 121),(R Z7788 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),Z4520,(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1455,(R (R Z5699 u102 102) u124 124),Z1455,Z1455⟩,⟨Z2346,Z6892,Z2346,Z2346⟩,Z3244⟩,⟨⟨(R u79 Z746 79),(R Z5214 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1724,Z5868,Z1724,Z1724⟩,⟨Z2667,(R (R Z7171 u47 47) u64 64),Z2667,Z2667⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5416 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2014,Z6322,Z2014,Z2014⟩,⟨(R u117 Z2835 117),(R Z7575 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4303 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1224 86),Z5538,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2188 106),Z6654,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7831 u47 47) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4608,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),Z5743,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u79 Z2443 79),Z6995,(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5262,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1802,Z5998,Z1802,Z1802⟩,⟨Z2696,(R Z7271 u64 64),Z2696,Z2696⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3859,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1119 86),(R (R Z5449 u91 91) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u48 Z2039 48),(R Z6398 u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2893,(R Z7627 u47 47),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4358 u91 91) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R Z5574 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2233,(R Z6702 u47 47),Z2233,Z2233⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z687 78),Z4648,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1558 32),Z5813,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7051,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3355⟩,⟨⟨Z899,Z5312,Z899,Z899⟩,⟨(R u4 Z1836 4),Z6082,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z7368,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28893 ok28893)
