import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34426 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260743) (lf 1153049059096592422) (lf 90119)) (node (lf 12013854883) (lf 9371783753541599313964) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1144052852273938516) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 6125012663782550487052) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 3187075) (lf 8191291225207982391364) (lf 1384601)) (node (lf 12550758563) (lf 119858847760436) (lf 12550758563) (lf 12550758563)) (node (lf 131955422724240) (lf 1022405085873045518) (lf 131955422724240) (lf 131955422724240)) (node (lf 8892402629997261095088) (lf 8560181040999756775438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 1144013269854748679) (lf 10403111059) (lf 10403111059)) (node (lf 3825639475) (lf 8855419040162426601526) (lf 3825639475) (lf 3825639475)) (node (lf 12765696388194831515674) (lf 1022418281220735008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248887001) (lf 7969741119849947774998) (lf 17248887001) (lf 17248887001))) (node (node (lf 12550627467) (lf 131950455947348) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 16107044940) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8302034753247350751392) (lf 1022431477373730878) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195149) (lf 990888685782564896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3408215) (lf 8560262124484747264048) (lf 1204359)) (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 8412724223781565628506) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 8191210129628363997196) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 100064618266629) (lf 999920077514719312) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8855419039062914973748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 1022405086275698708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 8559964871516177481748) (lf 2023603) (lf 2023603))) (node (node (lf 10256632912558071889926) (lf 102263641767994) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002839869819446395028) (lf 1008908577555447866) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 1022424878559035428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 7969930271034297679894) (lf 2056411) (lf 2056411))) (node (node (lf 120957017735316) (lf 1026943867054456839) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341883) (lf 1135032458745249868) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 140752723673156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 1153030366995988512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3318163) (lf 990906279579484216) (lf 1220741)) (node (lf 15503646887) (lf 8855446056262632734764) (lf 15503646887) (lf 15503646887)) (node (lf 14564335817) (lf 9371981940512506298464) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 7231799294908138962958) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187983) (lf 1035922481355735084) (lf 1187983) (lf 1187983)) (node (lf 1071953479747289230) (lf 8043618185729653817398) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122610110881991) (lf 1022401787874983958) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 8560081965106489327636) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 117656804573260) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1008908577555513402) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587355) (lf 1022431475763118118) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887647) (lf 8560036932408750424090) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966546583) (lf 1135033558995271782) (lf 14966546583) (lf 14966546583)) (node (lf 4228325425) (lf 131955757547606) (lf 4228325425) (lf 4228325425)) (node (lf 9076843046387410583718) (lf 140754334384208) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 990888686051000356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3359083) (lf 990906279982137406) (lf 335889)) (node (lf 15637749927) (lf 102266661453876) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 1022418279878557708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363561) (lf 7969741115451901263886) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940559) (lf 963869285364187188) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1022407285701640218) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 8560262109091584475156) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 14630838362) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772813353) (lf 9371927876426256826426) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345490649) (lf 140749300326448) (lf 141302345490649) (lf 141302345490649)) (node (lf 17248952545) (lf 1153040262198132762) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 9297969755648862617644) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 138553901154406) (lf 14161633475) (lf 14161633475)) (node (lf 15638257833) (lf 140753059471464) (lf 15638257833) (lf 15638257833)) (node (lf 3309881) (lf 140752253648932) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8191183127821809025072) (lf 155659)) (node (lf 55528894341157) (lf 981879282807177260) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504451858438) (lf 9298140915524447191126) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941675) (lf 7674566187574735667212) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 3416479) (lf 140752253911108) (lf 1138699)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 1022418280012775438) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 8560226076996030562318) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 100064618446902) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 9371954895824997842998) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350171) (lf 1022431475360464928) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153056760913527000) (lf 990893083158052886) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805797013) (lf 139647037456468) (lf 10805797013) (lf 10805797013)) (node (lf 483373) (lf 1035945568885194828) (lf 483373) (lf 483373)) (node (lf 9445746396616225063072) (lf 1022439173955239998) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326221) (lf 7969822190140798730272) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1153043562209460272) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1080958476085788716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 8486529214475047567450) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 8560226075896518934540) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 837764097616855084) (lf 999920078051590232) (lf 81000834017446539126980612)) (node (lf 11879669927) (lf 8486511179185817124916) (lf 11879669927) (lf 11879669927)) (node (lf 12544308436063486509076) (lf 1022418280415428628) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 8559982885914686996500) (lf 1859795) (lf 1859795))) (node (node (lf 12282175639) (lf 1026922978548154426) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 1144016568389828666) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553499295962) (lf 1022435873675477028) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513900345131228) (lf 8560262110191096102934) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805797015) (lf 1135030260460388448) (lf 10805797015) (lf 10805797015)) (node (lf 12819325111) (lf 1144046255204073548) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041039229092) (lf 124809335324742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293463) (lf 1153035864554209312) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3473761) (lf 999920075904106552) (lf 122887)) (node (lf 3288670247) (lf 9371972904725949218860) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9372026978707803340900) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 990874390923231246) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 1144008872278605868) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969822183543728963604) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 131950321729612) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 1144016568389894202) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 1044959919260631078) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106302) (lf 1153018271965249562) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819030159) (lf 1144046255673950320) (lf 12819030159) (lf 12819030159)) (node (lf 466977) (lf 125358956118106) (lf 466977) (lf 466977)) (node (lf 62129454243913) (lf 1044959922616074328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 7674674287159932289060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 990910678028714046) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 8264979113515059462196) (lf 12416589993) (lf 12416589993)) (node (lf 53331750395921) (lf 1022425976460066828) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 8560081961807954444302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1026920777310175286) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1022421579353014298) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577650871) (lf 7969687076654419230742) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270064576834265098) (lf 15301927012) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12416639157) (lf 9371954898024021098554) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490593) (lf 1022421581366280248) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293443) (lf 6493992592248802672672) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 100067101294636) (lf 1843361) (lf 1843361)) (node (lf 55531042021443) (lf 139654889193596) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175145161) (lf 6124958620587021942796) (lf 16175145161) (lf 16175145161)) (node (lf 3350935) (lf 8191183122324250886182) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7674728336952530599984) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1135001672419475500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044291) (lf 9298167937122211463254) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 7674593209172499939340) (lf 1958059) (lf 1958059))) (node (node (lf 2885804043) (lf 3359103) (lf 1153040265150922822) (lf 2885804043)) (node (lf 97318390292645) (lf 1135006070466052148) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1130517865209397262) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 999920073085534222) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 1026920779524898870) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 9298194941127789690934) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 1022439171941974048) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153056760108089528) (lf 8191210135125922136086) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14832328853) (lf 1144031962157006934) (lf 14832328853) (lf 14832328853)) (node (lf 8389091373) (lf 1026940568519524428) (lf 8389091373) (lf 8389091373)) (node (lf 811075) (lf 140754334236734) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 7969849211738563002400) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3342681) (lf 990896383974686776) (lf 1597603)) (node (lf 10847144904496058220550) (lf 8265105209906579554348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 9298194960918998990938) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 140752253452300) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743115) (lf 11543830572) (lf 140752388325470) (lf 95117487743115)) (node (lf 11879637135) (lf 9298185932829023305780) (lf 11879637135) (lf 11879637135)) (node (lf 52232775720983) (lf 1022425976996937748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 990879888884105236) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429905047) (lf 1080966174210916410) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 123157785346106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 1044959919126413348) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 1153043560464629782) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805764239) (lf 1035953267547095140) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 15033172052) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 140754334302278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 999920074293493792) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3424613) (lf 1153043562746331192) (lf 1171591)) (node (lf 3825541157) (lf 819754093328646196) (lf 3825541157) (lf 3825541157)) (node (lf 119860392116362) (lf 1022395190134030348) (lf 119860392116362) (lf 119860392116362)) (node (lf 2089199) (lf 1153006176531857422) (lf 2089199) (lf 2089199))) (node (node (lf 3288473613) (lf 837768495797583924) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 1008906378532192310) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 1022431474689376278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 990896381558767636) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 139646903238732) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 8486466146488078221370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 1022421580829409328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067261) (lf 8560172040397571784730) (lf 17249067261) (lf 17249067261))) (node (node (lf 855771900466610318) (lf 1144052852877934716) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 138003609256030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326247) (lf 990896382632509476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3482023) (lf 140752253861950) (lf 1646727)) (node (lf 3959791659) (lf 9371783757939645825076) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632368042000) (lf 124809334849548) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419347121) (lf 1153022669206519822) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1543675923) (lf 1035926877187244039) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 1022435873004388378) (lf 14564384921) (lf 14564384921)) (node (lf 16577798329) (lf 7969714098252183502870) (lf 16577798329) (lf 16577798329))) (node (node (lf 1532059) (lf 16107233392) (lf 1532059) (lf 1532059)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474257) (lf 1022435875017654328) (lf 141302345474257) (lf 141302345474257)) (node (lf 3383707) (lf 1153011675298037792) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 837764093791649836) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 1135026961187029076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 8559928838321111941132) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 8191210143922015158310) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 990906279042613296) (lf 1204357)) (node (lf 125906229436579) (lf 123156845821996) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575462789254) (lf 9298194958719975735382) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1663147) (lf 990893082486964236) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 3473791) (lf 990910679236673616) (lf 11476770955)) (node (lf 130304007577741) (lf 9298122882434240004148) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 140752723230734) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 5903633724897170210836) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 102263507484730) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 12482871354) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 1022408385884373028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 8560172038198548529174) (lf 1007707) (lf 1007707))) (node (node (lf 14832377997) (lf 1080983766396960858) (lf 14832377997) (lf 14832377997)) (node (lf 8389042221) (lf 1080987063388209228) (lf 8389042221) (lf 8389042221)) (node (lf 1859747) (lf 124809335308356) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 990899680899006496) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3473755) (lf 7674728341350577111096) (lf 172037)) (node (lf 15503532199) (lf 8265123224305089069100) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 8855464099248444571744) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 7969660050658608447502) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 981879285827190828) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 9372080995515052818484) (lf 12819193999) (lf 12819193999)) (node (lf 65427317907479) (lf 1022439171136667668) (lf 65427317907479) (lf 65427317907479)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797335) (lf 1144016568389681159) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321431) (lf 1022418281623388198) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 8560009910810986151962) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966595727) (lf 1144039658604183652) (lf 14966595727) (lf 14966595727)) (node (lf 2089151) (lf 119861129461846) (lf 2089151) (lf 2089151)) (node (lf 131407143297191) (lf 1022439175163199568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244321) (lf 1153049058693939232) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3211625) (lf 990900782423916606) (lf 139271)) (node (lf 7046897705) (lf 8486322028001467220020) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1022405085738827788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 8560009904213916385294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 119858981978166) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 1022439171270885398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 1153029266679037972) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 1106004) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8265123232001670463546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212113) (lf 1022435874480783408) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358904033) (lf 1153035864151556122) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581619536014) (lf 810742496564248620) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 17181925596) (lf 15638257893) (lf 15638257893)) (node (lf 3424567) (lf 8560226089090658467876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3473779) (lf 8560181070686570725444) (lf 1646725)) (node (lf 11611234443) (lf 1026919677798481972) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353737) (lf 140752723214348) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 1080962875676033076) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9298122883533751631926) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 140752723329050) (lf 1794139) (lf 1794139)) (node (lf 17248985273) (lf 7231862349700968775702) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698111115) (lf 17046757502) (lf 14698111115) (lf 14698111115)) (node (lf 3959840795) (lf 14362001484) (lf 3959840795) (lf 3959840795)) (node (lf 123709622460577) (lf 140752723574840) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 7010555469509138186272) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 1144039658134208596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 7969660049559096819724) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 1153035864956862502) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 7010591507102250238000) (lf 155655)) (node (lf 12013887651) (lf 11543347244) (lf 12013887651) (lf 12013887651)) (node (lf 12027664485213765386246) (lf 8265123247394833252438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 6789095450437302304780) (lf 1941731) (lf 1941731))) (node (node (lf 1646745) (lf 3219847) (lf 8560226106682844512324) (lf 1646745)) (node (lf 12550758539) (lf 123157382692916) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 1022407284896333838) (lf 131956429430928) (lf 131956429430928)) (node (lf 9445818464107209818288) (lf 1153030365788028942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013723795) (lf 1144013270459334708) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 9298140897932261146678) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825607806998102042) (lf 1022421579755667488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248886969) (lf 990883187553255446) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698111115) (lf 138547391594580) (lf 14698111115) (lf 14698111115)) (node (lf 1126002723126591642) (lf 16912449612) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746397716005191840) (lf 1130517868430622782) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 1153018272367902752) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1153040263674527792) (lf 1335431)) (node (lf 8412490009117514285188) (lf 963864884029325356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 8855446081551400173658) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 1153025967607234572) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217707533) (lf 8926167047) (lf 140752254009424) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 9298140896832749518900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 1022407285298987028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056419) (lf 1153003977911222292) (lf 2056419) (lf 2056419))) (node (node (lf 10256777027746147745798) (lf 963872583764852794) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098977826827436180) (lf 1026922976333365306) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 1130511269615927332) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 990906277297782806) (lf 2056379) (lf 2056379))) (node (node (lf 120957017735308) (lf 1026943869403299936) (lf 120957017735308) (lf 120957017735308)) (node (lf 8523341879) (lf 1144039658134208588) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 140754334285892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3375457) (lf 8191291218610912624696) (lf 1351813)) (node (lf 8486322021408760414342) (lf 9298167914032467279916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 9372026976508780085344) (lf 15638077641) (lf 15638077641)) (node (lf 8523751535) (lf 7305586271203111387150) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171595) (lf 1080958477495304236) (lf 1171595) (lf 1171595)) (node (lf 1071961176731369614) (lf 8264979114614571089974) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1153018271562596372) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 123154362794060) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669479) (lf 1026922976333430842) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587351) (lf 1022435873809694758) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 7231916395095520575514) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819062927) (lf 1144040758250029158) (lf 12819062927) (lf 12819062927)) (node (lf 4228325409) (lf 138552827412566) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 124809335472216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227941) (lf 8560081973902582349860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3391851) (lf 8191291221909447508030) (lf 598033)) (node (lf 11879653541) (lf 837768492375031860) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 1022421578413490188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074417) (lf 8191102044336818536462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 981883683873701940) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1022408385213284378) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1153043560330412052) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270046982567772170) (lf 15033475168) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825655849) (lf 8412724206189379584058) (lf 3825655849) (lf 3825655849)) (node (lf 123710025179297) (lf 140752723509296) (lf 123710025179297) (lf 123710025179297)) (node (lf 1157564759124345056) (lf 999920073890840602) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1297089471455625232) (lf 9371756731943835041836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175145189) (lf 140754334580840) (lf 16175145189) (lf 16175145189)) (node (lf 3506491) (lf 1153043561404153892) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 1153022671488221232) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1008900880974053420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497987) (lf 9371927891819419615318) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958115) (lf 1153009474932572172) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3441021) (lf 1153043563551637572) (lf 1006739467)) (node (lf 26941055082509) (lf 963869282075836468) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1022424877082640398) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 1153035863346249742) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 12214902838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 8486529194683838267446) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 1022435873407041568) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153056760913526968) (lf 8191183113528157863958) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805797005) (lf 1026938371845161046) (lf 10805797005) (lf 10805797005)) (node (lf 1024059) (lf 1135024762163740748) (lf 1024059) (lf 1024059)) (node (lf 1859683) (lf 1044959920871243838) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 990893083829141536) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1153049059767681072) (lf 1597579)) (node (lf 1368103) (lf 1135001672419541036) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8855464095949909688410) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 1153035863212032012) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270128132100) (lf 837764097751072812) (lf 140752254074968) (lf 9887797121270128132100)) (node (lf 12819243179) (lf 8855446060660679245876) (lf 12819243179) (lf 12819243179)) (node (lf 1761367) (lf 1022421578950361108) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1153006176934510612) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1026922978682372154) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930775) (lf 12482936890) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 124809335046180) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1153040261929697302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805797007) (lf 1144037459580928096) (lf 10805797007) (lf 10805797007)) (node (lf 140200551866551) (lf 1144052852273938508) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074083391570215076) (lf 1022439174492110918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326231) (lf 990910676015448096) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3514795) (lf 1044956072177893432) (lf 188423)) (node (lf 3825541159) (lf 9371981911925203976236) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 9372081021903331885156) (lf 6107537483) (lf 6107537483)) (node (lf 1974511) (lf 8191029986742780477454) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 1144008872412823596) (lf 3288473615) (lf 3288473615)) (node (lf 7583703085) (lf 12214435894) (lf 7583703085) (lf 7583703085)) (node (lf 122609976533143) (lf 1022418280549646358) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 990893083023835156) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 138547391594572) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8043744288718243676218) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 140752723427366) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099733975230) (lf 8191183115727181119514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966513807) (lf 1144046255808168048) (lf 14966513807) (lf 14966513807)) (node (lf 401441) (lf 131956025983066) (lf 401441) (lf 401441)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 990893084097576996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3408241) (lf 1153040264614051902) (lf 1187975)) (node (lf 15637815465) (lf 8412553066105004310580) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418129) (lf 1022431474018287628) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 1153018271159943182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 1035927976699134006) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210304249880) (lf 1022424877887946778) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249001705) (lf 8559982887014198624278) (lf 17249001705) (lf 17249001705))) (node (node (lf 10404369013426299748362) (lf 15436128358) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416639145) (lf 8855464078357723643962) (lf 12416639145) (lf 12416639145)) (node (lf 123709890961617) (lf 1022424879901212728) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 7674584212968361459744) (lf 3416479) (lf 3416479))) (node (node (lf 15100813465) (lf 8264961094718503436332) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 1026938369496236116) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145129) (lf 7305550241306580729868) (lf 16175145129) (lf 16175145129)) (node (lf 3375425) (lf 7674701309857208188966) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7969876242132420296752) (lf 548899)) (node (lf 88255274414894044227608580) (lf 1144008871808434220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963880284776317062) (lf 9371954913417183887446) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 7969786150348663422988) (lf 1859787) (lf 1859787))) (node (node (lf 2885902347) (lf 3383707) (lf 999920076843630662) (lf 2885902347)) (node (lf 97318390292621) (lf 1144013269855010868) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1022435872199081998) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 140752253468686) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 1035927978779656246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 9371981917422762115126) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 1044959918857977888) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153055660596461752) (lf 1153025968278323222) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14832328845) (lf 1026940570734198874) (lf 14832328845) (lf 14832328845)) (node (lf 434221) (lf 1144034160575987788) (lf 434221) (lf 434221)) (node (lf 1876195) (lf 1022425980218163268) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 990896382364074016) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 8191210153817619808312) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 8855401020266358947884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 9371981937213971415130) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 1153043559793541132) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 94566926155820) (lf 140753059414120) (lf 11610988683)) (node (lf 12819243151) (lf 9371972909123995729972) (lf 12819243151) (lf 12819243151)) (node (lf 48934106488855) (lf 1022431474555158548) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026202252887867526) (lf 1135009369605242938) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 125356808634426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 140752723410980) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 1153049058022850582) (lf 2089087) (lf 2089087))) (node (node (lf 12819112087) (lf 1035953267681312868) (lf 12819112087) (lf 12819112087)) (node (lf 1564855) (lf 16107044948) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798886) (lf 1022435876628267088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1044956070567280672) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3457381) (lf 990899682912272446) (lf 1237127)) (node (lf 7046766629) (lf 819754093865517108) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 1022398488668962828) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 98964972601396) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1035927976699068470) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 1130517865746268182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1153025968144105492) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 139646433067015) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 8855401027962940342330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315872) (lf 1022424879364341808) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304359002337) (lf 7674737332057157451802) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999887088542466190) (lf 6862999537914772619308) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 127558584336488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309873) (lf 1153025969217847332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3359091) (lf 8560289153779092930622) (lf 1187973)) (node (lf 1417387) (lf 12080218164) (lf 1417387) (lf 1417387)) (node (lf 12396716465226405969936) (lf 138003474382860) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057660081) (lf 7674701296663068655630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 1035926879402246196) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8412679167994082541622) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 124809334964250) (lf 15101272265) (lf 15101272265)) (node (lf 16577667257) (lf 990879889018322966) (lf 16577667257) (lf 16577667257))) (node (node (lf 1794203) (lf 16912523388) (lf 1794203) (lf 1794203)) (node (lf 833265998702641304) (lf 9372026955618059157562) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709890896033) (lf 124809335210040) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 7674593220167616217120) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1144034160575987796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 1152999579327774732) (lf 892971) (lf 892971)) (node (lf 3490115) (lf 1153025969352065062) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8560226095687728234544) (lf 1335429)) (node (lf 99517413531813) (lf 125355869110316) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 9371981935014948159574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 8191183108030599725068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 3506559) (lf 8191327260602071187536) (lf 13624254603)) (node (lf 130303739076749) (lf 9371909858729212428340) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380672499858) (lf 140754333843470) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 6051207677487115059220) (lf 2056439) (lf 2056439))) (node (node (lf 12147957909) (lf 12483338298) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 102260219150394) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 1022413883442593828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 7969885235038023893014) (lf 1007675) (lf 1007675))) (node (node (lf 14832279693) (lf 1135026961925505114) (lf 14832279693) (lf 14832279693)) (node (lf 1423205655862738988) (lf 1135030259721961548) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1876069) (lf 138003474841668) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1153029267484344352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3490139) (lf 990899682509619256) (lf 303109)) (node (lf 12282290339) (lf 8855419034664868462636) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 9298185957018279116896) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 1153002877996924942) (lf 15906676909) (lf 15906676909))) (node (node (lf 1215980696489771014) (lf 1008900883457245228) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12819161231) (lf 102266795671606) (lf 12819161231) (lf 12819161231)) (node (lf 103367511432038939215151174) (lf 1044959918052671508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 7231862348601457147924) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 139650460008506) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 1022421580158320678) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 1153009475872096282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841505) (lf 1144039658738401380) (lf 14966841505) (lf 14966841505)) (node (lf 516153) (lf 123159664394326) (lf 516153) (lf 516153)) (node (lf 135805189808295) (lf 1130525566220091472) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3228009) (lf 8191246185913173721150) (lf 204807)) (node (lf 11342766245) (lf 8855256909476329340980) (lf 11342766245) (lf 11342766245)) (node (lf 12248998395249496195084) (lf 1022407284762116108) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510992432) (lf 1153009475066789902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 98964972666932) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 123157516910646) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 990906277163565076) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 14362386518) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 8412697184591615311930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490653) (lf 124809335144496) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050865) (lf 990910675612794906) (lf 17249050865) (lf 17249050865))) (node (node (lf 999903581216882830) (lf 8043591158634331406380) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14161584323) (lf 138553766936676) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 1044959923018727518) (lf 16175145191) (lf 16175145191)) (node (lf 3178809) (lf 8560262117887677497380) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3506547) (lf 1153030369411907652) (lf 1253521)) (node (lf 1400995) (lf 1080962874132234292) (lf 1400995) (lf 1400995)) (node (lf 132506252353681) (lf 140754333827084) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 990899679691046926) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 8265123229802647207990) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002698) (lf 1022407286104293408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443580633) (lf 7674584207470803320854) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698373275) (lf 117656804573268) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 14630469708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345441441) (lf 140754334187576) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 7231916398394055458848) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 8264979109117012951084) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1080990361923141716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 7969669056758351577100) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 999920074696146982) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 7674674293757002055728) (lf 286727)) (node (lf 8338730055520019054755) (lf 94563637755948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 8412697199984778100822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 8191048000041778364428) (lf 2056429) (lf 2056429))) (node (node (lf 1646761) (lf 3375485) (lf 8560262135479863541828) (lf 1646761)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 1080987069898621072) (lf 1022408384407977998) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464106941382832) (lf 990906276760911886) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161207443) (lf 837769595174993974) (lf 14161207443) (lf 14161207443)) (node (lf 3825639461) (lf 9371927874227233570870) (lf 3825639461) (lf 3825639461)) (node (lf 122610379350227) (lf 1022424878290599968) (lf 122610379350227) (lf 122610379350227)) (node (lf 17248755897) (lf 1153012774138593302) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698373275) (lf 138547525812308) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 17046683724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 1022435875420307518) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260685) (lf 7010591498306157215776) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3490135) (lf 999920075367235632) (lf 1597575)) (node (lf 8412526037914533249156) (lf 981879282807242796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 9298167939321234718810) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 7674737324360576057356) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 810742499852582956) (lf 1153043564356943952) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 9371927873127721943092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 1022408384810631188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 6051225691885624573972) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 981886982274367546) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098979476296204436) (lf 1080966172667117626) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353243) (lf 1022425978070679588) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 120956615032972) (lf 1035951068658057312) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705591) (lf 1144040757645852748) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 990906277968871456) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3408225) (lf 1153035866164822072) (lf 1613957)) (node (lf 1384489) (lf 9371954890327439704108) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 9372081019704308629600) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 7674521152677973508110) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 1187857) (lf 1187857)) (node (lf 1071961176731336846) (lf 8412553067204515938358) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 7231952420594004721684) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 125353251864652) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 1080966172667183162) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621479638) (lf 124809335062566) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358756543) (lf 7969786158045244817434) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966546575) (lf 1135039056419192944) (lf 14966546575) (lf 14966546575)) (node (lf 4228259873) (lf 139652339056726) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 138003475005528) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 1153018272636338212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3457387) (lf 8560226103384309628990) (lf 598041)) (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 1153012773601722382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 963870381587464246) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 1022413882771505178) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 6051225692985136201750) (lf 16577781975) (lf 16577781975))) (node (node (lf 1270064574753816586) (lf 15033491552) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 8855446063959214129210) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345490641) (lf 140749300523056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 140752253567002) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 6863008545114027376684) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 5534662810227242549260) (lf 15638241481) (lf 15638241481)) (node (lf 3522875) (lf 1153018272770555942) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 990896383437815856) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1035922479140929580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 8412724221582542372950) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056431) (lf 7969732107153134878732) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 3473789) (lf 1153049061109858372) (lf 1812045835)) (node (lf 3288702989) (lf 1008905279020630068) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 1022425976594284558) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8560262105793049591822) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 8855464076158700388406) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439131) (lf 124809335013408) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760913395896) (lf 7969849206241004863510) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14832378011) (lf 1080981565829988359) (lf 14832378011) (lf 14832378011)) (node (lf 3959857197) (lf 1144031961552699468) (lf 3959857197) (lf 3959857197)) (node (lf 827491) (lf 140750239850558) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 1153022670414479392) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7674701319752812838968) (lf 1335443)) (node (lf 56628540153895) (lf 1144008871808499756) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352521) (lf 9298185953719744233562) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1153040261258608652) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270329483268) (lf 94566926090284) (lf 1153043564893814872) (lf 9887797121270329483268)) (node (lf 11879669903) (lf 9298167918430513791028) (lf 11879669903) (lf 11879669903)) (node (lf 52232775721031) (lf 1022424877485293588) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 1035930177937129530) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034775) (lf 138003474579492) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609606975708) (lf 999920073622405142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12819112091) (lf 1144037459110920199) (lf 12819112091) (lf 12819112091)) (node (lf 1564859) (lf 14362001492) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1044959921408114758) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 8560262115688654241824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3375461) (lf 140752253812792) (lf 319495)) (node (lf 7046766631) (lf 9372026947921477763116) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 9372081023002843512934) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 819754097153851444) (lf 5435957263) (lf 5435957263)) (node (lf 7583703057) (lf 100061195894838) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068439) (lf 1022424877619511318) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 7674701299961603538964) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 138547525812300) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 8265105217603160948794) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 140754334040102) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099197104318) (lf 1153025968546758682) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966841495) (lf 1144052852743716988) (lf 14966841495) (lf 14966841495)) (node (lf 3825606689) (lf 138553095848026) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227497) (lf 140754334449752) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227943) (lf 7674701308757696561188) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3441009) (lf 999920076306759742) (lf 1253511)) (node (lf 15637881001) (lf 8855274923874838855732) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192777) (lf 1130517865075179532) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 7305739393590442262542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1144014369366638646) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 1022431474957811738) (lf 15101272279) (lf 15101272279)) (node (lf 17249001689) (lf 6051252714582900473878) (lf 17249001689) (lf 17249001689))) (node (node (lf 1269907) (lf 15436144742) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9298185936127558189114) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474265) (lf 1022425979412856888) (lf 141302345474265) (lf 141302345474265)) (node (lf 3514795) (lf 990882088712699936) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 8855256905078282829868) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1135024762163740756) (lf 55531042086981) (lf 55531042086981)) (node (lf 8855486620552901755048) (lf 7674485122781442850828) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473729) (lf 7969849215037097885734) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 1153029268558086192) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 11543412780) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035937878814244998) (lf 8486529212276024311894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 8191147079233580695564) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 3408255) (lf 140752253927494) (lf 9597722763)) (node (lf 95119232770189) (lf 8043744285419708792884) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 124809334865934) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1153043559927758862) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 1035927978913873974) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 9372026953419035902006) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 140752723378208) (lf 122610245001371) (lf 122610245001371)) (node (lf 1024123) (lf 7969876227838769135638) (lf 1024123) (lf 1024123))) (node (node (lf 10805747853) (lf 1026940570868416602) (lf 10805747853) (lf 10805747853)) (node (lf 1024053) (lf 1026943867054456908) (lf 1024053) (lf 1024053)) (node (lf 1892579) (lf 1022431477776384068) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 1153025968949411872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3391835) (lf 8560145035292481929272) (lf 1089541)) (node (lf 10847144912192706764806) (lf 9298122878036193493036) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027399367) (lf 9372026973210245202010) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 5534689832924518449166) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 963864887317676076) (lf 1153049062854688862) (lf 11611021453)) (node (lf 16040583345) (lf 9371981916323250487348) (lf 16040583345) (lf 16040583345)) (node (lf 52232641470487) (lf 1022435872601735188) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566517) (lf 1153009475469443092) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 1135009369739460666) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 126456320278586) (lf 105015777091763) (lf 105015777091763)) (node (lf 1576329145255452758) (lf 140754334023716) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 14093884496544902529118) (lf 6051252716781923729434) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595735) (lf 1135032459349426276) (lf 14966595735) (lf 14966595735)) (node (lf 17114325175) (lf 16912449620) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563297027211302) (lf 124809335406672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 140752253616160) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3506533) (lf 8191237178713918963774) (lf 1368199)) (node (lf 3825606697) (lf 8264961099116549947444) (lf 3825606697) (lf 3825606697)) (node (lf 59928820162629) (lf 1022399588180606988) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 7674566188674247294990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 98965106819124) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 1080963973643862070) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 1022435872735952918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 139647037456460) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 9298122885732774887482) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 1022425978875985968) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249067249) (lf 990906277566218266) (lf 17249067249) (lf 17249067249))) (node (node (lf 999903581619568790) (lf 810742496027377708) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97322144410151951708749891) (lf 138553498501216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160193960214593576) (lf 138004280344680) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424565) (lf 7674728330355460833316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1153043563148984382) (lf 1253509)) (node (lf 11611234467) (lf 963869282075770932) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078722576) (lf 1022439170599796748) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314385) (lf 990896381156114446) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812127763) (lf 1080962875541815348) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8486466144289054965814) (lf 12282388643) (lf 12282388643)) (node (lf 15101272217) (lf 1022439171539320858) (lf 15101272217) (lf 15101272217)) (node (lf 17248985321) (lf 8560009908611962896406) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 1022439173552586808) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211529) (lf 7969741125347505913888) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 837764094328520748) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1080987063388209236) (lf 125907571876035) (lf 125907571876035)) (node (lf 909411) (lf 5903624713299868942348) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 1153029267886997542) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1153035865627951152) (lf 1597573)) (node (lf 125906229469349) (lf 131952938975276) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7969849200743446724620) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3539327) (lf 8560262142076933308496) (lf 10403045515)) (node (lf 792728653582860428) (lf 8265123228703135580212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1022399588717477908) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 7231799298206673846292) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 963872580610654266) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 1022418281489170468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 990900779739562006) (lf 2072827) (lf 2072827))) (node (node (lf 87971266199692) (lf 1144034161046044762) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 1144037459110920268) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1022439174357893188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 7674737335355692335136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3539291) (lf 8191237175415384080440) (lf 565253)) (node (lf 15503515811) (lf 9298140892434703007788) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 9371972933313251541088) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 5682272792713718054926) (lf 16980484269) (lf 16980484269))) (node (node (lf 148435143614470) (lf 1026915281966759980) (lf 148435143614470) (lf 148435143614470)) (node (lf 855780697633505422) (lf 837769591886659638) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038939215151126) (lf 140752723279892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072821) (lf 7674584206371291693076) (lf 2072821) (lf 2072821))) (node (node (lf 5972893719) (lf 1089612) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 963872580610719802) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699612375) (lf 1022424878693253158) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 6493992588950267789338) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403111055) (lf 1080990363332509798) (lf 10403111055) (lf 10403111055)) (node (lf 516145) (lf 125358687682646) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 1044959922079203408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326241) (lf 7674638258362913259556) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598023) (lf 3260777) (lf 1153030369009254462) (lf 598023)) (node (lf 11879653543) (lf 9371765743541136310324) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 1022408384273760268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 1153011674090078222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 98961684070407) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 125356540198966) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 140754333909014) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 8191291198819703324692) (lf 2023607) (lf 2023607))) (node (node (lf 14564139161) (lf 14362402902) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 123710025212065) (lf 1022439173015715888) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249050849) (lf 8191327230915257237530) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 8264952087519248678956) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 140752723886174) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227961) (lf 999920074561929252) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384593) (lf 3252619) (lf 7969930296323065118788) (lf 1384593)) (node (lf 1532075) (lf 1135006070465986612) (lf 1532075) (lf 1532075)) (node (lf 131956429430984) (lf 1022398488803180558) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464107210014928) (lf 1153029266276384782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 8412697182392592056374) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696389844703002650) (lf 1022408385615937568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16443580601) (lf 7969732112650693017622) (lf 16443580601) (lf 16443580601))) (node (node (lf 12550627475) (lf 123154362794068) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 15033172044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345375905) (lf 1022424880303865918) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 8412553061706957799468) (lf 12013838499) (lf 12013838499)) (node (lf 125357547602052) (lf 1144040757645852756) (lf 125357547602052) (lf 125357547602052)) (node (lf 614443) (lf 990874390789013516) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 140752253665318) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 990893084902883376) (lf 548871)) (node (lf 1351717) (lf 963864884029259820) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8855419057754612645974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 6051252709085342334988) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 999920076709412932) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 138550545711156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898621072) (lf 1022413881966198798) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818463007429755056) (lf 8191291195521168441358) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013756563) (lf 837769595309211702) (lf 12013756563) (lf 12013756563)) (node (lf 3825639445) (lf 8412724203990356328502) (lf 3825639445) (lf 3825639445)) (node (lf 122610379350219) (lf 1022425977802244128) (lf 122610379350219) (lf 122610379350219)) (node (lf 15638143161) (lf 1153018271696814102) (lf 15638143161) (lf 15638143161))) (node (node (lf 120409073868939) (lf 139646903238740) (lf 120409073868939) (lf 120409073868939)) (node (lf 483381) (lf 138546787287116) (lf 483381) (lf 483381)) (node (lf 9445746397715736690848) (lf 124809335259198) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293453) (lf 7674674284960909033504) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3178841) (lf 140752253747248) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008900880974118956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 9371954915616207143002) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 8191291194421656813580) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797105876965343236) (lf 819749699107340332) (lf 1153049061915164752) (lf 9887797105876965343236)) (node (lf 1062946280693858444) (lf 8412724202890844700724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 1022413882368851988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 6493947549655459119124) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044238822162438) (lf 981886982408585274) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 1135009369000869946) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 1022431475628900388) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 1153035863883120662) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120957017686156) (lf 1080987064931844192) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819325111) (lf 1135039055815114828) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3440993) (lf 990910677626060856) (lf 1105927)) (node (lf 2751782949) (lf 9298185928430976794668) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 9371981942711529554020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194343) (lf 7969669057857863204878) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 1135001673158066220) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176328683662) (lf 8855274924974350483510) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609976631447) (lf 1022408384944848918) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 7674674278363839266836) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 126452763508812) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 1135009369000935482) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 1022439172344627238) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8560081968405024210970) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966841499) (lf 1135039056553410672) (lf 14966841499) (lf 14966841499)) (node (lf 466993) (lf 123159932829786) (lf 466993) (lf 466993)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309861) (lf 7231952429390097743908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3285391) (lf 1153035866567475262) (lf 598057)) (node (lf 15637749925) (lf 8043618184630142189620) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 1130511268005314572) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363505) (lf 7674638246268285353998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 981884780365381686) (lf 3557187619) (lf 3557187619)) (node (lf 12691760790363645214744) (lf 1022418280818081818) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781943) (lf 7231817313704694988822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270064576834265106) (lf 15301910628) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101717107974297) (lf 9298167921729048674362) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025113761) (lf 140754334122032) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 1153043560733065242) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 819749695282135084) (lf 1319057) (lf 1319057)) (node (lf 46734412128323) (lf 139654083887216) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638241449) (lf 5903597691702104670220) (lf 15638241449) (lf 15638241449)) (node (lf 3309885) (lf 990893084231794726) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 1153025970023153712) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1080958476085723180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1153011673955860492) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3506557) (lf 1153035867104346182) (lf 1812062219)) (node (lf 3020201997) (lf 1026919677798547508) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 1022431474152505358) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1153040261392826382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801122323) (lf 1008906381149601846) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 9371972910223507357750) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 138003474546720) (lf 121510733373595) (lf 121510733373595)) (node (lf 1108019664322756792) (lf 990896381692985366) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10403094669) (lf 1135024762902249558) (lf 10403094669) (lf 10403094669)) (node (lf 8389091381) (lf 1008926169741606988) (lf 8389091381) (lf 8389091381)) (node (lf 843875) (lf 140752723623998) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 7674701306558673305632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3293529) (lf 7969849224932702535736) (lf 1597587)) (node (lf 10846928731713944436742) (lf 8043744281021662281772) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047094345) (lf 9371972930014716657754) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 999920072951316492) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940491) (lf 11543814188) (lf 1044957174105440350) (lf 9731940491)) (node (lf 12819243175) (lf 9371954894725486215220) (lf 12819243175) (lf 12819243175)) (node (lf 65427317923927) (lf 1130511268542185492) (lf 65427317923927) (lf 65427317923927)) (node (lf 9224480056518695862450) (lf 7969714097152671875092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1080966174076698682) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 119859250413626) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 1022439172210409508) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606910172) (lf 140752253534230) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14966595739) (lf 1144037459715145824) (lf 14966595739) (lf 14966595739)) (node (lf 17114325179) (lf 14630469716) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 140752723689542) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 1153040262600785952) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3391845) (lf 8560289150480558047288) (lf 581639)) (node (lf 3288670245) (lf 9372080991117006307372) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 9372081028500401651824) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 8559982882616152113166) (lf 1958119) (lf 1958119))) (node (node (lf 2214731789) (lf 819754097288069172) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 981884780365316150) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 1022425977131155478) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7969849205141493235732) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 139646433067013) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 8412679170193105797178) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287299617) (lf 1022418282294476848) (lf 53332287299617) (lf 53332287299617)) (node (lf 9408965512754617893054) (lf 7674728324857902694426) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841487) (lf 1144052852273938439) (lf 14966841487) (lf 14966841487)) (node (lf 1441185969377509408) (lf 139652607492186) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108807456308923179341512744) (lf 124809469722718) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 7969849213937586257956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3457393) (lf 1044956072580546622) (lf 1384583)) (node (lf 1400875) (lf 9297996781644673400884) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1022435872064864268) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 8191183109130111352846) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 1035926879268028468) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8043744286519220420662) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 1130517866014703642) (lf 14564384969) (lf 14564384969)) (node (lf 17249001657) (lf 7231844335302459260950) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269899) (lf 16107217008) (lf 1269899) (lf 1269899)) (node (lf 12416622761) (lf 9371972912422530613306) (lf 12416622761) (lf 12416622761)) (node (lf 123709890961569) (lf 1022431476971077688) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 8560027928508030550048) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 9371765739143089799212) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 1144031961552699476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 8190993956846249820172) (lf 909421) (lf 909421)) (node (lf 3522881) (lf 990896382766727206) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1153030368069730352) (lf 1138821)) (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 9371972927815693402198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 1153018271025725452) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3441023) (lf 1153043563685855302) (lf 10403029131)) (node (lf 97318390243469) (lf 8265105214304626065460) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1153049057485979662) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 1135007170581987382) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025317) (lf 9372080996614564446262) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410684874907) (lf 140754333990944) (lf 120410684874907) (lf 120410684874907)) (node (lf 1040507) (lf 990899680227917846) (lf 1040507) (lf 1040507))) (node (node (lf 14832378005) (lf 1035947770123173978) (lf 14832378005) (lf 14832378005)) (node (lf 1024045) (lf 1035951066443415628) (lf 1024045) (lf 1024045)) (node (lf 1859779) (lf 1022435875822960708) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 7674728328156437577760) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3440987) (lf 1153025970560024632) (lf 106501)) (node (lf 12282306727) (lf 9371909854331165917228) (lf 12282306727) (lf 12282306727)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 7674512145478718750734) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 981879285692973100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468623) (lf 9372026952319524274228) (lf 16040468623) (lf 16040468623)) (node (lf 52232641372183) (lf 124809334915092) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 6493992585651732906004) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 1144016568860000314) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321435) (lf 1022413883576811558) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544902529086) (lf 7231844337501482516506) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819112079) (lf 1135032459483644004) (lf 12819112079) (lf 12819112079)) (node (lf 17114325175) (lf 17046683732) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 138003474939984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 1153043561135718432) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1153029269497610302) (lf 1630343)) (node (lf 7046832169) (lf 8412535051706494795828) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1022401787203895308) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 990879888481452046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 12080685108) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 1144014369366573110) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 124809334931478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089207) (lf 990899680093700116) (lf 2089207) (lf 2089207))) (node (node (lf 14563877013) (lf 1089620) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 9371909862027747311674) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025212121) (lf 1022431476434206768) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249067233) (lf 8560226083593100328986) (lf 17249067233) (lf 17249067233))) (node (node (lf 999903581619568782) (lf 98967589650476) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 17181728988) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 1153029267752779812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1153049060707205182) (lf 1384581)) (node (lf 12550774955) (lf 1008905279020564532) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461164236816) (lf 1044959917515800588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419314353) (lf 1153025967741452302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422773267) (lf 1080962874132037639) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 8855401025763917086774) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905540248) (lf 1044959918455324698) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248985305) (lf 1153009475603660822) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627467) (lf 17046741118) (lf 12550627467) (lf 12550627467)) (node (lf 4228341787) (lf 688204) (lf 4228341787) (lf 4228341787)) (node (lf 141302345441489) (lf 1044959920468590648) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227913) (lf 6789194540624220913696) (lf 3227913) (lf 3227913))) (node (node (lf 3422904355) (lf 7896044227642150830124) (lf 3422904355) (lf 3422904355)) (node (lf 109964384813188) (lf 1144037459110920276) (lf 109964384813188) (lf 109964384813188)) (node (lf 909387) (lf 7674512144379207122956) (lf 909387) (lf 909387)) (node (lf 3260741) (lf 7969930279830390702118) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 990910677089189936) (lf 1138823)) (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 9372081014206750490710) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 990896381021896716) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 98965106622469) (lf 1153040265822011472) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 8412697181293080428596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7969669061156398088212) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 981886979388571706) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 1022421580024102948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 1153030366324899862) (lf 2089211) (lf 2089211))) (node (node (lf 990879889287708812) (lf 1144034161180262490) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228341815) (lf 1080989262411497548) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 1044959921273897028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 7969885240535582031904) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3162463) (lf 8191246182614638837816) (lf 1155205)) (node (lf 127005875298467) (lf 9371927868729675431980) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 9298194964217533874272) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 5903633721598635327502) (lf 1957999) (lf 1957999))) (node (node (lf 148435076464646) (lf 1035922481221517356) (lf 148435076464646) (lf 148435076464646)) (node (lf 1071961176731369638) (lf 7896044233139708969014) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441748119) (lf 140754333892628) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 7969732111551181389844) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 1105996) (lf 2214797333) (lf 2214797333)) (node (lf 135802505339063) (lf 981886979388637242) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967070935) (lf 1022425978204897318) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953183) (lf 7969732114849716273178) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819062935) (lf 1135033558861054054) (lf 12819062935) (lf 12819062935)) (node (lf 516129) (lf 126458199326806) (lf 516129) (lf 516129)) (node (lf 9076870068535266394278) (lf 140752723771472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178789) (lf 7969786163542802956324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3309929) (lf 7969930293024530235454) (lf 204817)) (node (lf 12416524455) (lf 837768491838160948) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 1022413881831981068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312604388730732592) (lf 7305658328797149446158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 98965106884660) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 131953610063926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 1022405086678351898) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 1153035863748902932) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 9298140900131284402234) (lf 3825655861) (lf 3825655861)) (node (lf 123710025179345) (lf 1044959919931719728) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304224686305) (lf 8560262112390119358490) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509830169) (lf 8855247897879028072492) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 140754334498910) (lf 15638257865) (lf 15638257865)) (node (lf 3277113) (lf 1044956070835716132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3449251) (lf 990906280384790596) (lf 1646737)) (node (lf 1400971) (lf 1144013269854945332) (lf 1400971) (lf 1400971)) (node (lf 123159329702032) (lf 1022399588314824718) (lf 123159329702032) (lf 123159329702032)) (node (lf 9445818464107210014896) (lf 7674737325460087685134) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161191059) (lf 1144013270325116980) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8486484158687564480566) (lf 1482805) (lf 1482805)) (node (lf 12765696389844702937114) (lf 1022413883174158368) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16443449529) (lf 7305658333195195957270) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698111123) (lf 125351037140999) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078618) (lf 15301640268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9445746397716005191888) (lf 1022425979815510078) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178765) (lf 7969786161343779700768) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 9297996777246626889772) (lf 11476983971) (lf 11476983971)) (node (lf 125357748953220) (lf 1144046255204073556) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133264657432618) (lf 8191029985643268849676) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227975) (lf 1153043561538371622) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a8e3c051238b015416051c381c20b0a8e0c39f162d46fe19988970fb321fc3ec51bd8a52069a8ddc6b910ef21fc43b868ea37321f441551b78f6a46d6440878aa35f20ac8d6c87d0f71378e1d083a31591291e408894591061e02496cbcd0a662f0a495c15b11fb03a404348d1915627f4351869b0c1a1a4c33f867d0e1646b413480ed11fa24ac043910700ae16fc46889c091fb23f4495c043008a378c69a859d1b4523f607686930d361c2c13491ad010e441c30686a30d3616fc02b872311a20e2c49648d19bc635342d78db0915727f4351869b0c1a1a4c8d7892b0bc619fc33e85a70e1616a413480ed008a021c47e8723072e0e541c588ab043e234247ec723126a0e241c388c7043e23f2495c9fd0c1a251449582690bd619fa4fec69b0c1a1a4c2f4867d136f1104384492ba35e185c306872313fa1a0c4958b6d136a26dc04380e70546291a495c7231ace0e2c1e5892b1252345c8d9c0eb010d27f68d7872323660e5c1c589fd125624a48cf51b3a35e1c8c5b689b5136e021c16e8a478712291a4a2d1af0d361a4c38585eb0bd235ec1e483c71a2e359c33c8944a36302d415151af8d361c8c34991ad235e1c346bd815b0792345a8d7c5e306e246bc5b68387156146be1b885e314d70e541c58a6aa35b1a6c349870902ba1c2a4a2c60d0d0625140748969010d46ae3c088830f4546a62978c04932b37643908528932726544c98086a34f14cc5de51a580d208348d1c7c10ee90ffe02283fe8ef31de408988670f3546868d0877688ef10b40a3854f09d611dc41591a190fa204a8cfc2dd010d25166e08045007e368c63d84571289467602882c68f8721f43e1519b937226ec043519981c2021a8cbc15d010d465616a91938c960b0a8c8d0c70d6617c4393518f89220f7c209517f8e42147428d860f22fd46368bc851f0c36126424b827904ea00ca8c5c1712195458638f865122c1462638f86df0c9a1d228c3c71b074a2242873c55521ce20ca411c87f104546160ae82690fe303b404347e58fe21f9242bc87110ad460e0b981d4a303196c16482bea2ff1a7c3a7517d891e14b427d517b8d96191439a51798c261aa428f5177887e021a1c1c723217e0e0c86082f905f645623d6c8810f5944968928068a17f1c8c30c8281050642fa3eec87d0fb91f8642087e0897b123c25e51758252021a3b8c6430ee1219632187348bff21942ff51738c921d1a8abc64b057d221e39186ad05f20bec8ab85208ed71dac44351478e32112c3169146a2a309f430d47718e3220d43b89150a2e305c48b4437d8e4609f41d7865106fa1a843a7477190661cd43b88689110a1c9a8b7c8931065454638c84ff09fa17dc8a8473b8e2e1cea0c3c7230506061c1c150d78e46435a448c6cf0e7120d638a8891112a1dc43b58885106a13fc27e85f10d161c9a8b6c6430d9e1cd289cc72305e644e28b5c4df097945a639182f307520dfa8b3c723075a0e128b2c6e902620d6a26cc62d22c5134e26c869f09a5458e38b8727225a1cde38b86cb0c8a1cda2dac58f0b6945861d78748a2bf0ed43a448618ee221842ff515d8c6e20ee16a829e8edb1db441d515b911220d28acc44f22af113401951558e6a120e2418834a2a70b2c32d51518d1a1cd28a7c5970b3200ca8a6c4910a7e1482405c8711015452e32d8887111221aa8a4d0c310d1451e44a876b106a22443b888850e4e1a2c27d51458c86450e38b8736a2830b2c32e47ef8e460eb43f7513f8b261b0c31c85a8a2631c8c898513d8b2618ec885513b8dd204c41aa512da25a224289cc3a906f944de24886e90a7e04c426d47358e2e1cd289ac4fb08be44ce4198893100d44c60b88384a25f20cc896c893110944ae3278242a25303e408e51278c9e43da892c8670ef1448e021825b03f20892890c33d06e50c9601e8143093e045a18dc31b0d320c9288fc797223b220c3db41698922146a0b3c1690012059a07fc0ff01fa1aba88dc2ed06f944661758354a1771b9c85d4ec98d421ab4268430186060c047644f9d9f3a3e7c2108fa29f3b108c2168f9ca22f01040aa8086a20b16dc21c9104a22b16542dc861aa22707e411151118d820c7a1fcc5930b2e0fe2887c25d04b60a7a886c3dd0825442e39182770c3544061399100a20b0154882510984ae094c7b4510780aa097c0435105848600c420b51038cea121a880c64f058143fe02b8439010d43f61b990fb8d820c8a87cc19506451f0644187c0a1ef096c02a81f904851fee44087faa1eb1c7431c86c30e5543ce2218086a1e301ec27b44bb8916137c25d50ef8db613bc26850ed82fe060c01950eb89221c84290844d082943a68698550a1cf224c42144838ed6225223ec47d00fe120a867c13103b542f685e85208c57163435c862b219d439609884d4a1c70bb419150e183aa437e15981d2a1bb028410382a4a1b71c7431e86bd0e5543662c985a6a1af0dfc1c086990c121cc23f7c17106fd1dbe3b787eea1ab10f438450d3a186210a868c21b010d433e10485a2a19b1c5c41988350ee21dac44288950e4e17bc39a50cb84ee0e02864c78b1102203a431c5ff112a222443150c78e32123427d50c587ae10cc35f83faa187224c44850c18a3e1ab41c150bf8a3e42f624b8499006542ee2ca864f0482170a85cc6e30e9d42de03d808105bd) (ReplayFast.packedGroup 6 0x1dee439868e87ab1fcc1ea40698efa01a23bac77b00d11dce3ba80688ecf1dcc03440158ece00523b4c76900291d963b28014a4430fb431486b708c2028415282070b450dee38d837a8e4f1c54393473d8e2e1cf227fc71909fd140e38c850289f71c6427d44fd8e3213f2280c7190a0116862c685a08b4716342d1520b80ae482a8f9c59723e5192638f8648826b1c7409a518f80ae463a865c7232195462e391918aa32b09cc8ca51738e3e45ca895c055225544a60209128a29b1c848a641698e4205a288dc7232235443602b910ca227096c889510584c24412121c0550485105e02b84168837015c20d441580ae1052209c0570825106602b84188e971c7c3a547498e3e1d223a6c71f0e991d1e38f87468e9f1c7c3a750b98e3e42e2111c04304451476390851c8a371c8428d43858e460e12290c7210a41146639085188a3f1c8428f472d8e3a1cb2102c59904090f8e2cb83e28b8716542e1413380a604ca05bc03f016d0476020811c8b53164c2d445c18b2a17022dfc5950b7d16f62ca85bc8443010c1104229808608a2112c0430449089e021822687ef01141fb43fd808a0ff21fdc04507f50dfe391837e87031c8c1c045ab8b2616aa398c71d0e611cbe38e872e8e571c7439547298e3a1ca2901c715240547a602191e8915718cc4554da38c6e368a8bcc72122f10fe602283f8a18b01148624e0f851a0a24707521f80d204443cb8774a43b105c2cb83df0d5d486e357810b2429486630a828305021abc90bc493092a00ca90ac615242946860a1803d23414856309809f229d484e1a981cd06ad48461f08451004e126a907c1a70342025c05b45b38c8a16ca906c27301c2039c16090f70541482e1ee8414a4131a5434e870893fb165412089fca40f1afc2c985a90e1609948f752058d7e178c38452038e321c5c61b51f5a3ea480602b84d2a3ff41441e68fb6a3fb1b2c3668c18a3f714e487251ed86da47b2846cbd50a622f0a7facff52119169e35f90d50b4d1c4e3898bd4a3ef04ac27891f6a3f33e642ce8f6ca3eb1b6c26991f509a947de36d84d309aa10d48fac3df08291c4e2978bcc8e231c443488712a3e710dc21e83e29a9b13cc6a651f182a2053c38651ef8e121c2c0ae8372a3db0dac04351eb8dba17ac1b5870aa3d301bc0118224a3cf014c02a835a82531b741b6812906a94796861884ca3c31a5c25f870ca3bf16544fe46498dae19226e6cda31b9a477c8f051e387460e8448251e1872e0e2c45451df9b9a478413e91dea2c31b5c8b051e1872a37328efc03f00860e5c8ee82a511494776020804323b71b0487151d98f5a058a4fec5db0db227f28e9c5db0c8e19fa8e2c48f0a6613f28d1c5330e69468624f91d89feb3fd42d7907aa2670bf43574d238d82348a6e6cda3118a010c09a91a12346245c1c988fb1b9a44cc499839f1fa5468e6d188c5238a348c8d151c58d82468e1c988faa343011445589b51b46231409a91a09b9b368c6e688c4a343082447d8dcd1b6244ce13e911a9b9b0eb46d8c3891265368e01f804305aa09cc1504d7b85c60d7c1984d358c221a0a691c04100860bac1b483209a2f091c6a44cdda3a601a265fc2ad05660e12657c06923a602b2633c3ed1fad1926324874893fb191c2df48339066224c4218550928f44cc22c48d18db613b438448ab8b261afc2f185a6826b185c45588d1026a010c01f894713fa00fc02288171295251e09a803f008a23442ed88ab0e3e1c8c31386b118ce31ec40b894712320e848b14c7b871624da633c8ab026a00fc02188d10c2e27f633c82a10e4631ec4b9872313fa319a429c87110a531ee48c894b072222b2633c91f072222ca4fec041007e010c02286a70d260fb46338caf1a460a3c18583231149205e6e08da308ae31ea05ec049017916c632285b08eef21f43bb80688f7b205c0f187e90f791e068d08068826b1a4c34d89fd11a217ac30681350d0622ac69a91c50bb6194c68b87810e0e0f246bd482b80d2468c105478b90a221fc44547819b821a4c34d91c51a2e035c3868dcd085a051c2a784751026203c408887d1102220c415878b0f0213ac27484ab19ba105c1eb8da3007a0fb424f8cbf1bb2445c0cd80df18f6326c04580a699bb36c402784b319ba053c04380e501be31ec64d808b017547460a78086a35f46bc27451c5925623f43864ddf904e1e8644087a09a9b13d404348fd82b223f269acd350e0e377c6a64875911221d43474ddf8d4a014c02b869b09ae25746e684b31b6135360298cdc9a6b015402986a70d360d5c4868cdd1a6a0cb46bd4d3580aa35324cac4b312b904d645588d113fa265434d869323a21c3433c85db0bd6166c6b38dcd238a021c88b813506e205640a7836d197e345c66e803901e203540258ddf0486448c0188d3507f6093c6d18429093e1de63bc80689bbf012c6b380d50c2e183416082bf039e377c258854b239e46b60f191ad0f4947668ea811323af20a43cbc8830f2d265623d8994a3ab10a427551d3928a1dd28e8c6790e0e474c0758d7b23a2359a8e9c7070cf217ac6bd8d67238a021c0ad91d1879a345a8e2c60d00a2185c8e251cf81e2048a8e6c71f239a2eee5dd852d0a5e2f125ddcbd70a662eea8e6c721178e1c8438f8bcf177314c45dc51cb988a30942998c10a23b44743c051c988f6)) (q (ReplayFast.packedGroup 6 0x195c85a45c9807617242e391a4a693021403e8484a68f098c152514b8c42452a9a2c4250eed4d0e1759318a6831b9c32782410b7d4cfe3038619053d4cf631e83598d8a1cc21a8c3590d420d4299dc14301e212cc0925339804a0fda60cc0db1831041e08386aea66f07f411253358ad613da999c111001202921a2c6bf0b510ce61a283390d5d1f1e3e38786a66316941fd532f81e6044a996c7a326571e5c089532981e2044c3ca87a110e14c9e3e3879ca643022c9905325928a1e32971c11125c6048a990c0bb26421e32991c0f502ca048c3d287b0a6432514053531f8d561a741ab531d84c608928a5d14b0e4d4c6e1328222a6331b741a953178f1e1e940915177808a45da98ac5a507fd4c4e39189d30e461c7498989e194de0e244f053138e461c741c9838713fd306604a80b696a32d441c58c18a623126c357530f891e122c5f852eb87164baa986c39713ed4c2e298853318414c2607a8120a60f032c0648f7ca60b023c05d4e5381ae03347294ebb807200f401d8ebaa607369c6a185af1b914c063e387748bab1dd441f85d497e7123c2458bf2a5ff407c2a79018a5fb485c26a52fb821600ca860c43321814be60fa820aa5ef0a5c11152f58616349c6948cfb1a424bce2a791a0a5e332ec977c30b1a6146a660b91a918194bb63589162a5d70e2451a52e98a9e03c48d049d3872e0e2c1ca89d2a1a71cec8698554a5cf122c25252e582224b8e3cb87a2a5c30b2405082a2a53b0b8c94e52df84fa446a96ec25322494b6e31492b2a5b3112c23052d7955630e41048a40a57f1b7495f52d584820d6a969c36925894b4644d888f259f1cec39c85ef259b1a2439352cb8c220e12964c2f30d5d49a626e9268a57f1b0495f52c784121ae42d052c585d64442961c6c50e5521e6371865110f14b0635e870ca57f0da438652bd85d60da418e52bb84e60a8a95cc27305854ade36386aea56b09cc30d44fd891a13f2959c3ed0b454ac610f8322a55f0bb493f52ad85da486488d52318d8e48c2955c727225a1ce2954d21922cd4a9e36390d8a54b17ec27d52a3812a00ca950c2ed22cd4a7e10f85a8a53b163c3698876a5370bb41bf52998eee1e3a94bc11b010d45ae245916aa52b1864151529380f6121a948c2ed063d4a3e10f928d8c7616aa945c6b3238a44bc85e528982f60e0a943c63d0e614a1636684df0e72434c2a9528384ee44c2940c2ed0d5d49fe13e91668f031e04239527d8eda226c39c527b912a1dac39352798c4e1ac4393527784ee446a93ac215053d49ae246926aa4db1acc36684df24da154a939c3db07ed49c636f864d0e8d433686684fb0be217dc393912d0e6949be35d8876a4d71acc44490cd09f62254935526d908a210c3b590c30e4e17bc39a526b8bee1cd2934c5c50e11499e3b684fca4cb193c2de526383fa0882930c3d70825497e31484df0d6e122c92ec3ed0942116492dc80b1039496632686df086e11142de47298a4e1ca292bc15506e5495624f8ee2a4a71db444d917aa4a3456c27d524f8a4e15fa926c7090d820dca925c6b32389492631c86c30e51491e21b84390e1149167d78fa109663bda2d3c5e50b4d490e43a8894a45318e4914524187da44d291fc26d0bd948f613b9166a47709a41b952398eea48de3e7822ea46b0b0c162827b048548ce12687769eeb3dd42d78faca3ff47fc81450eb8c5243aa89ad135217948c610f831ca45f22548ad90bc9113456c3b58888a45b0fb426f848b0d6e1282915c7650f1948a636190d8a44f149c39652258ca2488e36b8746a41b112c42f474d8ca21d328fdc59f23ef12848f0c81f10a9473e2928728a38b18b439351918c5a46448978726a323123c8c6c44b09f545f635e870aa2bf09ac2f651358942448640d8836a1d70fb42cf50c187ae105a85ec44b218d32be01b8cae997f1c848c648fd8e3244d2449c2d32419224603691f691131c548c848838e4242f22d3c5930b4d11de06b84769103015c875487f8e4643022d9c58f0b6521f637491fa90f71a7c8f048798e3e457a439c723197d21c602591ce8b63163c2d8486f84d223f2433c7172389217e38c917c90bb053c890485b8e2e22422cfc58d0b3d044601c8110842300ec108420d80760832107c03b041d082e01d820a87e300f41f843ef807a0fba1f9c03d07e502a601b80a8815700dc05540a5806e0292053c037014d02b601b80ac824b012c09241238096048a093c04b024d04860258120822b00e408a40bb809202ea05fc049017d08c6026823084670134119422f809a08ba08bc039022d084e01d8212846b013411a41138072044a202c04f0809101e02784068807013c2014409809e102239cc7170e7120264448808909f2224427477b91261dea00ac86700291fde43387f68f8b219c3e2478590ce1e12428c86710b91e464338790902b219c40a480190ce2002425c87d10b51f3643e87cc8f4b21f43d2479990fa1e623ffc87d0ffd0f5642583d4904b212c412481f9096207a406c84b101917fe43885fe908321c443747d590fe1f5240dc87f10351fe643f88508fd31fa43fc48318fd220c2402c7e9100920fe420885e8fcf21043f347d390821f4a3e7c8410f9d1f1e42087c68ecb220c3b247f591061fd23d7c8830f5d1fce440883e8f9322043e4468f90f61a3a3bec8790d1d) (q (ReplayFast.packedGroup 6 0x10c13280ed253e4fdc043541b809a012464242cf8cae0b3aa0cd4191abe09246a4541984ae093469b53df886e4f7aa0bd4151a1634442a48d08a82b50546d9854b1b7150562a7854d1b8d504e65a854f196550463d38122a81f19e491f540d996212cc64e540b81e64682a04cdb50cae356aa03c4ad17595016655849f1af9500e067808d014a447688e81e2a18b164c2cc90c4a80335bc6b5845718c14ffe2ce8d04a7fb04e409153fb8fee1e9a9fcc04f0096333a9fbc14f27eb1a7435485950b2e105426b53f38d3a1aac2ca859904860ed41aa53f19a1a4fbe6da854f1b854fb62c9859904ce08928fdc62907da47ea9f5c46707da36529f4cda1093e372a9f3cd05093e342a9f2c2dd0d054f8e2c98595247e457c64d53e1907e1dd29efc5950b2e130420b53dd928a02929edcdcb1b7e153c68a48dd808223729ecc69d0d560ecc1aa53d79a6232ec1848d76a7ab164c2ca8bf917fe171c5fe53d38b261654038806f0bd94f460d88354a79f35dc1e68d5ea79b34742ce8d6a934f164c2ca89a51346171c4d353c981ce121a94fc15d010e09a413282a0a48f039c23f51058bd219f24dbc69d0d2a110c4db41838d3a1a54923417f830605fc8a750c584ca08926d5c73317762f1a66ccd0119f60c246504c9b9a2a35e41e68d6292ff36ac6e384b319b123ae16a867e91bb03ec04b914e9147164c2ca8083010217b237dc4430cf24d622dcc6c30e61133e363929e869314cc2978b4c85f32d2c2988b58800f012c0038e4c8207180430482c280bb18ec86c405b82a2130c099400782061b040268e65000e0d047388103009e3a0c8948e3b00b63a3c86286bf0df639f489183491d2d016e8948e3b009a399400383411ce2040c02e849f00b639f202ec04d1cca23741848e5d0d7e448a02dc103009e431474140078206013c7418007218a39f2003c5b91c76133c0278e8305f2130c74784cb1d2a12ac081804d1cca127c451805b11ba0174003859b224639742ce83091d2e1bf4738405d80a6152c2a48e5b1d1605340758087220e096c73883091cb9016e24f8e950956000c02d805d05fe04543cf883109ca151c2a585491cb63a2c2ddc0eb08fd16e608185b78d8244a2267c04f1d060be42618e8f09963a542558103009a39942078439086a10cc87b8e971d1639f472e85490b3a001c24f8e3b1d2644a40cb86c70b0e2682003c00700b6017427283f30fee20b217cc103009a39940278e83220a3a5c2678e8f0b6e020c0428133005a03e417c82428b6f133c747804f1d06013473291051d2e16dc9e681328b6f040c0278e83005e00b407c841705f338ec0278e83009a39942dc86910d82431435f82f91cfa397424f859d12fd133e0278e83009a39948828e970206054409980f90d82431437f86bf1c7639f4738912306933974184859d11d5040e0268e65009e3a0c64d8c99020605442618437069204cc01793730b76105a1a4c053069e0d241a0870b0b6e4872081c4cf1cb60134732804f1d064f249e2804d1cca013c7418c9b19324f3c017802d0206090c2648085082d4f3e0a6804d1cca013c7418c9b193204cc26481b3040239dc121825d04be39ac1e08e70a7930134732804f1d06326c64c834f06921abc26483df083601341208e64899f013c7418c9b19324f3c26493c9009e3a0c02693c51cc9132626484cf0d5d4f3e0268e65279e013c741834904024f1412153cf84ba097c73583cd1ce14f2e3db879702214f260268e65009e3a0c9e5910527924f360a78710a7970d3c1a0870ca79304cc882802d0e224f1e12f8242a78b16dc2dd8708a253052c89453c383f2088217cc2252246099c2df428185f20a0489853c18b56099c86c53bf8dde1be435753bd8ce619a430d53bb80a601440ed48878d5a221a141c61905020a0c44153b9875642e29dbc3ed2731450e3679142a76b099411453b3805a08929d8c6470bb619f29d7c7910f65433631a92c28d0f1b3424790cc8d0b1a1c3008684a75b44bc28053ab8596358a443c521089e221a9d4c49109a1468e36691a28a27144c1c152c98dba4b2292ac63b0545422e845925521594b2639192c8a74f0e8c8a153a58b8e19048a953a38dca16f29d0c2f32261454e3129152a73f175c323867ca73b49cc1fb83d709a14e6e4298838a733167c22c9397901a215286ac3ff087e43529cac43f07fd4e4e23e90a2a7231c7c371938f85d61aba9c6c5c50592196a9c5c6a106394e2610f863b053d213e427886aa70f0bc408c831ea70b0a9c151821504f200ca9c1c69f0e1d4e0636e836922314dfe2d790b2a6fb055c27b529f8c764a7a956c72325594dee8a48658a6f31acc39353778bd63734043537582664dce08281030d5d1e4e4028792a6e309ec11e936f8c9e0afa9b6c49f01e204523dec0d70f7a11c29b5c2ef05ea0dca9b4c2f90502459a1f7c41f07a6044c9a683eea6cf16bc11847d18b5e08c420488050fa14d963d08120a6c7033c01b804b01e21de29b0c31502394d7e36385aa8fa720143d542cf8eea1f4c167535d8a9e42b22e4c24d009a00ec0fa85c904621f243df87670b9608329adc3ef0fd31fa43c4524d88861104042808324994d660768486a6af021404084f6a6ab0484007822ea6a705cc28d5351896e3caa9a7c13b195d4d363f4879ea697409c0cb8ec2a34b) (ReplayFast.packedGroup 6 0x1f1e073809b016d02ae05587c725f1514607983090221511602684250b5e1dd4119c7cf0465510609c80f5235a04828ebc11323ae1392878c07f21e150ee12381f5041d4ca609b9328a873078c88f8112a4c310cc93050f381da43caa15c443090150a621d83f6a84f14940d154158966336a887d10f055e0d5412153eb98d6153c63752f587920f2c6a7521f87920efc6b44a55813a453a4d3ccf10a9e33b247cc61528ad1e1e1b490c48b17014c47c4325864a18f434a872b0ea21d6c3ae8615286e1cc42c985970a4a0ff43c3858b054a4c7452a8191062a04644d34d3780a6015498f4c9f8b26165c1fe807100d626244aa89cb137626bc24393ea934f184c30a8c9f0e0233848a7807100d6121c69b89a7288934de2c9859707fa25642c9897112d24fac49f4ce18186027a64fc69d0d2a1c3c9e9921514af030c8a74a5583ba1aac34a819d063e1c1446f88f914a305b446a48f98d3a1aa4038805700d6121c26b8545282a259246fc053020223560b7914e8b17164c2cb83fd0f0e1854a1b86a90d561a5414281930166066c14b923d0646327c46a914f0216162c134814f19c123562c9859707fa01c446f88ed11f2239c46a942927d5162ea20813f0b26165c1fe8053229e03bc088879b0f8a487c2c583c91a6e34722c5c6950d560c8c2c585930b2a457c380844314a229545348aa7155e2aa45468a9d0e360e9417487370d9e1adc246924294ab0f24529cd6f0a9e35c2528c5930b2e0ff452b8a5314b629449f58a54a43f014c096914e9a6f35dc9e682530425327e14b8615286e1aa435585950b3232cc1348703193e01541218341284d32cea158d1d061632a264fc7eb052e50aca038615286e0a1468b8c9f197632b46528ca91946167402681f50e0a0834a1e87bf0f821f243b9936701ae32c494f8cb2993f1a5435583230d3a1aa464f942900e2020c0428441229e1c3c0858ce1825a0dca64fd42b03ba0c2c6708d1d01e61c1497a47878c2a50dc34e86a90d56164c2cc869505460a7c0c980b3033650e43c390c527da08948f4870f010a02048a784f7025e042a64ec0c9191d1e1e355869505fe0c7c3818705283250f43f5943b0f0e354c6758d3d01aa03cc026921e8fd71074a1494228f0f50f4a03943b0f0e33c46718ce5093e013406a941e8f0f03cc1e58d371ab20134a0581e1243d0c9631e86950e6218543c3819905461e1c31e86950e621cac3ae875b28b20bfc3a88615286e1aac2ca8285031a06640cb82a5063e4b4c381870521ee0d742c9859707fa0b24a2e832518ee33dc65d8dc9011a514407984290286127c3ca879f23421eb4418816502c6139c1bb852d1b1606ec6ed4325864a327c62b8cf10286127c08b879b0f0a515423e8cec864b10ac2c9859707fa501ca30832518a632d4652804d049a518c8da87eb014a02ec3c18c7d0eee06c409e8c9c8fd7034c3f554638efe51543f5c47d19650c9607987eb0f2a1dfc192811118de017c05254618d521aac044808f011a314402881b1284d1fae3d691b501e605940b183770fd6361463781b71926517e06380ba8fd703cc2158143093e0c948d093d50f3e14bc41884e7079e1b343f590c30e715176a038c6519d632b46cf8d971a7a03cc04681430862013412681110f2a1e6c3d6912502c6031c1bb945b991606dc6be54598c2a0664a2bc2a5263a0a8aa29cca10286342a3c3c63d0d2a1cac3ad875d0c2a50dc39885930b2e0a1439283fd1a0a00f4a2b87830f0e25143f394530322066c66f82a50546316498e82ff062a04641cd8d0106ee340c1578cfd009a092ca2c87011a2610aca2d87730276330c02982b32429516e06382b319015166680803d0d3a164c2ca86951a161c3c214814922be1ddc22180d31a11514ea2b87830f32164c2cb83fd0c2a1aac34a8ca128a6064c15282a3263a0bfc18f87051a164f9c0a18116a8af164c2cb83fd1a0a0a14a2d945303265162a29cca10b26165c1fe8d050d561a5466f819d01e602cca2b8cfb06460c2ca2e8d010e061c1468993e728a5517618586150b2a1664142814104a204443cd879d0f8a1f84a1f836519fa0c9c8878242a8af0a5ca1c8cff19fa01341249457218a0f1c68054579942337c07985930b2e0ff468286ab0d2a0bfc18f87030e0a344c685842b0286487c06c9456a8b70a140cd945998b25154a2bc47d1a11515622b80d30159514e2ce8a8ea8a3367c65d83251b91513e18381410221513609b944b81e20482a24c69d0d560d6c8f3812d2429511e34e86ab036e06c41ad5445879235daa21c2b3191551061e48ca8a84f042c8a7515d8c2a4572a11d4231b3e109c6de4d17a84e345c698543f86164be2a1ec147027e32d2a1dc3cb194d50e630a94370d521aac2c985950b321a5402a910f0486448c8a7831f0682042aa1bc043007e0a92a1ac0cf28670234052531d8b26166498e543181b2032c647542f83720b1aa16c30b151d50ae1838305194550a62b893c8a84f094c1268d18a6034c041095425807a00ec6905423885e10ac6ca482b83ea20aa657c457195d507ea0f8772a843033c06b8c6aa6671e5c999541f8f2e045aa03c039007a32b290fc039243d344634e86a909a232846838d0b27ce501c688541d862a43129fbcdbd0a9e372294fc0570c2a16542cb8571086a105c9e482a50546)))) (q (q (ReplayFast.packedGroup 6 0x30640cf46d18da221daa40c2ef2901553632686df0b7d552e07d811caa1302cc0d1548184ea54221edc3db2a914d7e021803f053942e632883b5876a42e22d4d35f290216a295bd28f099e4adc1ed9480aa934a3ca4084ceaa8f188c30f8ba0aa8b0e2451e52b18d8e4ac270cd04108ae3862aa1c0e5016d52b610a82a4910f063c18a829c875f0ebca5642838506221c8b355418a361474356861922cd54ee35b83ed2a7614062468500aa7f0eb41c0522190a6202c910450188961402992c0a520074c94a2f4f85a0060f2c7c2553d8ef62132a9dd39b0b4552aea559166aa731b642df5537834e03949075535843200caa90d3c12a420fdaa99c3ad25bd54c62938730aa5f055c08e552d80ae104401953a58b8e3132963c61f0b8e4e9442792c6a6df09049b7552b84d60b7a96ac6e725a954a68238ecb093e40eaa93c05300a20762a92c0ed05bd548e1f0849aa33b01548ce5521a782021421f82210b51547e38c848d10e9547606f82dea78316ac9e08220aa370bcc1d48384aa330e8c8a15251a346123c29992511129545e31b8682a7171a449c5527584ea49d2a8ad51507420e7c576551596920e8c55e551384f608ec10255118c4e1ac42d051598d5a0bc48ac8520aa1f14dca86c5232a171464876851b0a3a12642278032847f08fc1024519892e113428c5509842a0812a83c1712a0b0bb491e5501aa021ab428c550386364cfc14e818f0a3d540628e85190d2e125c18e821521d953fe3ab86d70e9146063279341048217148c054fd84e618dc30d54fba1764d04209c439082553e62919288a9ef05cc29054f58e2215e434251c988f2472294fc603253d4dde2f49376a5531c8c95448638e2e218a93dc62124f5520e0a194828157091c0555445849a511218cc155063150e609f94388fa310943e852858a624a1290cc7232431487602b921c91fb112c47e54d588625352a37c0f528dd4cee211933aa92703d4a4943498272078a17cc34905f14d8e09c93628a2714142895135891a44d2920c6b72481450e3219142a9c70544a7154d182825342a66c43b299946ce02991b2a8a30504a2854f3819a4c12a2bc0cd01754ade2c992b6a87f04f4a2b40a9819a02a29b6c247287d4d9e09e936c8b2309349b343d58b220f52a73c0e529cd13160a884c4a9af099ca6b546384ca518a2ddc5790b754be612392f891f3180c47c536182aa4d829a1c36926854e7e319939ea5ef098c97b5307819a4c1a729c0d91ca516ce36585b290e304dc43845b18d9616c2003c049000d0fe621e83f8a51f1b1c94741358c0a04d2889c0432225218e2c788630e6d49ee93d9142a9870bc4a6151d78286475aa78c2d5257552ee36b94baa9df079c0f28086a9db09cc15f54eb8dce170a8cbc269232d53a61fd802b016d539e131829705bd53961318220898b131409947d790ea1f5c19854e3868212fc0994419886a1062a70c08500fe0a5c97b8029016d537e37285c0a9bb012c09e8776a54f088495382228fd3021403f864b05bd0836126859d03ea08321f8c435015b1b642de406780ce018405687e907e1536e201800d801a02eaa6cc4ed09a54c5621f9314a9af169411254d584b205243bb54d38c6e1a02864c0c70116153405d90c908e153461848116a99f1804308829ea99b01140738087004a0feaa65c6db09b553260ab815b034d531e07380b6a1e709ac87954c581d6121aa61c2ef006553060188222a97f038423f54bd8c5a112c22c51b3829a46caa5dc75522e54a063919280a97319441dc8748a21748f488594b782ee52d60ba914ea9671a5c34f870c90f7134c36d887b09a138562cb85950d521a7426882c5886a105215ec2c50c220af26f7ce211bde0acc70a54b18b1e190443054af8bb24d02a56c27d070116e631c85b8a957182439854a9911a214c2d154a78d221a8418f54a584f2027aa51c51f035e1462a50c1650f5a1e52996c0f12659527e0d681bb0a391d2e21383d30e9552763cf883109d5042631985a8820f042408340a78116031c0535237a46e1ea214ac2950c35526e0fa822ea93300f421391248033008400c81570882021aa4bc437010d52562a781e2a927023401b80d70272012c3b387730f5a25140b183892869524637986ff01fd447688e80a6a91f449441684e8a91b4494a45c7bb03c55226329847ca6e71bdc3769372854f10f41fb429d853a18241535487824a4fee3e98406a677127c1e9933b27f60fcaa42c15b01c5520e273932b10514f2e9e581e2a90310fc1fb547f887e0feaa3ec439082d51ee0cd82a280bb088402e8224a56f0bac95b547987ae10cc1fb5477887a13daa3ac0d308ae029aa39c08d014d51c62108402a8df04e48d68122a89709b4043532d826e4cb4a25546d868251ae12f8372a643031c22b9320a8bf022ca2f54698bc618cc33f46498eaa1922a33c437082544e613b91388e9712dc201433f867e0cd435746e38dc61d2a9a2c04f2689519600c8021010d005e00b801f010d0c5e18b830f0d5d4cce4a293328b7711042dd5103888615c48815463861e089218cc11d06220c64357532f827e4cba04dc0990136186a998c43f26614f0e12d93c28ef300e43bc40a98116115c05453e58c6e4f92071c03f01c6021aa30c44128bb15dc243545987b60ff215bc2ad056e186aa2bc4b30245) (ReplayFast.packedGroup 6 0x11fab1dc6070e6158e603d8480a647023c991522987ca17149145637826e4b8a618c17303a5175e2c6858f185a175c61852e381e24b8ab1ac2d524e958ce29d9224aac3057cab0563185aa0b02b17c52502d158b63c58726ac570b54a695629839e0b02a17c1bb285d23ae31b864b11d5589e23386230cb958963218658a71b2014202472d899e4e349c446c58d8a1cb28c3c2e90e3614bc2469186ac47119c5bf562188ce29ca917d22f0e79587e029961d80a2074ab0dc63d258558662188776ac2f1cdc5f047e384e6192c16a82be8a071f9444e87e30eda123c299873d0bee140ab0ac64b0581584e297918cac2305b4019560f84e60b02b06c6070c1e19fa372c6e50c9e16fab05c315034d582607d952e8b7b17743728647081f103c2de468f8b1a0fb434756078a4605a2b02c16f0186075aafac16d025e0752ab0d56103461194afa525584ee4952363c6e509a9052e0a581328b531b1c2d453a38c9e4e8aaffc0212bfd56762219246aa075674a81560383360a72b00c6210e4d57fe036811cabfb09a488b55fb8c862f4aafcc05300a20742afbd0d928f24992afac0a108bd300e246848b180557ce15e8261246957c6221847ea4f7190c93d55ef84e64e228c3d187254a225c2fa88769b1b3634add52ad8d8a4ab2952c7190e6a225c9528894abdb444c1ab55eb90ee20dc27d44a5894a448427d55e984fe0b1aaf3c6110545579631990d8abc718dc15055e18d5a5554226852082f305e42278520abbf18dc15145b58c8a16d2aeed1290339576e30f85feabb30ff422355d78d2a164c889831cabab1ba424881310a7e1352aaac2f52aa905a60b98168aba703240f155d18c32113422794370065573e292933c82d314fc0b45529808a0104a9445a9aa6a16a2ae6c04300820c8a431c64510c5572e9178738ab93223c8e25155a2aa42f2867c3b3219d571e1f68aa6aaa318a4aa892b2ab8b1db485e55b9ab7229a41ca8b66ab87061493f52a590ee456c95255c18c4a4502adfc53324d5219e299927d10cd55c68bc95710a3d45a60bd9168ab7b0ecc88c55bbaa3e2252adcc38b070e2ab2adbd1b5017945463259150a9fb192ca7e55b58872134aad9c4d509a6124c20a55b18712290aab8c497093255c430d55af87da2d8aabac0f1026e55d2ad6c2eb02360d9c18f55ab8c9a16f295ac63d064a4ad2ad4c43d07fd54d602280430b5516a6a9a85a8ab4f0ec496f55a583ba0672ad1c3b123151b8637085432b4319441dc874eab3f21b432e559d853a066c18d5241891a49024cec761133956260358032aacb148c29b851b0d3e1ab40f4958907664eecab28352a4630bac918556783f20a82a8dc81b094152d60aa811ca55f05ec95745d78bae133a0c0c69d05e60ea4a8d818123ce52d2a7cc0d504ae52324ced567133a1d5ca7c9596ab33184c35754f9ab321d5c4ce94f8ab3710c4a4754f99392272ca7c5599933a1d5c5d49567133a1d5cacc8395156d56664ce87572ace1acc61a862d0e4e22148b7850102be4abcacbc38b16e5565636d86c105da486495055938e2a2f8a8acc2ef22b12676ab3838b13395646a6186aeab1f051ca0147158d661c54368c48b0da1563636e86c106d21c3aac5ca47200d562601f8041033d4e0e27a84ed02654a5e35f93c0933b1d5c94b899d2ace14ac31093830a6e2d829c1c6b30e4e22148b790bd16514a5e4ce8537252d4a6e34b9382a52f4a6c94b899d0a56559c31087570d662e4c393888522de13f40af827d254230ca94dd297133a15a42ad8757253609dc0bd887f26d2068c91e844f089a00fc17d895500654a6e94b899d0a561d5c5c995670d661884393888522de13f40af9505072a29fa94bc99d0a56559c31087570d661c9c442916f217a14dc5e7499d8eae267459d511b82e614724ced541133a4a6c3ab8b92933b2674ab387572a6630ce1ca839713c5267694d95670d661884393888d10a61d5caa0899d072a2a924cec99d133e09dc36082ed22364a5ca828c2f21d6171c95985c51866081c36c864f0b7e0c7487182af110d5016a028d84ab0f10a4a4755859492171c525529ba536559c3ab8395165205c493f82ed14fd4a6eab38757072e0e5459d86b30c421c9c442916f0a02057c1d6929aaadf0fb4ab755838d321a84387529ba536432c4f155618b02068426e9560ab0354cc552557f80aa015c2e1555d8896117a523d55d201911c65238470aafb07e41ab557b8ca21d3aaa0c52302f65502abcc0bb236f46dc0f1511d811a033c88e557787820f347c95575a5ca04829e5c0f302214ee6079813f2795447e88f81e2a59700e401e84a687570bcc1d592cb27711b462c786d0aae70e1c55c47698f9e1da2a89c2f52a2544ce0178031226555c613f827b006547868f085a2aadf129c96c810d01420672ab6c3ed0d6e1634225862310a6202c2ff90eb0caa116294bc273252d55ae227844d298600cc10a831ca57b1b0495e55698dde0c6294bc4cf043e4e2438185e50bce0b4c94b831aaacf1d743ab8be8aacb08eca87556387664b52ab0c10d0949557e1d9913aaabb0f0c7c0517583ae07540609174a72f0eccaab47f3a72e4b6229ac7f30a691a3e250881f0d1d556e0b985370a35556624886aeaaaf14e409881d4aaab0bdc01955538dce1702aa8d1e1094d213e4278658aa9f)) (q (ReplayFast.packedGroup 6 0x267460047e18b2a164c30a86030fc2110c2f68267053d1f862e286410c42196c43687f91a9e1c046ac8d57085a05242a385930b8a26741ca84eb105e1f841b282512a222fe2b48c5950b2e5a42b64c5950b2608dc34e869504d6457c03f844505be1c3419296e6846f1a7434a870b2dda5bac34e86950e1e1d7411b96c925e945e68769178ad931a7435583b322760d4c878825d05bd08deb6896ed0d3a1a5438796c92dd61d74b7983f90d56164cb69823719f634142ce8c3d07660d4c12e82df01da5bc468456d3ada25bb4b79958505965b4aac2c5930b2a5612b69c60b0c2a5b4c67f56f3adda5bccb7a8d13046e182c30a83b3058508de34e86ab01d20b7c1d9823706a55bd66bb96c91a620944193869d0d5605149e783c31b160abc1ab8d4903ea08bc3e487db06ca0bfc89493d6ade75ba4b7993d18d3a1aac0db93d0ade74f3c68956f188ce2e8ab77c52d185d5bae34e86952dd55bb634e8695064a5bae38596e78ec65b8e4ce8bb6ad931a7435585932dc6448c1ab812d0b32164cb718227008634dc8a780b3008634dc8a785990b265b8c34e86ab22460d5c1a98225263a5b240e49214ad930274b6456e3808634dc35585930b321a5418f96e704c64bdc11196e301f2453cb74816f24295b8e34e86150d56180c2ca85992dc55ba634e86ab05660ac41a956e78d561a5418f86150b26180c2cc96e704460a8c0ca96e4adcf1aac34e825b06a60d5c0d996e5a5ea5b8668083c719fd5b7e1318222adbb182c30a96d387664f640d882c2a81350246e956d1989e2dccb698ab72dba5b94b6886150d56180c34a96df22ce4a440c88730ada31a742c985950d2a5b8413396d0adcb5b74b698ab70d561a5418e56ddadba5b4eb6989c9189e2dcc4e5860b0c261aac301910aada70e4c52653e3ada61c341a98357088a06cc9f156e3a21e4c7ab70c69d0d2a1c2ab6fc76317ff26745ff56dd86d22adab6dcd2b0b3a3662b6cc5930b2e0ff2627c389071629341928c4eadaf4e1c059914eadab1c34222915e94ab040452a56d38d3a164c2ca869504c25b4638696cf888a17b2b66c7632d9726749ea56c98c16185411b82c0ad8f26743b145dd88821212207c5dd081d5b1630486110cfd46662209198ad873ed4851854d21615b067da90ab0a9e428ab5fca9317fa28b45ff92c717f15af631d85d906895aee2f485eb010d59a6b348f2ea997015c029849129955ae68bd8b34ad6f456c3b5918d0d164712b5ac07100da13da1eec64f04820f7495a4c0f8bb602b2603cc070a6214cc6114c07981e14bc6034d7b8d9e0e8c6bd56b380a6015c26d56b192e225bc01956af82e64532b56c4ad09663cc2abcc08b2af1525e02b94968d1f1adc347400d80d21ddc402878f001a10129c6d38d00d11f5e17186bb06be1f5a281c6cd0a054e5e0af9396ad5710d42405687ad0e2262b54c435082d564636087210c26113cac856a7832e0c8aaccc7212b321482b52c6cb0e7916a624b84990c0e16a2937c48d24dd576e0989562a2071634aed446381ce440a22dc4630be2116ab51c62d2ab95a8605a829c8f17492c3c592daa2870e948a143dd8b8616fc1ee8412ad3f099c111569d812e00ca93ed27d09fd4bb631392ecaab31c84aac569b8d82010c0208320ad3305c4950569797762f3a2d4c44f0b515a562968bcc800b00141055693809a20aab48c439082953c631b94f0ad135a24875568f87162d22b46c67d0cfe03b423f568b8a622cb2b44c78b24955a1e42990eaad0b1ce41ce92dea5cf0e8c42d52d189be4b9a143c5fd050d431e863876d25a145ce2a095a08eb31d6429d9172a5cb12341f684a68bff03c409b92e488c3112c246862907da1c5c2c69679217a490441c883710a6202c2ff881b21d6118422c8645094e094c21780d302864f823f9c3ed0fe64b6ab41c3ed210d5a061c58b34928f187c1f6844b217a119c4a351878d9e461aadfc6cd2b7d59fe321873aaadf1234ab7567d8c424de2897c501225e492a2dac04f009a16d28ecd1d90f291b8e29d86e2acf7178c3424287850e11829f0d3e10ba559e685e939b25b559de21b8416aceb451c96887390eda1a34b094843908a210c8ad90c32c261a3439c51858c66178ca3492050b4e19f48c2870aa36318dc8d8567381d20b7aa25c443289559c63219250a39f18d43ad86bd239d59be8789644acdb14c43668864acd70ee4abdc6d72af559a625b90948dc70edc371566785c61aec43a56658d9e598e2979154acc314bc39d88891129597e2e290eaa74f1b3c9d3565d8dae1d3a415c24710554d563d287cd26a9596ea48811c897f1bfc25f86aeacb3408c761849f2029595e1e29036acab039416f5653a1d60fb43f95651823a067200ac0150f66058aa9fc27d02e254faae4c76d2b91593ea88878b24f15936214842d2979592e0db82c0ac9303c43bc538984e60b549c45647889617faaebd13f278616faaadc6ab2bad45463919150a5671adc95946878a5e1a1aaa3c5232ab54b6e35b92da8b6b1b2c2da52b58e3a4ad20c0c615030143ae35b90eaa9c71884aa3423f85ea08fa082c10529c5518e0fe9462ac7714940bd91670d3258ec43f5645888211fab21c6010e5556ae31e872e8dbf1b7cad55639810658e2b20c5270d89496e92d8460ac7f12342458c0aaa6b18e4a9a563d80f6) (q (ReplayFast.packedGroup 6 0x1aac2c98695247e49349ed942f2e1606b4b87d5992e1b5a5c6ee570b8e061c1cb8493db08864fd40e68e14ae131a7435481bb0366135211bc39f1b1d02c605882370d2a1d6c301872aae0f284c1c48b28ae0b29241c48b6eae07164c2cc96deae030a3c63256ff9a4e316c22b8d20a2f3182c301868122f2357a98fc28919fd45e62c9859900fa039c1119178816302c498f56f1872a0e2c53856e18336374ab6ec03f0c2a1aac46e91672b1202cc08c914e8543182c30186810e061a0a058c2a1007e02c41ca838b072e0da4885c60b0c261aac3018a711206442c4f1558987160e5c50053e998ee34c41478a4f07162802619d3e919790a868b880b106d230cc11b80b122e21e1c30a8603054202c41b489d3149d30ce142839718654f966d188c8a7c70db43819376a7a3316467f828b19f50d4e2cc859700e656220c0c2a511962324a5b40b181625b94058818106a608da9d0c0b305490d4e1a98d130cee34521a9c3c91aee19dc6bc40b1846e5b741a982d5055e02c430a86ab0d2a0c749d093ce9867293c6198ab886a71aacb6e869d06a606cc1aa53cf93a64bd6527838916e930ce1c68b7481631a7434a8c330e1e4fb405886952b5902c611b869d0d2a30cc386870f0cee164c2cc969f0bd24fb40218d370d560c7c08c80b0986730cc0218d37046e182c30192f50d024f4498e52f5808634dc34e860b0b26180c2cc86950bd217acb4f870127ca1a0c04391f106a930ce11b8c9b27c630ca64dc69d0d2a1c3c33a870c986708dc0c08c9b0d3a1a54619870b0cf64f3a64dcd13186719e433a8c9a830308dc34e86950b8a30cc387870b2de219ec0c092f52dc24f8e02184411a6e1a7435580eb02b6021c12d93e306a54bd634e85c50d2a08dc385867b25e95bee69c85af1ad95be602186150c060a8c10d80e7010d060611b869d0d2a1714619870b2de219ecb6e82370d3a1a542e28c330e165bc433d81810e1e0fe49e693ff079a346c2ce8d52a33f164c2cc804304c6467c11156f78b2a165c2618416ade35bc498f56f59a32167469e56f18c16180c2e282370d020b54868c3971441060698f8593137206041c58b6e8163453c3018597270a02c48684c3398660da43c3931f0c2a180c1cb8395053e278ab68c53f27515afe2c989bb1372182c30986ab0c060e2c8858b6e98670da411b931f05aa30ca559c39515655846a5b9166a63f08dc4e689d12c224f4455c43558d3a1aac1aa82af263d4ffe9ff8cfaa7a30da434a86ab0b26166418e93d104c60b5411153d18d561a5418f96e527a24e1cb16c19503124852b08c9cd03025bca9f1c1b306ad0a8616a82a0a74b4e9462551799a620a2c63b47e18b2616543f04c1b8b32165c8bc47e19566171c55a459fac5a167a394c64117c508deb6885930b2a08dc3f085c5247e1c1c38183690f0e10fc9f187291b963684b0886150c065a2424f8dd7197a066cb5f82a514251ca6b688237183616542c987e104da5b9c3818369247e4f8c03c878727a61ca430586130d56180c55c96f122165bce1c38b74ade35bc452753e38fc208dc1b487031836164c55993e30e53180c34a8728a58f28b41f68a128fc308dc1b48c1b0d3a1a5496387e10e121d744ce96ed980258461ca8a928fc31c143f08de0a58f164c5ee519b85ca1dea60dc2372dda0da43b183252da2164c2ca8c1b187a310455792c71489306e11b96ed0e061c143c383690ec65b4430586150b32165c60d807300d65bcc8cd80df07660b1c1a081d102de5842b79c06b00e601fc192886f01d65bdc2338a132d7f164c2ca8ba517464b1c53f519b864a5b44b7a96fb2b0a0b2cb7c8cff01ce153cb7b4c1bada208dcb768763064a1c0c1b582df06da0da42c985950b32165c8b88c1b2336519400b96f3289200ccb7d85c71385306eb6896ed0ec60c9411b87050e065bd41b6878706d20dac2c9859518365becac282cb2df233fc2a78d5b1aae066ca6696bf2dfb329c24f8d52adf7357c68983c50766362ab7cc2cb1a360a3c62f4c1bada25bb43b18325046e1c1438196f52df2306ab7acdc92dea3562b7cc6030d2a066439856f38b2616548cd944929de240c46592c71385512649b83891191306e11b96ed0e061c141b4836b0ec65b4403c8c1b068221740d481b12891306e192869d0d52164c2ca96f32dee10d426b96bf09be28dc60d8c17258e2a6ab7bcdbd1aae5bd61659584ade7119c5c256ed846e1a7435486ab0d46164c2ca86952dda4f4c91f870700f2110cb7993db1b9636fc2a48ddd1bae06340da81b90332065c90d56f3846e16542c983692da230f46208aaf258e2914192839518895bc616f82cb0412346ab76c2372da2164c6f0836924121f8455996ed07265612b76c5930fc20da4559832527c70e5462547e18f0e34cc2ce83f91b4108de34e86ab0d2a08dc3f093e2ad9334cc6b1828b18f14f6634e86a90d561a8c34a81b3035a486a3f0c2370b2a164c34e86ab0fc217b413083b306a51f8669b807927b204b48a780c327b208dc22196c90fc21d74b6e87010c1618545eb9417039a0b0ab73c5930b2a5b4e03f807d0bd92ff62338a448fc31d8c3f0882f133a0e5c51647e1864e5b4411b96c917fa1f8411b96c90c2a1aac3018695078e4bd414f82a31a024fb40ca831e97fb1d8c2ca899d17f91f863b187e1105f) (ReplayFast.packedGroup 6 0x18542c9859911aa01c4037805104460b0419282d522be5baa46ac0af0d561a5418f969b0c2a180c46a916719c21c941c595892dba53c41519387242a2d2415996c71b1d3386355861511aa459c05885950d2a02bc18e90f70c1633845ba83252e065b9416081b7057d338646a80af0d561a5418f831d0c060e2467083250e625c0c0cb96e499c302bc355969b0d2a4e1c8a786130c2a293c0598ce091ab02bc355969b0d2a0c7c07d88d499470d7c1048d1c993f020c042837295671aac30186952d4e0d624e1c9c31b491f863f08d06938736f42d78d408fc333f42d78d12815f5b6405743538c4e1ac4a549278846f10ac2188d96830716542cc93c68303364c2ce8d24815f08dc34e869506a61c244e1941d193e270c0c1875b0fc20d4c05786150c062acc651867b053e06048ae910b051a0a3c68d515d8c2a1aac2c9818f22ce066cb6d97049947164c651910b03360654b6d8d0d27de30f2885c6150b26180c1528c5b030216741cb8c4a9947185430180a1054a060414796ff072e2eaa64fc9c303061d6c30a86031a422acc64f82a518ca0a3c0c04c9f83363662559c155008202c430a8603023a0dcc0108269135e0a7c9e749c383061d6c1a980af0d56164c34a89c306465bb45598a491a4232b41858ab9189f23fc1cb838b221529262ce8a4895672acc6254a499a52127c65149c38306164c2cc826504460b545db83530162165487b860b0c2a4ddc1de83cb280a0b040db93aa8fc3060c3b08353046e48221a9c70502ba02bc0c1823701621a7430586030b2a16642cb86950cfa19fc395924d04d203b41219465002e373401994971386352c2d78dae815f08dc6f0870506a602c4057808306e601e403887e1046e37246cf81831492457418a8c4e949308dc0588353015e020c1b987e10d56164c2cc82231a6243f40c0828f2dc231da0c0c181149d0d4e11b860b0c2a09a412f8d5f07960ef4689964b1b1502be11b8d9f1b92060c3f080af0b2a02c42cc8243046e292430a8603286e0d4c0aa8c4f9976127c60089af2d1d0d4e1a983729493182c30a80512c610d4e3018615286e182c04382dd29a65be414f40af8fc208dc0588a4902aa0dcc02085990b26088c057808703022742057c04100d626bc08c8353015e4fa2524c2370b32164c1118d311b92367c0c18cbb093e2fe44c48987145a08245498371010e0b648bc47e1846e37843ad81838b32164c0c1826504460c9486282ff062a08dc3f08d9f197637843b187050a8e37242148143093e527408b47e18b32164c0c1826504460c9402185950fc229241c596bf0b8e270c4d78b349493164c2ca93a48fc3060c2cc859304ca088c19287e127aa31241f68ba88fc35b346d041838c061a540c18c4f14924f54b658763064a1cc4ac28c9f0fc2066c96397011a411f86355869506460e4c3f052c78b2601044d7970707da5c12524c183046e164c30186951a62367ca3f83250e621c146e493ff033631dc14792c7149151fe11b8d9f0306185435586030e0a374c6e493ff03360644152916727d14ffe355869506464bc465d849f15254f9e1349524a7574f9c6504c4f939627244d78c4f16e520ee6f08da10b3a34ca0c1c83b0b2a02c42cc8269048608dc2c985971bc236846998d4b0b3a311c2d78daf03061052619d3ff1a2520ee11b80b10d3a182c2c986030b2a165c6f08da11a66358c2ce89b91892311c32b82cb241236fc524815d249a224c8838d4b0b5e10546d741818c2a180c1cb838b030224ecac496dd0549060630a86ab0c06459c0c78180846f02c42c9859504da1c1c381823710764f4c451923f2dce45dc221837318660c549d586ab0d2a066c87c8588a757185430182a505be36fc6d08c792d92115c5094c338d2a1c0c301872b04da02c441d88a30b264f4cb7391770e0e171435590fd040e30cc5fc964f18014ddeb7e8d58a5f732f4a058cf8a3e3502c67249af8c2a1aacb08483b92f226bc2c9859910760b542ca80b104da090c38193ab0e0e165ca3f8c33130e28b4b5d839306e22a4a4d7c83b0bd209b416c911690771c0c11b860b04da180c341847b0c2a471c058883b06e643349bb483b8b2e17a438182370c161aa413686030d0611ec30a91c7222e1654058859904860afc160869d0d561a5403a91f10386030c97d42378e061654058859904da090c30a86032d2226ac4d7823727565aec1b893ed155e0e4c41d8a44a757182c30a860305b20b040708682846f5a44b73826d18861c0c11b8a4505be4eaa11bc26d01625a442ca8c41188619042c98237187a1c0c2cc82430b8a182c30a8325188a5c2c16482c1036e0f2c68a570b8d62452a11bc0b12d222c2438185950b3209b4121860b0c2a0afc16380df2e16020c2f4837305be49dc11b8b68ae17182c30a8595016216641368243057e0b1c06f96910b2626bc4d5923f010e1f8c1b89709948a0e4c557540f8b261654a0756918e061c1c2ca80b10b3209b412197092d21503e221940ead23182c30a82c7057e1a7435486ab0d2a5a4437d93db285e06acacc84d12e195c2638187070b2a02c42cc826d04861a7430586a90c2a1aac34a970b0bd25c2433c82c1039e07240e191f52e1d5c2638187070d3a1aa4355869527b606ec0d697092e1d5c2e38187070b2a02c42cc826d04861a7430586a90c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x164c97b8ca2a8bb33ac07982350f2e341409f944382224e8617f90c519470c2c69044cb9946354c26583cb1a09132e6518d53046a1f042658d3d243a25149d08c65033236629d0d239286633ac98dc18d1b3148e62c98599050a0a2c98d8d20994708d43e084cb1a7a48744a28ca319164e84632808b014a0a14b8192391a414e862cc859325ee34846518269099634f411a87c10f2e043430586150d561a54191830b26da0a14aa1809719d603cc0888137199a2174163533381e64e82651c2350f82132c69e921d2666328a9f7c30b02214cce0288269046a25142c985990086431411192f705fe0a146329333286604dc6758a551999328e11a87c1099634f46908ca318ca48e6147936c9947328c60c521d9b2a164c2cc80d9019a034c6a98c8b18ca4bdc60c8d2119470a149b644cb9b2a132c06c80cd1aa60ac464544cb89961e9c3c88ca31aa60ac405e8c8a9947060c19d83bd1af908d63d18235099748e40c142358f46043401c8d3d009a4fbc11a8ccd026e132c6518773243a3654069944318c9487611a8ccd01e248743d18441086a51746cb54438d56164c2cc80d901ae354c682826925ee056487e40138b2216bc0098406a43b08d466687a301e21a7435586a30b2a1a54a218d9727ea4874a2ed43f1b25510e11a8ccd0f46057443884ab25323674a12c55f09ed328e66685950b2e107465187071b3e10946c98417280f12ac4384ca3883a1a7435586a30b2a1a546cb842327ea328a11ac2351afa501c6a9945d18ca5094a21545da80e354c134814f27de043435585930b324bdc87e54258f1a517aa03c2351afa182c30a82c903920b0211ac39d0c16185415f839d0d3a182c30a8235015e1d3c0e582c6846b3684134839d029e4fbc69e804d0f9600e42ca87032a56367c1b98705049a365c0a18773280e365433d93e7058a49dc6c985af046a0e9459a42c58b2a165c16254078d56164c2cc869501ae034c6828c6525ee43e29f7cd3d27de132e12684cb1b3d4fbe19387cb0f0e526c6905299895616542cb84b1096e365cb3b8d92a4730d04193944d19992356026824d0ee51f6e026804b1a7a0d0466644cb8e06368204fc4cb013e051409d8d05199a08de02980f90362235204fd3ef013e08dc125804d0b2616643ed970325ee0a1463280370ee61d9c4a287c9045e20ae00580a48fb70134690942503ea48e204fc23709960104125804d0c2618542c98599065a0ca46668d7d00a603e48a7949d039206fc04f8d05191633ac97b81450fb64c14a129298846f164c2ca841d1b424fa420e8d9f284608dc076867b28b91f6e0649442899751fc682835d27fe1f6c1968ccd195a348418481f50d2a0504a03824b009a1a749f78da12a561d9c41587c9050a08c48ae8d9f0b5e364c26584370e1d132e2ca8597082e5bdc25584cb1b2e36742a5948eaa57164c2ca841d2a564fa46cf552b883a08dc21294a9adee364aa3fc35d27fe52743ed53ff8d561a5418f931c8fb732b40a0824b1a4207d4184822f0f921f6c1b253ef84964fbc69081f5078e354c9ff947f1a0a1f24a4e822ea8ff1f6ca3f549d865a0ca466681b31af951fe9ff8d0527de348402f824b060a0eec1b28d7d065a06cc666545b85660eec6be53ff87860324a218d7ca7df4fbc1e38d52a7df164c2cc92f718ca0f241dd80c728b634129f4c26b0cee17b29d0c13f02214b1e0c193a51ad645de1e68d52994748746c94b17851e4be2589c6030d2a54c252ec0c901aa321a4f7c6150c064e8246ac0412c5902c63058615233902be46a89ef016202bc52e839f14e2295e1ca8b74816323541ce86150d5644c2057c0af0d565a6c52e88d5073a02c430586150b2616542cc8a5721ee0afc163970305aa0b4416992f700a249dc96388a321e645dc4f788d5015e0e7c59483bb2801295e05786ab0d2a0c84b4d88d5073a02c43058615162601549d28a5705852c4e05786ab0d2a0c84b4d88d5073a182c30a82c700a2295e08c8a5694bb0c9452e89ef11aa0e7405786150d56164c2cc913116de28045898227194629c2589c60b0c2a1aac34a955b063a5c0c15f4aed9aee0ca46a44a5d91aa0e7c4f7caed01622c4c58b8a5d258e0b541cb89ee95db02c45898a5d27d219dc3b1899d15d94fa605893e8962729741928b1322ba180c34a872a96272c4c46a80af077635da589c0b10b2a2c4c2c98b0f015e1a7434a85c50b8e2c543ad870a94bb02c42ca8b130b262c3c46a80af27de4ffca3f85c7162a29743ad8b1694bb182c058859511aa0e7430a82bf21ee2972a3fcd770782357a9ffc8d5073a02c4305861522160afa9f7c0af11aa0e74058869d0c16185434a82bf22161c2a9f4c6950b262c3c057869d0e1a0fe46d08ad707da2bb28aec67722b9452e320914a94bb02c405786150d56180c34a829f063a27bc1cc8a5ca7ab1a742c985950d2a5b5438553a58b2a166412e8242a58f02bcb75409d808216642cb809d01f600ca8bcc1c902154576b73952aa21716542cc8d8f84c2090a627c19b24292356057859311aa313c010806d23d2240c08e8cb2989f235462783251b1e23fc4f18389135e29c26c7c393070e23244d78a00989f313c4e68ab9070e26bc5ba4c4f872a313a68eccc719b616bc6674ce18d565a6c34a96d691ab02c42ca8695015e1aac18e90f70c16) (ReplayFast.packedGroup 6 0x4bdc03087a90f9e4a649f783bf1a754fbe2cc859325ee00fc03080c5065e0cb468f8d6903ea09a4a0781550462021c6c584350b5e35fa94cc7cf077e347ca4d8d3aa46f48dc0904d518f4e20042014a5d81aa1aa43558a5d2532014404a803f229e354408f8d5b0326066c0854d5199920efc0e48d50a7d3108489253a1884a44929b2c3c91add4c6e2c9859928324bdc68b52c7a2ee060c9fc52a38b26165464d85eca387182c30a85950b32097c1219107067603b48e1428b80a60a2a94cc0d5019e317a90ec147027233528d9c3b303a145de027804d1a7d457e0a28d709adb0f246b64dc9a36e4c1264ec0d719393686159921e9b3f3724a0a8dac9b3b164c2ca93e89b330e8459a4d97865e0acc6814d959a0633ec1588cfd01de3284661832f26ca1e549f74d9384da445a6bec5990b2e014404a80330d521aac0d881ab02150e465ed8a1b07222cca6b5c6150585341634e86950e1d33ae09b9648995b164c2ca867922bd060e1a08182813f5b6404f4c658ad236fa5dccbb91b55167e35886270b3d25fe4bf8c65095a12c46674c659b4e12dc66a423580a6040418f40b182461eac41884e8813f3664058809f195a065c6828235028e365c2b68da0846b027c65681971a0a066c632819119d608d4a1a89450f6e033c058854703c534f6067946e999b1a74354877f80a6015c26b420b81ea048a058c20b016206d40e68d05077e35f2058cccd01621dfc67540b18416027c656804101f605bc0e380b1229d1dfe04f8cad0efe065c6cc477f9a0a1dfc6cc4d2180a24a8a3bfc13901ea027c656819b18ca023411a94350f061dfc3d287c30f5a04840b18327070e0f249638d6b1a7a507497c8d209aa7110427b44478836111a645c67b26b10a2e07c914e8417366404f8cad0416065c6828da10e0a46ca105c20b1b3a027c6568d970a96322a105c09f195a082c6cb8191032e066c6758d0518ca051c145409d80a20272627c5950b2e5aa2105c20b013e32b434e86a90882055c27b96b31916027c656819b18ca055c22084f70956064467580410d561a54067946f199a03e4894921523320dbc6b5831d028a098ca01828d1aa5082e6ce8d951b26367c68280d7041633ac6278ccd253251ba627cd9f1a0a313c1e583bf2742354a627c09f195a03e402080530416313a6cfc09f032e32b26c9cd951b3a027c656854d1917065c68242cf928a50ca145d403046b0a14147828d1a425c0c6a9420b813e0644656409f813e08d46b5810d04aa09446a993ff1a41027e04f8d95046a35ac0a0820b199a03c498d81110f360a2c3e280d9243a354c69e835527490a2e078804b1b2a08d46b58141007216542cb87950f361e84892841d284610846c9841709560494193832d221634f2105c09f1b2a08d46b581410072014c8bb94430f36516c1458c8b00921dcc3e082cf1a420c24a28811119d603bc007820b2e020c7e2cc8597007e5a72167c09f1b2a516c8bb82350516322c08686ab0d2a0c7c11a810d27fe354c0248d6b028200e42c9859927da089c6cf8285059d0a2ea21879b00a608d46b58141051634840218a5519d603cc18381108517510c3cd945d1aa6027c6ca945b22ee014c11a8d6b028200e41849451022233ac001800f14aa1dcc01f87c118ca0a2c105545d846a35ac08693ff1a4251440de8ceaa8b708d46b580d9019a354ca2d8c8aa887027c6ca87c528860364066921d1aa6322c1588d3ca887027c6ca9177046a35ac0a080390d3a1a54892804f1b26510c21b84390e1d510e01c809f1b2a45dc11a8d6b028244940278d93247316542cb8414a2ef107421684212952365a04fc2351ad6027c6829177013e341411a8d6b288648e4645544387864e861598d7ca473027c682923919d603cc11a8d6b02824c6c0888795236a132e0649304813f48e467580f3046a35ac0a0931b02221e543d6860b2742027c69e93a506aa132cb748c8b036a04c41da808f02ca2eec6ce53a19aa608d41e38d6aa733023406880a4a63708d41838d6aa47348e498d8d04a47308d48d9cd6b07860f346be8d53055e027c69e47db8c524e6211ac2350fb634141e58d529947022c05247dba6361f6a265c57d1b4108d63ed82350f2e164c2cc84cb18ca00fc04b92f71a420c2c0c58d05027e044407780f1229e014c66644cb899608d44a291b32472322c0458ca3014948e69d087db046a1e5c0d58d05027e044407881bd199946ce3ed80cf018e34140d58c8a99470a14a2147db899608d44a28ceb194631948d98d532472503c3ed8d9ea4735174682823519d603cc2658797247204423edc235128a33ac6518c652366354ca2e8d0509961f6c91cc1430b76365a8d9c0d1247250ca3edd45d1a0a0bfc8628d212366132c0ac8ceb194631943ed8235128a00e4134837328fe031c64582b1288d51fe1299433050a08249f386530ba946ce265945d1a0a03ac6758ca318ca08d44a2806328660a1491c8d5304d246caa2ecceb194631942658235128a50d414292391aa6510e13480ed23670b7c33d8da0994733ac651945c8fb701343ed81831a79328e6518d53236603cc11a8797288546ce0ac84cb01ce00fc11a87c1028604dc6cb8ccd0882441c8d98d3d04ca3484144936c9947132c01f80f3046a1e5c1348ca30222050c09b8d97199a11048d94ca38b32)) (q (ReplayFast.packedGroup 6 0x3c1194873995a482434e860b0c2a19ec9f38325285e56843b147cb870a32b42728747189e058406380190d3a1aac2ca8cc318fe34740db835b037225fc57a474f870a32b42728d048e8f1a7435487cb09ad0e16272816101a2031c06980191a12323c6ab82b11a8236cc668869d0c161aa430a86ab036e36041ad81b903560cbc6dc84d50e9e0e142588abf074202ba272c4e502c2034c0688d57018e323c1588d4100a200646848cd1041a031434e860b0d521aac2ca869510e601e42228437138623bc0db8a511b020d6c0dc9599065e1c146dc84db0e8e2eec57f48ef82c2034c0688d57018e323c1588d4119a2027c2c985951ade0d541968b0b15a60fb4575487385623504028815b19a2027c2c985950b2e10544399197010e35bc1aa826304d60cb46938dbd1386167458548739b4a334434e860b0d521854a178db909b612dc4ad44e5841a058406880c7088213944398c87058a056c34e86a903722962439c161018e031410684e510e6110491c48dd832e3252439c44111ba23bc134887300aa4e941588591222e0c9c63f804318fa320c185957490e732b422084850cf621cc48848ef91ba32b41aa93a51a3a23bc52e8911992e32342d78c8491df4e94355859300865a6c47780592df623a41af891091df1aacb4d8041008635249eb8d77065a233246eccad08821aac2c9859511ba26cc1aa891514ba010c02089b12d36244c47793d71567027c1f2859d2dea4f341968cc494bb014465684410d3a1a54495870b0cf64d2252cc4db09ed24561aa809f0b26165463f8c97190a322419689151616244c2ce892b04c6320a46ec09f0b2616541588591192e010c46e49b38882121433d8873193123764d8859d190521ce0ad82690c060144a239197233e0dcc5598dcc89cb1104106816101a200640628cff090a19ec68a420d82c2006410684e50af215ac68644e581a60064684857b1b7d08360b080d300321a74354820d09ae13541628c651a1108360b0801910e6083446e84e5198615cc66b48dd9a1615cc6e144e58a8e0344063801900be018c04f85930b2a23746408cff1a0e32b415883d309661f842038b89182a1fec1f6882709c923762be85731bad08360b080d300320832439c16101a60064627820d83d234220b0c16118d2006462c820d27be06e462880cd18d6216662787cb886a4fd2106c16118d21a7435485950b2e083426a8437082902fe04780be841b16542cb841a82c331541068c5301e21f2c25b809f07a605823e5c01918b231d43e581b918a11f2e1068c550f96032c62f8c5300be4b8c17f830b263a316a3e5c0cd18d631d400c8c590ace12ac2598c6f02b6354a106c01918b2065c638401980c6027c06780c914ba0064a108c51195a0ac463b8c5d058a31a41e985af041a31544398c5701ea1f2c42c84070fa64ff242cc2c518d212ac25b84b318ea31bc2af844126f91f2e00c80cf041a315403194210192314452e82b118ba32b463b82c518d216bc3e5809f07a6014406286ab0b2a1a546298859096631bc220919727fe3184190835518b60c241968a5890e7027c1628c6907a602740e28c5318ea12dc42cd3fb10e10836067801914ba50846568c77019231441588c5d058a31a42d787cb00a2295410647cb813e164c2ca80431362167462d420d841a01041458019019e03240618c50841b569400cc0d70032297464e82b3077e360200cc59914ba164c97b80c9013e1a7434a8cad0032325c641859d058a1f2c1068055274a0abc193885903061c3a42ccc93191a077404f8c7f267631f446e81d0841b032400c87cb058a323404f8a5d195a325c2cc859325ee320c2ce806300c21a7434a8c850b5e34142e8870910b219ec3e093e7050a08323e5c0c900320b14646809f14ba32b464b85990b264bdc641859d007e03142ca84410f9631fc2c88c850b5e26cc8cb835519120cb458547cb8882027c0648019058a323452e8cad192e16642c992f71906167401f80c50b2a014c0a8808704ba32142d78bd88b2301549d2919706a9058602f80631aa100660b0801882db0c2c971416180a200fc04a816d229d016604f83e5030216bcb7a401980a200fc04a914f14ba0ac465685990b264bdc02c869d0d56165400c82b310e62bb41628161039630a4ad08d191a4a347c05785af1b310586077809f0c261aa435585951982042c6628cc7199e34740cd81f507a6164459a851f02c21f2a614c09f15da167404a8a5d00a200fc8a782b10d3a1aa435585930b2a1a5414581cb025e5664ad08c4f015e338c65c8ca5185232c2671c0950d3a5684057809f0b3a014401f914f01de0ac41858ce29853469c2d78c2899c7017c030859302221e543cd87ad0f8a50ec1078ce31a8e002c8d3816495db297404a82b30032014401f914f01de0ac465685990b264bdc02f806119b635246988d8b051632ec6f0867b1ad204443ca879b0f921f14a4d92f915da0a149f34d69997616642c992f725dd058604f803d0b2616540fa859d0eca05846144cad888632b26a8cd51024534ee1e984028033297404a8051007e453c35486ab023e042c159929901de2974158805100be03149fe81210956313c00c832f065a35fc6b4943f04d205548cc8d84803303bc69d8d3f065650fc69c8d4304d2006294cca5d0566014415885990b26) (q (ReplayFast.packedGroup 6 0xfb43c5924b1dae221418490c320760dcc00d89fd22f622fa469c3951149233624288d3090a233447ac39511e923364598485249622148618041008a21641f68ed70f1625444b9880300ea01dc2e3951912d60dcc4668309207525ae9a0896a92a3254445948ad9b4622b24b9c8b30b8a2546b4488d3872a234a45dc6430cb512164728987130623944b988591166200c03a807300ee01e424289c50c8622ec48b801b268217144a888990e760e848b8893292a3214c4bb48bb8db2193c45988030d9e0e8c8a28899112e214c3ec8d7b045616fcb2f894a890b139424285c5130623944b988b310b2200c03a807300ee01e416f88c31176006c4b788a9074259fcb4388ac91772394459807500ee0dcc453835f2a521c0482644858d7a260c36c88e512e62164459807500e6011403b807926820dcc8f7875d090a13944a888a7115a22ec1af83ed08ce40e24c1c8e512e621642cd807700f217b44c188bf09ca26fa4c1c8e51306261e45288fb89ca23ea4c1c8e513060e1c45484e51265260e472897310b201d403b917106e6261c27289511306229a4c3c9c5122e260e2e3835f209525de875894a92e7368c462872f8c6a1cba472c39311c925be13e83a726dd2396142885900e601dc1cb88fb12de0b7c47a82cb11a623d44598073008a01e41f690150eba23942438467202125be1cb88fb11d31af445ec75b0c6a1caa42cc8bd11d2164442c88fb072e229245ec39312de22f41ca84e5136925be2c88859072a23124b3c75d244d258e321915290b3010c022885888c31adc230495b9a4623ec8b883871265247e0258cea91b71b642ed87089167256c45988db12c6247a4adc3890726256a46dc4e523ba260c1ca88da92c70e24459838b09ca260a4afc8c323be22fa4adc8db23ba247a4abc3a324f5254627288c2927b0b0c89582bc926f112c92849159b4613944e249138d1a219247fc58d237521ce873920c9007200c36b94b92b4245cc3a8852b10e6257c4b9928b1279232626f883290e7260c1c5953f123d200e43985911372200c47f898709ca23241048913119201cc02180770eb60b7c4e4891512370b2c7e049138b2226e447f8209122524564e48591137201cc021804500f2149c4a8848713560fb42338fd4922716444dc8043008a319c4a8491184fa58ea439c80311fe0e544e648598d7e4a32401c98710b22674439876310064f92477d1f91f6521ce36080410086438c272944890b301cc03b807910b22734b0d88c92c824b0c4d5863512a2272416f84870596119c80e4859a3ba31ea401c38923ba24da1f7c9290b2224ca00ec08b018e4c9200dc01b07de255c043401b87660fbc043801d0a5642e400d8131100623bc4398415226e25dc42c895e91df14ac276880291bb1adc8fd48d7882a136a397c75b0e5d21ce9a082410e0e0d4242cc52f12c5200e374813109aa56cc356956280370fbc043893d07de021c00b94651006006c42c471584e60b7a00dc95b003a53ec29590b912ee164400d801d008a25ac4b9871511565ac238ac6b30e9e492c445871505c2570c1d0891a90b314ac85c895f12b614cc4bb480387de021c4ad852b21720fbc043880312ee007420b8045091625ac4b383ed0d6e21644b785ed0b8e41e425691fa90b3259c1f6853112c6368c4578043008a348c3b088d704123f5a401c01d29f51f2e37486c105d65562315c3ed0c551d3e31091628b231b0ca9a44e584e618f4a1b43ef8a5642e41f7897888e3015402986ad0d3e0d6a203c05500a2186430782c687df14ac1f783b327762574299817312c10fbe02b805500a614ac37484db0d5a0ecc1ad438588e2029a119d3b30239060607096aa82db05f417d927e82c30334a4c403f8c524eda007c019001e00fc661819919ad017e6ad80cb192900fe0078019007e06540cd8d0c807f003c00c803f0316064c686403f82c2003c01f801900be031404f83e50d521aac2c98599021608340b68ca1190203c406680cb1a1233fc22092f7195a164467d8c3319fa0c2c0889327287505b635486ab02160584007805f0b2616640ad8199030203340658db50af2110427b84ab1ab64bdc65b816d1a5506060cc820d192905860078233070a0fbc0cc8c950d56003c119838507de066434a85990b264bdc87c80cd1b6a370c2cc800f0b264bdc3a38c4f195a32dc04f83e50b26127c0b08dad1a4a0604a16416181e205821f7c01900be027c6858ca11902127c07880cd022634243ca8747189e1e84a1f8d06870b1664007859325ee006402f86a90d560834085818b05663652119c019046633fc6858ca101b203c468482c51a0e058625981608467003c35486ab0332062c085820d04660fbc64984b307090fbe25580cd0196355c6ac8c4f096635521c2cc87191a2164a1842339ab6032c63e80f102c2324a106c03f0b32165c690416180c6027c24f9482801f006402f809f07ca1854301816101a213941c28747189e003c6aa8cff199235642598d5b032e329c9bb82a301e20fbc0518a22801f0e14272820d02c2031c00c874f001e0c9c9d28873198632046cb8cfc801f13940b080c70032027c00782b1190231fc649823311ba31f2119c49f2659003e3a78385195a13943a38c4f041a006402f806300c2027c3e588731a1633f43f08d0707a612cc20394871006) (ReplayFast.packedGroup 6 0x40e41c38adf04822a141d99342a0ff14bcb3f8be4a0f359842f79378a07323a459b4fd78a8e13e4294917111d22b7a7eac6452d493f062c6830b060654f42d14ed788964eb48e24be38a5642e45f14ec5813602da75cc443090d2f8e2978be30a5e151c5dd8979076604c485d82410c9e4b542088ce3018657a2710c6330bc61a026efc7192c8d37363768d7c9b73178c33e4db1ac7216026d2c26506e5355601b803d0896188c92d8d549b47215440f84a29b33149c3974d9788f60b743424d9586d248c2186c6d7297107b601d803906be0b8c35d830c83d707ac0f680869aff1d5cb194d7d81fe54ba6bdc63d125135a63a888789aab12349654d538d661234965881d101600dc01e862d25b1354607a816299bb03441248cdd273135369b6830b0f8a1e6c4a54035806a470a528c03514a10a2e01a828a9a8f00d48cc4a55806a295269dc035296d34c601a93d8935f00d44d74c1b806a306a692c0351af9348e01a96ba9a4300d4ac84d1f806a53ba67fc035292d33ae01a9288850700d41414ce3806a5552668c0352bc1333e01a92ac999300d4ab84cc1806a565265fc0352a1932c601a956a993b00d4a964c97806a54da649c03522e9323e01a950a991700d48ac4c89806a543a643c0352391321601a9500990700d4a614c7f806a465a63ec03521d931ee01a90f291bf00d446f417f806a05fa635c0352709144e01a851298d300d49544c67806a4bf2632c035242d315e01a921898ab00d49074c53806a486a628c035242930a601a91ec982b00d46a6492b806a24aa437c03510dd303e01a90be971300d465f4383806a0e0a585c035229d220e01a888295ff00d48834aed806a43fa019c0350065021e01a808695d743dc16047f1806a11043f84a8f8276048225fc6db097d252602789488b2310b42c84a5d8e3249ba524ca49013d296601d96928be7151cb4b42878be60a1a421c52f108522de297967487f30fe445b416180920582523c4432545273635b92e4939318a4b2947f38c521fca4e2c6292a75270e298926c929704dc4a549bf81e6513a4dec41f1a75105e21b84169373091ca4d440f8c8e103a4dac6c12b5926ce360929093631b0494049ab8d824e1a4c3c6c127210c76360831c93071a4c34a86970d220c624bbc6c121f125ce30395d092df05ccab2496b8e3255b24b3d577148d257e3b094f487e3110c1f847d1849a1f424adc035088a09ac4954951a8ae15348db494b81e204424a4c0d727d124ce07395430f8e0b7c04c93bc914f115c453492f826e03c425b88e5282116462a4859092531af4398492587da41fa491c63906b1246685e939b21d5245e01a864b21ee1b642ed88eb2786444c360918486431b041904915813e318c22b8d8092170a349cc4905806a512a47dc4b728dd1da60268769046123d60648dc891cb1e4440094da91a7167424f8a8e87e70f4c20f83f2919b097c0aa831106e5231601b80d30ee9230e132831527664d8245fc427007a035c0a28772917b00dc0638766916f055c21e84f70de6524418c849307ed22ce1b59318915f1b7438748ad8dde1be408348a98882322a055c28f0155229e0679472914b109c217907890b321647ca83c11f1921661e69656864700ec96e42f18d820bc4191468b827a048a254c4671661128e254868b0945200e01a8087232e09ac38545cb806a03b487991970e150d1631985e3068916460a184b109d2377c43844c3806a014c8e840bd819a02f220bc4c300b600bc20b44e58656513224ed0611c3e115c82943ef8c02184415243339c42115c82a40799c2e0a3c7e240778d7a259a03ad1af03c501ce3238c0e808b2194021d12d2c01010644c88412c4900d64598803008200d4021804500e60bfc6918075050a368c94791dd00ee478c03c8917138a26d449986cf2a32190c30f82e91132225c44e885310821f643b7935f0636252c164835d256643ac32e83cf06620ccc2e5846b02725a4a03cc07300ea47746d18079071624ba03cc0731006348c8ee88b300f2221486195190716241203cd24b0716246203bc4e500eb22bc03988b300ea1adc359838923ba0fba03ac8af00e6348c401807705da01e41c4890500ea546424e40759166164403982ed125216344018d23120a1b3c1708897112a01d4a8f962f12491276176892f090b1b0445e4079872e36c203bc0730d82573203ac8b310061c5c17082ed10ee122c49140739166200c38b88590b1a1adc472848500e601d445288c500ee229c36783a305c6149445b848d2a3e1f5c44a822b2a321cdc4af407791ca01d44529171070e22a203ac07300ea13944ad407580e6216403a807706e624544568899112a210403c88fb10061b3c459858d0e2e010c022835f2cce22fc24e830b1f8d22fe30f80410086011475c8ec50b3a22ec164935e915b200ca8c807989ca245a039c8e510b2200c93c8885218622b445f807311ea5464485407384e62214861888d1082189c459880300ea01cc03b8079003645ec46189bd26821714b4489489187200c03b807500e601e400d917b0c8659fc1ce83a1230245c459a48bf90b2239493c8885218622b4401807500e601dc03c82df11865464453801b22f659fc45f83a112de22a2456cda311a5121647288b310b2200c03a80730082011403b8079090a23346d188ad114a)))) (q (q (ReplayFast.packedGroup 6 0x1c8438e85470a51038e495814d0d4a1a6cb59854718da049c2078c730e3e1a9c30b860d0c0a1c743b186810e0617ac88880e305464c4a207c14d0d4a1a6cb59871f0d4e185c30686930e3a03a40d987631a46334c0d88131010a13bc207870f21fa43dc163412798da0534352869b2d66049c38f871d0a8e32443b1819719a613bc6e885491b89334e07486a710de021c16d8263063a4c4a648cc730d4a1a6cb59871f0c1a181438e87630d0217ac68f4c738e3e1834302871d18e61a043b14c6d9bb2065c6ec814d0d4a1a6cb5986930332079c636808718e613bc3844c738d4a1a6c222843909a131b635386170c0a31b48888c73268e4c4a636c6a704ca43fc87d9312925731b46ec869b0d4a136c26a84372d661a9c30b8605032e066449582a318e64c4c87d82651a3d31ce30b860505461a9c8889312925731b46ec8199032e1a6c35284db09aa10dcb5986a70c2e18144954c6d8d361a9426d84d5086e5acc35386170c0a31b40cb819918e624ae437892b04c64444152931298e7151c352869b09aa1c7c30686050e3a1d8c380868098db1a6c35284db09aa10dc0a696b30e3e1a9c30686050e3a151c639876318da1c1438080e322221a0416d931298e7151c0ca8c6d8c0a1a6c35284db09aa10dcb59871f0c1a1a4c38e87630e0251e434090d91b3631cc6ea892b04c60b6c8fc8d2c898b0ddc59a414d8d4a1a6c0a6815b09a9049e26283271b76151c89d8d83239a12ac0d981ad036e334c6778c9101ea049c3d3879128be36dc0cc8c6ca27736ec2a391cd098a1a6c353839d23ce1a9430b860d227604c48b2815909b6135412f843719fe24ac06e82c2898b36ec3908723098a06a40d98cef1b064acc29792cd95b20e9459752b38e3e1c8c1bb8b3aa55b2d841cf8b04898b1a9434d8dbb0a8e4734b5984db09aa10dc38f871d0c1a18142a38dc10e021d8c34082d712550d361a684c48f2753cc3c989bca5531b0418986aea5470a5caa15299a69a0fca006c0490842003294bccff088a4992949c48d20f14a4601893c08023468424f80090022438a73dc4571cf54a36210892ea447428c71884572111383e3a886bd0dae488c94640799c1e01e2911c7510d7a06ecb2192228beb17d4952528dac861d22914ca0509be281a32cc6231082202c22c92290cb1351e36085950dce4e3a2e5c6d90b951ad635a84d88aff160c2bf882b82b203ac482421180a2351a030c94b0f361e143e2821304220184415528981ea10b40585281a9e61e4c202527f8b4a530499847fb80aa48dc16985df010d004e3e487fb002549be073843b08fd49b62a7958e8153107c1e980a9080a1e264028788a4d303b433c942aa4cf03c49fe525b896603c4a41523982b613da2d5c3a1250907f62c985ab252e00b40fe9310a1d3137cb36853121d148de1008242952f1ccc8e88a96a46315142f99062952f2a5c51c51d1a3a214bc2988a2ea3a328fc2968a3695eb1b3c36586cd15e937de5ab852d16c113ae21684ea9beb47446fb80d71be9474606980cf1d592e5e2e38b96a37746eca9083f723a1489e26e951aa43743a4b3f52198c861b349174a978a6628c254aca970a5e14c454a4a97953a14cc54b5217955e2a942968a9aa42b4d74852520f8d6e16828fdca6d074a296a890d121217947e6147859d143547de59b84a989522c628f7c643126d2a4e5498a2d071a2d228f6c6db23d9427e2a6854b213d47b6ada870891a70c2c46951e388ce2dca8eec6090c024672198c6cf066147460fe85aa92031b6448051c987ca128a480c5d92bad23c647885b51201470e2b596448be72eec2f951bb805e00c417e4bb98a5e28622f9cbb90be6309a6d1c3ed1b4546de2ce842b0ba946be36082ed2955469e17782228faf12343eb51998d820da43854d21889a34828cbc6d722e501ee03d837282fb0bec0be837e97fb29345fe8a128cbf188c233865ea323123422583ed25b659e48c288550a92203422c518587da47dc96d518181064a4a8bacb2916de1ac48c8515982de06728a0c6312281454e0eb81db03ca04ca021c0432cd923fe17288fea29f14c42978c08a26f1d8c3845117984a46345cd5107811a058a87fc26904ca0a7287cc0f1289d43ce063943281a300dc0689124a1db04f421184b309d102c609e80b0a1cf149494345f58bee17d4af550e3a8ea115c9ad50bf81ea059283fc5930d7e1aba83cc5ef0a5e499a81cc5ef0a5e57127ebc91924d249027eac2eb06392c4612493550f1e02ec004800b246d223e0ab94768e7b031cabc45fb8d9e17bc3b6852f0e2e123427d85f70bf61cf4b3388948bdf14bc44d85ef0e711c9e36c85d90d7e1c2a2f7c6cd0d9e14bc44d967f111e1c9c7ea8bdf0bde2b7c5e09341048204c41d983510e0641c2447c89b111e14bc967485b886a52fa393cb110e4e226c297885b20712c467eb87270a5e226c7ea885b16213f5e393852f11363f544fe8be08e4f1cbc2f7c72711d217ba2e5c6bd0bb6474c9d8957f22fa1c24220815d0b951c9e7eb852f113659fc5d945ef8a5e226cb3f888f20f241fc39c873b0d1217bc393903917c941fe297889b10b541e6297889b0e76226c447852f0bde41e49668738a0f314bc44d8fd517c13f5e2a384f91fae14a281cc9fd15c13f5e474889b111e41e483f852f2cfe3f545ef885b1fae) (ReplayFast.packedGroup 6 0x334e6699066914b013c45245e78d7e179c385414d826e05326c1d00f1e0e0cac805485990b2360a781c08f217d0ca619583291e0547468269027078241c28d2d14f186d213e85291a52051168642785a0952f2a5c8e88a44a10f42847178457210d46a68d4930b2dde30f2821d145229222ea7d3d04307923e9a168c2d305a2021a713c0cd018e389a703c289051a381a765c13f1d954a060759460a34f111427b518996720e1c54351198d7a1caa88ac0cd01b239aa751c13f02723a8a189c31304ce4cda886cc8321f543fe0ae84f6a1b303240678df288db11b49c65041803a3a2a802c6510e913f268c488791f91366e6cd902a98a71a5435586a918a5366e7f285af202d334e32b90769623366c66940cb81962c427e5c70b01fe0c626f3c7af02c9080e1e4904c8403080417e82030581343e6878de6900703944014f878ca253fa78ed0a3204e195c8594ec7865e55d204cc6d7013252e275ec0df100537b60728ec4852717840434097812e02da04cc6ed2b4215848788099035e194c149935705be1d1438087050ea2194c87885dd02e640123a0c5090a5102662a082930ac243c49ab809902ae13dc92c87410ca60b7c3a887050e0217743a290048e83194c16f86f70e0215842ee87410e8a1c7c0cb81b5037250246f68dcc81330a4c2b087510e821d1475e809918324a0204cc5610ea2436414985610e8a1d043a88ebd21e2194c9ab82df0132067a75ed0f10ca64d5c16f81b90a8214a40d28099816e02641614deda70248d2477d0f7246e0c82452c04b1e391cfe88891a706351b7e83083bb2081114635586a92219052e07c814a85330e2c53142938dda568439f829302ae063c3a290cb0e821d5c87881950e024d5c67f888f0c1a194ca3087510e0a150422885290532539c7c381d11f96447c8fb82b111de229423386a587162e0a228c7410e8a1c043ab935721e2055c67f86df0dee1bb4382871f0a820a6487f93f31b9a446487b923706390a660ab87572d6a1c1438f80f92252052c67086a5257a548c14a42938dda5684329875721e251843a886f70dda1c14380873f0e3e1d143a0845124b21b7caa68ded24720a4c2a0900485270a4c14c911488a311440c585412b463af2228d0cb08a2150475ec6530a523b1c7c394e706364a52228d357016606640dc845106364b4c14b923488a315040dc81b50e3e194c13992b9285e539c14c93f30c3648442288fc7064e3af494ac65323ee3b6e1c38fde9d7b3c8c75e95751db546767c083c71f151cfeb3585610e8a1cfc3a093570e021c143a892950b2a1aac30a909f11f24f7c8ce911102ae1fc495952958ac243c432994610ac24a540ab870126ae43c467f86df0dee1c7c6e687450e7e1d44382874125674b3c2a08529034607040e29119200a09cc95982c6a59f1b7c3a0873f0e8a06d488c81b9257209cca1792b3a1ee473418e52958ac21d4486c81a7035e06927c3cf871f494a0686c819e98e7012c6395217887a49ca90ac15102010f16ac58967078a40c2802c5291d8f3b1c80250d98a8214a26f6d2591bd93b1e4b38ec72081401686c8fa49efb40147be43479f0e0d1a8e6c25d246d46663018615054944ee8918356a2670a4c14c861aa23f588c5e8509f8c061854151502d87963df2640c60725291f8630095e68153027c3f08c811a12341c0548c588e53190c3944fc98ca248d214dc46715950a5614d82949f0f0f241df902c9d8f562c32b8f869d7b3b1c18383051d793b1e7e4830b1d8d017602e9337213d35ae19b8d6b0d5d40d612f8337246d31ce0278c729fbf58845414f87878a0f3481a43479f1e0eec7c3420184020d1c17e4d5f98664f4450d4d1b813e0a7462f8d5f23f2346a2e1c4c10b853f2e7e5825104b23f7a7f3c32b065e3f9a886c10b16153f1e2cb91329dff035c02581392932522a452ceff1f8e443445281451e11443601e803b1df13f1e09c88a5007a00ec1e48fc6a1ff0ee4a7650d99f02195c7d9500587920f2c8024f7d9efa0f1c7c348a581ae078c3dc87bb0eee25244524eff80963bfa6cdc0d51b35334e6cd80d919a5427e2cc86aea0971674822c28914353bfe027804d1dfd2e5e5cb8b949f973f2c129904a9c7f012c71f4fb988ce24fa7c6d09f24293bc6304827b04e64a9a71fc0491c7d3a7e06980c71d15399e01c941e994738ac6518e8a9cab5154052808b1cf9394e0628dd100a2021a721cf491c2e229c80a4017802e02da704c055010d37b688686de9bcf3e0c1e4900a86cb0cb41b24dd98d820dbc3874dd58b5e10bc9404dd19ba2375406980cd1bcd375670480c71ca9374606780d7019237b2009c4250025371636e91989b7740942a690189b6f014406d80869b374c1c7298e66925710ec4954d83a0163e0c1e1900e9257039c4954d2d8c9e55fa687c3cb078e3e32677d045079a3ea254ac13f1529334e0658e54992348dc87b90fa89d7153c2754341829e0d040994c738092390a092c0f1024931b609f911f022d2a560a181371de1261e09c81471d3d24ae00b94c6917f0f2c7dc46a58e3e261c9b981328d37013c9d04101820204ca349c797117d183631d86058d7e4362207ca95242d053602580390ece049e3d0940709ed038e071814d024e343c2a68db681c7038c390871f0a8e17cc0a6c5471ba21c8438e8528824f)) (q (ReplayFast.packedGroup 6 0x17bc3b684bd104a42f4502c389144520961c48a06897b0e842f78825103e1db417f920d07121b342978a1b2452281425e86b7230e27deaba92d093b30e847bb8fa50d9a14c439c8897103627649168389144927661c48a0891ff0e842dc89d90a5e17bc3b688ff14ea42f4511838d151523fe1d085ef0eda14bc366848f241a1ce444b8a1511fe0e244ea49d99f4a23a41c3838913b127c64f88a0113ed27c683489f1089649443218b3693e327c41c98a5ea0d32d745a58b1f13f2190cb3684672292450253ac38714e93e961c48a2e9eef0e2450d48ff8e3623fa50aca79071a286a4f6c9ed167627b46bd8389144127b66bd89ed0b7223a450a89f716a62c745a78b3d0c86119c1f6914102e6509c43580a11012116a50ac8e908fa47dc59584df213127b62dc892911d2181c1c48a1b13da28cc5118a0708ce05cc7bb851e93db0e2450d858d070e0e8438b86cd0a621ce444b882313b2277c24586b722d621dc08f82e91cae27b47b689e693bf0e2450a49d993be27647b689d49f3305cc28f4f7788fa51644924f6d88ce43a275cd6d31d71395e1758369257a1b74af64a65823a3152500c3930712299219cca0119d6395c19c876317aa0e2c8fb93929de728ac1c48b469caf0ce43b1847d2d810ce65008ceb0671085e10b834486730ce4598838b17aa0ce65008ceb06712e2e1b892e29713560c18e4339867228045c490a920d241e25c4d1752d820ce45008173034606845c58ded0232046c3608fa51f56194c3908b8918321ab434f8511092e395c7bb8049019a3ecc387958d26c24dd41a28f6d1de60ff401d813d1ef23e626f6c9d323112e2e3908b8b0ce2199c6f65175867228048d29174a36f1a5c34f8708a34b0ce48348a00a1534694854854b0a9a42628d2cfab1f6215247d2519d9a461c228bac173034606843e380e70a3e1a5c34f8c1f0e1217a46c9513b810658f2834c72102e62bac0d14f778e06198433585e3063a186c6ddc1fb2d3d2fc698293af1e052e2e1e592fe9713147c303860f089e3484aa186eb0d012bae3328b8a878b098c9534339940213e419c906920f2071c0e681cf2d82068c92384351f6a42ac7b28f2f1d2642540ef913a8673280419c8c8f005a05cc0d181a117e204740418155248e0b546dd83cb23390ce65008b890a22145430786190c6e1c840d181a105aa4cfc7bb867524de491c19c8605086a230c0398aeb0789453e01d80491ef144ee25993229ef3094c8db4b89940218dc89d8b891ef2068289dc1731401445e13a8032a15342842a790a8a0f33ed4855854b216141a67da83bf20e13de633286671eed0ce689486c106713dde7bb860f0cc2533c28f849926c24a6a7bbc6370e422e24a698511267e1bac37a85e306261aba575c1cf15d6560c36e958d22750ce60a58339115d3d6e7ad83bd07763dda7adcf85078e3de260fcd0f0cf21c425f8c6372c692806a9f8a00971719bc0738ec494c748343b685ee940328045318b5f16aa30445ba91170ec62c9c906844b0eda49442f786451bc627f459a4a63982228041bc85d7a29e298c60f4379a4062e2c6048c37070e0e241d086cd154628f488b87390ec6225c5f8930f0bae4e2426f8c2d215241a435b81c710ee0de47ad4ba18dba48125c5cba1183e0e845f6903917152e8688b8763070e2e8497a8ab92712300462584df24822eaa5d0c48f07120e1c1d086cd0bde41e43b6837910be48342fb92a514fa2e1c50886b727122e82531c52d23492806608868787160e5c1ca91170ec61a1c5a58b6113f2299c29886cd27122d6c358862725560efc1dd83a31f160da456046878716445c3b18395072e1a1c5ab8df714e228049c491748d0f0e541cb82f90d0e29944fb9389169e49e444290c322f64b9c5a889fd157d1a1e1ca83970d0e56fc3588a6316864e244fa4a63ab7e298a88bcfb52156152c2a290b09823472c6088b4d16d22d9c5ac95bf168130461c58c11184a311424786cd07421ce444a915b222d4d6e47a8e92a3974d541c591caa6ab0be45b4534daba656dc3da533b8cca4cea4b3c6070c1e1a0a1e2c967078a3e2a2fac52f091a17d29a4cb650742310a9a3c7c7267719bc30d4f339e3e3ccc2d78f04a65b425c85a85af1ffd36ee6dd8f808cff192caf9867ea64f1114220868084ab095c12a904e9b5b027c215841f1b594c9637495bc934730e41f68b9892fb25f44d183ed12854c4e28494caa18f431c44485f7112a1cea252c48d09494c4615782049ffb42549bf8ffca2c31d448b042d985ae0b64043530b85b60b740435307a0ea3e542a69066a5fb1b2cb3152078bc6481a977c38b16554b96ad78b20a5c70dbc0434dbd8bb2183267bc13119ed17ee1d185fa99ef0ecc9c04cdb8c4e286a63bc09f07ca508c6898dbd18ee33dca498cdaa007400c0534ebd80a23af246bc5bf11ad4b5696a8b848ee318843b852dd85560ad430d412f80a604bc0e48c50a5ab119c5eb48e590e223943d352cf81ea4ff2668c17919a1254606b8950870b10841c24d31836e34c2959c13f0e7913ae0a384ea8b9718d42e5491780aa245a45ec0491179049609b8124930f04fc4c3527f84ce49fa454c577115129560288a548dcf18a4ab743dd8dce0f7294ac0832cb5324e1d98c92870b034c1c24cc98e423322658c6c1196142fe29786cb24d5) (q (ReplayFast.packedGroup 6 0x30641604ca580aa2942005c09f07ca508c68b800b18b931bea1e945298b7027c00c8df51a1634244dcc01118b1002e026809f007a1dcc3ba89450f9e08bc4dc800b1a4e51d462d4c5d813e31746a18d4100223292453c09f007a1dccac389451b6633c44538c6ea3ab027c6e18db5196e00446384d85813e372c214809f1b9636fc65e801118f133a604f83e5275511de04f83e51b0a50146c0891508ee340a655c09f1b0a32aca058ce8a27b099c18e509d99f631648fc8d12822b127c08a5011813e00f49fc8429001e449441691d52022566a2bfc57d0e1215fc38641498292051c68050859a1604f46615013809a012c6635011893e503268cc24f049234627f3c07100d6121a7d0c60b0c2a58a2665cccb1a0204ec6614ccb827205146654f9d8c9648d233fc1030cfd3c26833854f20d53bde36086a105d64dd2266c4cd029508963f0829d190244f41124ed98e4609f4338861a9d6b491475a4da7883e10a46d34eb59f3a3ad472d8ef711ca3e8234dc24d0d352bb601c803d1db121ee43d8aed0e213b2e80e90171cd640543c98f489a6b182469a4eb192ce57c4b0641ff83fe559a194cfe706523c220a0c141028a3b2a0a0cf8b02823ac254ad0130a9e40424c3c9871529319e269805718cd1a46348869709a9420e04f8cb719e6502c6e14e99a3ee0e844ec4e13826204ac1b94a95952a384c09e8e98a0fb4214841909d085641f2842c42d2109449e95c912705794a1ea8a899d07420e8c55d5085884e10bc8425243852654e2841c4290862420a914d4e7262147f627884ef010d278e2ec860493b7278c4ee852f13b546fe1d186cf237e4e9a149c5df052546be19291aea3df097c89551cb8a9e4a228e0c1b509ad3f1e21684e8882b3f1c3878c9f082946be13b863d0fc2320430d4fdf8a8e2a167ef8a8480f701f403d48738a5a119c43951a5a2f62f7a8bacb7908ce2f022e5c75b0c8e172a8a4c59d0ba11e062108780a26f11147574db98c6636e22d0c61f0b41435e5e58533178107f635f81fc830b061414150ab8c9e02b24f8c6cd0a6627c284ac44b16312ffe36c85d92bed1d7e3af8bfea0d3196441c50478d9a14cc917437984f60de2819cde32381178636090328203076408081d6847308e42f09538a0672e2c386502f829e4dd280fcc150e111f6e8dc84e88d070fb4325863705aa23ac34185c508ca1f6a7d7c21f2d791ac635986b116853eae350870c9f4b0e4c51c4f9f868a286a7cbd5f111d53e460e7960e9f1b1b7489b4f898daa0ba443b4f778c960b54a8b4f7583ae21740e9417f8d521a740bf4f11a0663dd4788417f8d5605fcacc4f75865a3fc27b3c6070c1e19f27a7c6a10e153cee2f990b09d5f1a5c34f870a9cf32a3c8c94cd399a6403a709c987152a3aba706d0d9018e396a6fbc265044135ee355970321f5336ea9293e704d61c3a512ca251f220eec7c44a839506336a0fed29103f92a0e7c68a8299b73e347d747ad8f5a05aa61cc3892865306e0fd96de98233cec2a58f6696af012c0248e469683181c3078680964f1b743984af192521d8a37ec6fd0de21aba54dc7e129a52a3e30486110d012a0e7db85491f5129d607994a1279529a695182970052539252fc3cb077e403a07ed56901fa4efa51bc67b0ec5289e07994a1266528961df83c9205d285607291331d890cae1958a8e9413322c88844c5898a3d92503d0ab1e5e12cc84a49f981ea50fa4f5cf751f3d1bd630682248dd71bd437586ae80830104b3f49d9a5aa2f9a398c6c1271d1a1e3438e13051e3efa343c28d05123832317c0e7012d187657a87388baf10ec21a83e289c318bc66d44bd863a4e2c3568d210a3d0de611e82c086730ce44d784bd06f20ce434a86030e6230421bcc339135e0ce434a86030e6212f434385d70b2a02bc8fe8d0d06f20efc5af8b272b962d1a25ecc1b06730ce425e84e113b235ec474861d0b72309c6218bf7187a2e7452283ed2e1246bc0af8501138a20e4405828712d518764ec8d7b11d224a430e86092d3227ac2dc871d13f20b2c0b890d722ce06841ce86a10d5a0bcc17d83192b06171482186cd0d9e2bc24fccc23173230e45fa8c0725ae59e24eccd7b11d227644f68b6893b327ac1c48b59169a2c849aa8b6513b22d024f8c64322a927ae5208a391462289c54b8a0b13b3190c366915489c333ac25e833913b205cc6bd89290c0e147429585b90a3e516434f86ad11d2509c0d08c1908fa27c44f58b4d168247dc972907d1cf23e5c7a784e111e927c61b492bd2226484a4f5c14b03a20e744f589ed871229124f5c3890e3629045188a27143627acb3f848b0d9a163435b82e92485276619c84bd1af6209447fc38715052096534839313f512f6a9f83390b7227b425e882516c237dc5ab8b6f1692137c9208b28904b12f42dc82f9104a23fc99e88e913b22d3c59e8b53128e2c724ecc9d909be3eac1e583c9077e407c823929306de057cb2a81a293b32d148f78b1a91ff12f46bd88e913e12096412933d11d241a2412ca671af60e4c4fc44bd8b7212f441288ff267a27641c48a3693b314b44ec84df0712286c9208a1293b30e2451648ff897a23fc1c38a9a91ff12f447f84df1f560e1c1c483c913c656ac82386f9250d23fe6bd8a92904b0e1c1c48aa5267a28fa25ec3a10b7235ec47f89d90a5e) (ReplayFast.packedGroup 6 0x16542cb82c5282e0674085818304ca228c19280b50ec614a4261853d088d042e16286a90d56042c0ce820d282e16542cc81d107664f1c7d0462f81e6127c3bc42c5858a06748bc819d030718540c1860b0c060a7c67842c585161c0c09786a90d56042c0ce820d0c5e228c16281d29147027c1f286030b320994953462f813e164c059897d08a10b1635486ab02160674106861522ce0a2c381812f0d3a1a8c2ca869521f64a2429287510a8a135c0e883b308290a2e30a86ab0c06459c0ce911922f24a22097c6ab025e0a2c1628d05148e0204133862f063a552a317c2c5025e1a5434e870d0ae20a2c3178235034d18be1628d05025e291c34a869d0e1a15c413082450a8e003c3a39013189e08b445142c5851604bc34e8695058a5074317818f195a4664904876119b518be162828b0c2a027430585950b320554aa58369278e0b02162c28b0c16185416281bf0306295416342c5858a04bc14585650c5d228e6378c8c8c5f1d1c627897f12822942162c62f058a069a317c12f0d3a1a5438489b70b26165491f847b195a180c145860b0c2a18bc14f93ed238e2e2a162c28b025e1a742c985950d2a156429381930ae21c244db8cad04da48fc23d82c51c2a130c4bf88a31283027c2c9894112f60fb44c548a38d3a1a5438485990b26427cb4f8d3b25110a2e097869d0d2a0a2c3868d05148e1d7465682670c2a1aac301829f063a350a145c12f149215c40d18a490e0604bc2b885650ec21d74451941d0a8e2c4c9f389ef05161d1c6278dad2c3a2d4408c8b0a96271854a0e860b0c0616542cc829f1a860da408c93c7041a0b02524c12f1146055434e85930b2a1a5438489b704da48fc23d8c8709862924b0e85590345292634e86950e1209b4656941d02aa1854301829f1625228e09788a31a0a110c64d8a4700fa1202451c12f0d3a182c30a85930b2a1a54451837106de29240cf85710e1226dc656923f238e321a524ca4911452c4e07389b7002d2926355917921f5228e637809f025e151c01e869d0b26180c2ca85990d2a4314451819f0ab2149c2b88709136e32b4136923f08f60b1426192c7001e25fc7ba805127c64f1c68c95871b95228e09788a30ae20682451c12f01ce431435485470d3a1aac34a8709136e32b413684c302160b1410692c7045a228c2ac81d2914707446528d190676442a116cda7013d04be11686950d3a04bc38687611145229e8cc915d2dc9228e68293d314a108b634a869d025e1c343ab8d050ec24f4c30a86ab0b26180c2cc9167045a0c74b4f8ce1054626ac62882b32dd2487c9438d02845b04bc68286950d3a1c343ae93ed19aa04bc68293ed045a185435586950d3a1c343b096e7114605246d985470c0616542cc819b22520474007802701de02dcb728d9d221e10e48bb8c8d149233146b681e30f6a1e84663943f048e34a2116c6150d56459c34a869d025e1c34682875d0a8e027c1f2911127da4a246ce84390342156c68883c9195235c4a058ce6825f36cc2a385950b3208b40aa941d196a04bc07d809d032237442c08589023a1c0c1b493c71956345ca0d8c5c825f08b4a0e8cb523322c4c2a385950b32068c69f87030ab6350c1b493c7025e37d4453412f8516052c0979604914f345c34e86a90b2a165c00784d52026229c20d897e9a87185435591671bd934fe65a8b13045a50742a385950b32161c67e8369278e32ac4f0cdf520262784007869d0d2a1c246d9809f007a16542cb9125114e20b4255947d291a342c66190ed1a0d33f6a0e8cd4998f34fca1f8d42998b33141238cc699ab18543559167233237b265ac22d1b66151c2ca85990336063c2c085890e062d441b48119278e083498d941b194a32ae29c814a994b003c62ecdf519192d46a0e81550c2a180c894811d004e2d4403d923b053e02da5a8c6150c062d4419d81d118320ac414f4b519bea003c98d9084949333ec1238cfc93c334cc1238d4a845b36cc2a3809f07ca1a7435486a30b2616542cc869518de329462d8cab24121d744f0826500ba1e1c17f93c718ba069c0ce855b11be05c4116805714a108b6354869d09aa013404f803d0b2a25fc5a893031a3a561c126822d2aea32ea4f0d2090eba1aac2c990fb233206740b889d313c23bcc97883931492286a655c547194a1c0c6c24ca598de36cc2a385950b3248746558235001e32943c393c72636404c0c98c8c994b32ac90e92090ec21d746378547032647c413480e505be0a1465282352636404402b831f01de4a946948cb519aa35346a152a5813e4a468d08cb6a023370c8088dd2a3e31854301829f012e01ac4d792889957487490487610eba027c6d985470c2a1aac8b39179251232ac6858ca12816337a655cc6f003247c41df8caaa3e3039413482df050a0abc159931b283647c2944c6ab21f618543019245853e37b28bcc60b0d52185435585930b2a16643c392f7278e0b0415f91790419487638185890326151c381809f25f6372a8f8c09f007a1dcca4687c1194233f49b68cfa9a33027c68c8d5923e2329a6b5c33b1ad5457e67e824b1a01229e6d9809f007a229a842d013191937d690e9084991b027c01e948d1a1905260a4915f1a1526e66d9809f1a1634244dc8ca0809f013c0248c8c914f561c4538d0a9b67027c21384291b6535067d082be99e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e0858d14829316642cb852918fa0672097d35705bd04b65fa809f0b26268a01ac6ab064200d2088cd6f1a9e195c6bb40ab9d7a002a027c04f013e34546df8d33197a33e46bc82510d265142005c09f1a2a36fc6ee8c9918f2109c22b90c8800b002c04e80ab03220012055c00b1a0a02ac08893f1195a5b92088c00b1a0a1aac88893ed000a1a5434e870d0326229a055c005025e027c2c9897d14a10016002800b013b343402cc3c91ae500160058d05025e164c2ca80050033326c75c4005800a002c68286950d3a1c3404e86771b3a4f4c21c801900b24574145809f1b660a140558d0b1a12337c6839455011a0f4c3c190e30ffe137ca3840ab91f204646d08c50809f013c1589176803302740058d050d2a1a74386915d0016001404e819b1a0a1a5434e870d0cee4f4c47c811918a20ac400c8da122bd00660058d050d2a1a74386809d1b3a10e433b93d3000a066c47c811918a20ac48bb82851b66052404f80191a1231640698cae8033002c68286950d3a1c3404e8d9d087219dc9e98005033623e408c8c51056245dc04f8db3029200f400c948c813b002cb724059833600160058d050d2a1a74386800508c60672002c00b2dca002c68286950d3a1c348ae86950d3a002c3868d050cee0b24355911127da32cc30a91670b8a05240978285064a01640028ce905322a42002cdb3013e00f400c9413134e04b407981110f361e5c3e2800504a2294a002c0050ee501662c98595154e2aa45468aab155a1adc8a540359a123364542400b8b26002ca0e80ab006a063c8cc8059058a482202cc0ab0016055401a954b06d216542cc93c7013a182c30a8cad058100d601a81a30156002ca0e812f013e0f942c980590e06083418f822d19f630cc98f8a1a845b00d40058059025e02ac106831f0796356a106c615283a180c214829e806b002c055819b283a466401a87030b260b1201ac00b0156066ca0e91990c2a1aac8b381550d3a180c34a8709136e1cac65680351ac6352c116820d023237b2116c04d013e00f402980571bea08b41e58cdf18b2381c66e42c5888e0b1418fc2690cf65492106c90501c23142055c00b283a0554097809f0b2616542cc8597041a03ecaa582ff06d24f1c18f93f1031e25f401980891b6a34ac6388d4508ae02aa18fc00b0322083610681a3041a002ca0e809f0b260c7c381833b0516466422393f723f204b219dc31f0e060834005941d025e164c8cc844706761d443ad85250b1611dc1b7811918a2547416244778b265074223919902aa44a41e58d1b04d248eca8e91b28677002ca0e820d063e1c0c19d8447a332027c2c9909c867704bc106800b063e1aaca0e91990e06027c6d9803d0d3a1aa42c985950b32165c34a80191a860da408c93c70a5225f468b959918a200cc0e580891bea404c3b983bf0796251468d82b31b0251d4631431f825e08349ed86ab0c061a54395800b283a1a7404f86a90b2616542cc852912fa33f4acc836902324f1c62881cb13c1083618f820d1a190c7e6d9800b283a04bc04f803d0b26006402c8703041a4fc46e18d2b1ba6051c129859d13425232106c19b001504b6694854f1a4d0166005819b1bad002e0968d0d025a069c0968c6f0016016410680190e06027c01e83e50d3a1aa435185930b2a166434a82350e8e313c963822d0676099402e878725ee0bfc9e39419063d0cee097800b041a0cec214c67b08f90cee02c812d02e2180c4949288863f1dcc3cb809f1b8632dc9b38cd6841b375c096c31f025a083404f8d0b085233a4650805900161a7434a867b19b64a7c68388df24b6330a18fc20d0e0604b402c8193013e0f9430a85930c060a8c4518d5e841b3454096c0590016064c2c9812d0e060834192875b11464f9c162c3cb1a350836097800b00b216642cb852918fa060e038806b08fd04b634e86950e12002c656810b8796358a02cc1a1013e1aac2c986030d2a0164192872b0e06228c87d810b1a16328468988d319f5042e02c83250c061a54395870311461a8c005869d11d2336c354860b033a306409793c9010a460435590fd1ad6345c21a92c7013e0f943f58c6f007a00643b987970796329c9bb932f19c90166005812f0a5201646569209002228da02cc6ab0d2a1aa434e95990c2a1aac8b3860b0b2a16649448787278e3502008c75508f9002e0978db300164fc400891d5013e164c4be831f01de4a446e14011a106002e02c812f0016505c9ed8703002209a43a083250eb60b7c0358a508023027c1f286150b26180c0c982a31146346c1e58d5e801701646d98c6f025e027c2c985950b32165c008819318b626e44be83bf18fa36142948703064a1d6c4518d7b216e48ec193800b067611dc6c58915172d00466d9809f032626e41e58ca71ab2355c0088c5e80b3042c13485930b32060c9ed819d25ee083435590fb033a18548b393db0e0636cc6f689ef00b2014c0a78b0b025a43f202cc6ab18de04bc04f803d0d3a1a540078451008e015402b806d199a250498d8d9f21fa1dd48f383b7107e3e3432985d300b21752150c09f28665154676428ba7d631620c1c10b04d204bc30a86ab0b2616640c19167033a4bdc87d95b9041b0c943ad96548307042c09786150d56164c301859922ce4464adc90fb25ee0672085c28b0e060a84097809f07ca) (ReplayFast.packedGroup 6 0x13e30a80050032003c2b7805500e21a7430586a9247250bcb594019801e015c0298005199a25044bf861500aa182ca17400f803200142dd800e806b15e423f4019801e164c2ca804f006a0064682403580b2013c0078429001e0014528815901d6241401a809f0b2a1664145941d04ca1e1c0d28d1f278e349420e94192836370c6798cb700be050c3174059801e001434e86950e1220ac386404f806a003c002869d0d2a159c2bf4035809e00140cb86ab2222066447c89af006a003c02c8ded11d24a0202cc04f000a065c3559111033223e44d786030155013e002800f01d61854301869502b200d42208705010e2e2c437872b04ca26bc9224035800a003c2b9809f0c161a544d7818d032e066469880351c2a59740bf85f31b8e362465c8cf506ee127c595400f800a027c1f2869d0c2a1aac2c986030b2a1664027815b00b202a4074895b2846027405793ff25ee098cb81823719fe0a1400793f9221e05046da8d7318e2335c22b934e815f001402780a912b6027402c8603125226bc355831d013e0f942c98d731ba634acb6d830514d62ac2054c0590152027602c804f0e0a375a02cc9af000a013c34e860b0d52185435585970d2a15bc0c68197033201644ad809d222223e4698803502fe02bc4749673010a09749ab82c70362235a057c0050ade14a204ec0050ade180c34a87050e56027202cc0050332065c04f83e50c16185435585930c06166415180592222089c65980af0e021a0468d83c70222500453d40af800a065c0cc80590c2a180c15186ab222202ae34a872b1bd9016630a860305461c1438388a3063d013e34e86030d2a01643868d05009e26bc054867700162bc46da8a51077247dc67983771b0d02a66b983c71ab5013e02c8d050d2a1a7438680050d56065c0cc911111f245743558059000a065c88881990d2a1a7438685751a0a4fb4659822d11f226bc0c68ded1c1e149405780351a62013c4ed852f0712299a02cc00500b202a438180ab1b86374c52880fb034a50748cc820c81f7027c35585930b324bdc0ca89771a56234c65b40ab8e06180c305868100162bc46e18db52812356c09683bd0a92361c3a28dce8153375c02cc0050d2a01642ba818d032e06640548269006a05fc294832511d259ca054c00500b206644d786a90d2a065c0c685750e061a7430a86ab0d46180c2ca82a3114643ec6f68e0f0a4a02bc01a80a9015613542688131082902ae2078a97071a0be2054c09f0b26376c63a91f91a5d016600286030d2a1cac02c818d032e066404ec03502fe14a202cc0050a8e065c0cc8d84809f35746ba83c11b1100d634e86a3037206d4629400b83d20016002810b001622a408580ab0d56027418e9703050a164c2cc92f7000a002c380803500aa050402b8dad013e00f40238053001e332c3b98797009e014405480fb0322016207dc09f007a003c6658773128a0a841e48c60813b042c055800500161c0401a80550282015c6d6809f007a011c029800f19961dcc3cb95ff009f34dc02b805500a61aac2c9859527fe0c8465988cf11da23cc5598d1d1aee43e465d4035806a02ac04e4035806a02ac0c8819b009e26ac07d8c508283050412c824d1a7105066bb824b1a9103ee08580ab05660942027c035000a042c055804f033606440058701263a44a447c844706aa4e9468b80fb11d20b1463b8141013e0f942c983c907264f3450d4141845a0f247ef8d6e81f700d40cd819111f2350a01ac0050016042c45480ab02164ffc65986ab000a002c380809f07ca1a7430a86030b2a1664a1180350342325c0d38235050a443c69581411a8a003c52c40358156042c9ff8cb30d560c8402780fb11d22a149b2803481f7013c294814902161aac34a86a90d3a16642cb8c7d2b3202ac07d81cd04a3487c68183bb1a0103ee4d793ff0d560c8422880b31bd9013e002800b0156042c27a84f30ada013c07d82d12e0503ee355831d2a5e009c07d81a305a2550a027c2d1192d002e6eb800b01561aac12886952222013c301872b000a184c0c896b5229a14a2005c10b0b26166405586ab04a20c7497b869d0d2a1c2c656804f00ae014400285470016027c1f28dbf1b5e31e491183851931002e0288557001509460278005004254bc085931d0156013c65988d8809f042c34e869501561c2c002844527aa09440278dd684a31aac888831d02ae467a027c10b263a094434e869501561c2c65686030e5600142ca85990b2e0a6427881570a5259dc63e804e8533042c34e869501561c2c002844505b24f52128c10b0d3a1a54055870b000a11149ea86030e561aac27a919f26160c744d78dec815700143828dd7015600143828707283a066c8cc831e8157042c35585930b320a6487d92f7034e0014055856b04a102ae05582518c061a5400287050e56042c2c985990d560a6487d92f70676094487f433b80e20522055c0050e0a042c2c985990d560a6487d92f70d2a057434e84f30aae02aa18fc09f0b26378463c91f91a650b16220856b26b10a66085800502ba48ec98e87050e0e45c430186950e56027c1f28593197a34cc41d8a6b06162ac2145c6150c060a7c04f83e50b26356c6e98d2b2db64112085c00502161c14b7242518a520524989819c845b027c2c98a8d2b8e29da106c09f0b26374c69591f918e1)) (q (ReplayFast.packedGroup 6 0x22ac83f921724090d8e3a8830c82530bac95f8dc50252469a1a7c2150c5d0c861a784cc85f32f2c2338b7a84a304e404e41f784f2445a0b6c1f7012615b42ab816d0a4645c427984ed09ba1b8c1d9825105f204445db86b3091a5804445881b09421b745c2912f07da057c5ee8c9306d6179a17cc64307ce0be45bb893717590be635995bf091a2cb45bc8ed70742057c3a78c9302822efa128cbe721ae3edc1df907482db07dc049855705f209440b6938285f335fc29181f70126174417c84ed0d2a190c35580f70d5224dc1b142f995c613b432182f907162b04adf8abe85f32b34573893715c907de0fb84f305f213d416c42f98ec207dc2b586850e0e343a162d27320fd09460b883ad03a907de3b0810b03ee161c23d847918521d840fb8c1f0b0d07de95f855922e23ddc4e9410b8126042c36b87588217149c0858be90216149c5da810b0a4e2b8429385230126042c0fb953f0ec21b3c6f18b3917060e1c54386c111b62f84322922f0a5624b42da858683ef07dc085c2510126042ca9f876111d63ddc2f485eb08f6321cb7885e11716046ca53425184a2024c085953f0ec223ac7bb85c50bc617a42f585db0ab211ec043889125de56fc5bc968917790946291953f0126042c07b86b30ec204d447583790bc61124128868307162c7a128c38b16b5042e868869d2a7e4bbc049864b0ec2274c36088db05f20e74085858708f611e416285e117161a843888d230cf2046c12883211b760afa17cc7610d82236c359810b0b0e11ec23c82c505f21384adf9163177d1a76a9f852307cd042e2958539021516d623d847905f10d6eaee81d4858b22ac1a285e307ee1c440188b8b1bed042e57a926a812735fc049810b03ef148c2938bcc8217149c0498be52a7e024c291852702160b14321825d03ee2e0c12e89f116aa0e844968680858b042ca9f80930a4e2dd441792bf2ae5042e293809317060d6c29380932a7e2fa4321862316720e241628899112e225450f880b1082206c8ad82730a020e1c0af8a8702161cb45ed435b8a4e024c5da41f7970e24dc5f64093812607dc2918bca83ef024c29181f707cd097629c887d0d5a1ba409883b32c0a1b9a0fbd1710126148ca9f811103ee580444290c30302450c56c4181aa322b02088c38b16c1024e04986af0222565c35185b503024e5c8974181ab7e2f02088c6af0126060408886a92b7e0ecc12e853910fa04c437496050d5a0d6c11d8c6684bb0e2c58e41118302190c3578093126e0444897815f0766555c12e4111822214ac321893707665814375836387162cf20c0c6af0d3a1abc049968f06c60ecc897815f2aae075c925888b178a5b8c59d8587257e060454490bb05ca564a375c87d02621ba435686e798ca08ec1ad46afa2e2024ea9f85d12a7e024c97786ab07162aea31dc6bf0bb218ecafb46ab8d66255a049c0932a7e2674b474093812654fc2e846a387162c922e8c38b166d16d61c58b448127148c29392032a7e1a8c97786b32c02221486180932a322b2a049c6b32c02223442088571016221444595bf0c8618842a38111225e14ac2c384652d4652f4b12865d07d60fb412b839727321e0c42585d10b6a024a354c38b16351a8ea9f86948d3b0e2c594469587162cea349c14b22211a3643c855b21710f9e1c58b2e86c714ac945433186c6093419841f78d6603de1c58b3e8127206c6a9862d08961acc246858f0d9652c443b838b012607dc07b8163002a1ec41f391b90942129cb26814309d11a0634090bc8d131b647eb46818eda226cb3f462f8db631941b2461b9a7a385a30ac209001d07f638e863903f900160028ef68c27001476c460b800a40ba301c0051429175600286fc8ba700149544599800a2c9a2cbc0050dd5165600291328b27001499d458b800a1cc22bfc005277d03f600280fc8a7b001457544f1800a4b72268c005268d13260028fca897f00149ba4295800a0a5223bc0051d8911be0028d7c88db00146e64463800a22b2228c0051265111e00287ca88530014aac4415800a4a521e0c005097d0e16002915086f30014a7e4365800a26c204dc00501350ade00282b6820f00140834317800a0c5a19fc005067d0c66002831886ab0014a48433b800a1322192c005259103fe00280fe863f001430d4305800a1aba17cc6db0bc10b165f2951915c10a8e896967e85431824308867c8533192cb154291899e087c381831a851700ac018844d1105098e668959884c344b48e2425d87162cb2128c26111dd08e634c8faa84030b0c1d98200846f10e48c7423584a6452204fc337013d08b63a9875e844f0284706420d82624c92027c083009d00d609d8034803313bc00c417f8c9e0de20a4c337119905063278238825b0a4460d4111a28e2194344844b0d1a572427d410b8d6e1b9a07dc46f08d902be34c91ba81571ae47e04075828e01d2054c6072d190036066800c813f09743fd409d80763de202fc6b723210166164902c809f021494b403584960d9200cc69123d9003e35b9184801703b42208c7e800b003c005806b00e2006401a800480170014005805f013a06240278019001e015c0288071000a016404f409d809e00640078071000a1a7435481a5247206bcb59405f809e027c00c800f00ae014403880050316016691c8cf31b5232546da84ab0f25) (q (ReplayFast.packedGroup 6 0x16a1b0d1ad24cd016e78383611e92016c1ae81ad0312360c3a98ec286c3016c1b080b181623e0a1b0c05b017e0d8478383d71cd606dc807832b0f461e5c3d784031c2e06544df8ec28807403c05f8f07011a1baa1ebc05b06ee385c81381971d8626fc3ca91b528bd0cf61bb8e1681630774058423180b602c61ae8d0e80b7402c0588f8300b608c480e826d00ca09947e2807d010a020457f8fe5204e09140c98f49067a04fc0cd8ec2867b035c01d804d0ee61d9c3e091b529e639ac60c819b050a4db4761423180b6021403192468397063c7a4414d80c649ba032d02b00c610bc215901d24de405202dd00b01623e0c136902b1c2e072c02d9029039a071c7838f4900ca10c4215842509810196122807d010a018ca49847f2039016e805826d2056016c2158425202a405c1eb808507ed016e122900b04da40ac03e808501022bfc7f2804d04ca3f1401d80b11f06385c06782312046072c02d80630ee6251481384171e9206fc0c88f07029a3b0a02dcf8300ca04e40a3813f1e0e408c76181bf067a03e47a4814b00b612ac80b8d9b082e1e242044231828e10c42a5948c8397403c0588f831c2e033c1328fc5007601f4042808115fe3f940fa804d04da40ac12280631ace072c7838139065e08bc3e487cf0ece1ea4218842b289a408c80a83f91d85072e122807d010a020457f826d04ca3f147f281f5007602c47c18e17201e100c73581bd1e92072c0a3813f20463b0c07c84170f061f341178231064e016c6cd44179c2e01e4a1a41cb848a01f4042808115fe09b41328fc51fca07d401d80b11f06403c2018e6b039640a4067902b00c6105c3dc81e30a96153481196452039105e02687cd0eee4d1411782310862405c19385ad082e408a201c0cf1fca0134815808b01761e3c3e6822f04620c9c19785ad1b363c1c20b9023028e5862058c0bf1e0e09947e2807d010a020457f8fe501623b0c6a6807906ef06648134361817e3c1c07a80f10fd63d220d4cec3083a110421d843520464054b2c901702860f4c256840326561ff205fc1b3036239ac0588ec3201e06a47a480f3011e0ddc0b187b30f2202fa058c197204d018e813806303d23e0a031c0631e0e02c40a2c1c914bd02c60ee80631e0e014c73580b11e920d840a2901d0ab215ac0eb810b067a343a0a2c19b1c2e018c7839129011e109c2ab902912a2051400e87932015109e2328e1703ba018c78380530a8e408c049814724da1a1488e877f00f10d8673580b11e9203242a38ec3027e3722058c0631e0e06fc52f406383d2409c1b0901d0ad6408c2ac902909623e0c09c8547084e3b0c07892670f421ed40f180630161109e0c8819b0c363d221b0c361204e066c70b836103d23e0c06b8139204e151c0f187b50f6e1e844a284b528ea4054a3c9017097240a447d84268973409c0c885571e9227e481144b5a04e0234213c1911e910d860f48f8301ae409c09c85471aca358476180f106c2385c0f194390f6a1edc8da87a10f2e4ff4a26894b09160c9c36a82e30d761dec40c945f1cd6014408584dd0942109c22b87bc86c33b0c07881e91f06035c81385471aca35843ff90230aae40a4411834927721ed4a3788fb288250e48da84b50972405c17186bb086e1dec40c84a11dfe09141b0900b02ba36dc3fd48239046409a3ffc1e91f06409c2a387ff1047064c7a447ff89ba3b0c07880d728de50e425584b30f9659623fdd3051cd51fae0c48ec28f97498480b4793862a01e2093c1270f691e1e0568fc48eff115c98a90148eeb0aec7f2475f885a108421384c1a046405c80a84c124c11d6674f8ca31d3e39523a9c3072ae91d3e125824d209d0bee7198e0b0a9638b20bac2fb02ea48f23a3cf631eaa15947b244e18d82333c634839d09c11cc6038933887cf18cc1a285e311561afc3b08135240a481c15383e723d6009460a8d9724c51cb627686db0ec21cb446886970efe1c440f487310d0a11e423d8c290a721aba398c4ed0ec21cb446886c10e2209a470987610e5a234434b84ed0db614e426a472d8a721aa42f485eb0bb613b43b081eb0b0e224464346a989da14e4354472b92ea1bf61c5891c815b43dc0fc912b01591bae1bb8d508dcf30e488345c38dae43d48be826b2d9e0abc2e146e390da1fe4907464d9cca0cb472645c3a4e219342e146af8216160a355c10b0b011aa602992008d47112c4b5826f24411a7657895aa8d2b4cf431e947a8d07371496992bf0bd24df2317c6db085117c629c85f10a5618bc29c853f178d18be1d095fb0e7622548ad8bb1217a2df22f8c5390a862f5a12ec4ed03d209722f3c4911a4245322e8c2cb140513361d282e90b1a1adc43b889722890be6a9f82f911d22e0217ccb190ba22ddc2da84cd16f2179c2f895cf05f117c62f8875d2c8117c61c48a0a85f31b348a2933d0a4e0be22f3cb790d9a13348a28897104616d42a38531097610041c485e705f2280a2f3c5c52b9e14941ac89230c02286c05685c7141917465bc86cd099a451444c8841163216d42e88963140517463669145267a573c2938b7705f32df4139889522b6226442086430ca60bfc87485d105f2217c2f8872d223d174644b88230a621b348b5848b1036225438b858d0d6e21d417489f68b6b0e1c53944e182be4a4a266c3a12a7e2c621f3c6dd0ec2) (ReplayFast.packedGroup 6 0x1dcc3fa8945224a1e6ca6887791cce397400482ff04ce0294142927f045239f42cd83f28173127c058c7071d1d01d6185894a80cb151c2a786fb1d150186147830b00c1018e026923280b7018c0328e6b00ea407442d805b204602c478380651cd602e47a481c5205212c405f8f830a96037470b80cf0246405a05cc0651cd601d480e80bf1f06037470b805b204602c4783806310b6405c25980b91a7901d606e80f9128a016c81180b11e0e02fc7c180751e92390c8e584ab09661f2a03ac05b204610b405f8f830a9e037470b80cf01623c1c0328e6b038a40a4258807481bb04140328e6b00b6408c0588f07096240a40e780dc820b016c81180bf1f0602c4783813902421e843da810500ca39ac60c80db00c63e5c23e412181623c1c05f81271f0503e60588f07017e3e0c3d180f90242049e43892cf03963b0a090c0b11e0e1edc02d9023017e3e0c09c80651cd6018c259901710b6041680e80d7292903e605f8f831c2e033c3db805b204602c4783813900ca39ac0f180b98a9603e202dc0bf1f06019473580b900b640742a680f880b702fc0328e6b00b608440ab815d2016216476180651cd6018c0e7902910b602c47839017096e0c1cb1b40b981623c1c0328e6b00b602e480e821102ae0574761900b020a1394a26900f065a1dd2082c0b11e0e3b0c078900b0f461e5ca2740b9817e3e0c0588f070272035c05c8ec306c202c478380b91d8602fc7c180d700ca39ac09081c3201e0f0c805815d020a40a409c8063096e405c0f18437024d0486082902901623c1c05c8ec3017e3e0c06b80631e924ee4a2088fb28de405c255843721fe0d7c805410581623c1c05f8f8301ae04e402580651cd6016c03181c5039e1d7c7a4900f06920f0ca20946f0f76402c193832f09561c1c878815d1fca40ac67f83230f0d02e605f8f8300ca39ac05c80f9a052073c52f40b980ca39ac05f8f8301723d240e18a5e8173055c05f8f8301623c1c09c80630172385c69e911d0956115c4479014817302c478380651cd602fc7c1805b01b636dc67f843d202e405425b874b0fa64b3a058c0bf1f0601940a28e6a80cb02fc7c180651e9203740df8f070272071c81480b90192018c813819103263b0c70b808b12a2407422080b121fe12ac93396370f460e4c9ee40dd817e297c7c140b980ca3d2405f8f83017240a40e38a5e817302fc7c19023028e152c0328f49204e064c39e8e1680cb057c05f8f83017235946b084cb0f1e1e343cc87a50f5e053411580f91e0e074409c92cf01ba0e7436a80651d864cbc9e587d71e05019603280b18162402a032c0bf1f06132c3c787a501f23c1c06e8327259e12ac07a8139029a46d43c687af128a0324024812111ea1b0418a8fc500761b9c08287071c2e40ac03282530ecd041605f8f83204650fc80b854f203a4f1420c40f9829a02fc7c184cb236a1ed46b3817f0352073481480b12016052407c9023028e06ba07cc0f9130604141a68304835f152cae941a982fe053405f815f0172075c42c832101f2359c0a48341098e16dc182417f829a02fc7c184cb0f1e1e64761813f27960bfc0bf8859029e51b20bfc0bf1f06132c761813f0f1e1e649e582ff029a016c1a5885d201651447e291230e4e43da0a6c0bf1f06132c3c687af0f1e1e64047814d1d8604fc07993cb070e058a0a6c0b9057a0ecc7f280bf1f06132c3c687af0f1e1f0c04780c90162402c090831105fe1b0418a8fc525f2053478380f50712058a0a6c0bf1f06359c0a581cd09560cec1e09029202e408c2a58123884601d2058c0bf016104860aa805b06e5037609c9308817f037481481b903760af409184ab017e3c1c06e9029035e3d2407a81b91cd6012c0318121006207cc0bf81f91f8a106c01d90170966408c0a692388243015402d8d1f024602fc78380dd205206bc7a480f5037239ac0dd804b00b610740d49023027a12cc80b8435087210cc80e902b202a445401e93050f1e1e94a6a94dd0242402c129832723de3f1477882c28353037481481bb0372016c7e48123095606bc7a48e6b011e02fc78380f500c6110480e94f30a8a1e3427c8de6829b023c220843d203a4054a7983d32455048e05f8f0701ba40a40d78f4901ea048c811868b0f4e1e440dc8e6b28be0cf2091c0dd205206bc0dd81b900b6056c201812301d608c2091c0dd205206bc0dc840300b6048c02b8d1e8247037481481b9203a445405f8f07035e3d2407a81bb201e39ac0318d67202e3b2c210814d11ca1e9c761832b07f2402a06ec0bf1e0e016c0d4902302b6048c735805101ba084467f8087203a405c21e84b7202a1d2c40287ab06ed048e0d49023017e3c1c02d8123096e405c02b84371a3d048e05c81230352408c1eb8403888210f421b8eca87af016c68f8123017e3c1c7a48057202e05343d3837790e24d2a0a6c7911002517ca7989bd1c2e40740a6901482471fac0d58e6b06ee407488a81a92046056c05f8f0700b6018c09b80f1251a405c02b843719fe521470b945f0f1e1e9409184ab21e10dde0d681ab0352408c0ad805b01d6110411841a986ee3d240c481e503510dde05f8f07096203d434587a3128a1ebc1bb8e17011a100c0b181b71cd60e2487941a9835a06ac05f8f0700b63b0c0788591203a03ac0d482319c120af202dc231017e)))) (q (q (ReplayFast.packedGroup 6 0x10c0e5820f04220914392876303ba015c039852b049614fc4bc89590d660b0c4d2894304c245ea161c9c312b9092e02b80730a56092c4bc86cb22f60e2c44a876b24f20e5c161892724d62482161c02300de4b7c8c582211f3d092e1c58397166a462c460424580ae1c943b180732bf205cc0b8968102be14ac118838b127508c61c5917b106a249a108c20f0e4a0e5446c95a70e55083e1078975042208ae0128023003e0084b584211839625943a88fb9042108a6434962684231af4021852b12f224fc32182111162439c4ac8961128e42f4225906912d108463218389228224744349171218645b4486420f8eb625d20e5c043039606bc29585690ac21d743b0820f138e084429b8998842345ec44a88891301083e107852b0a6e266c32286cb129a45544c2420f8c4214ac8bd88991082215c4298645042216c42d996250cb6258c2108395041e236401295491161083e16683950b5a015c02a805300de01c42f6820f2a220f2c52c8ef5027a27aa108c5c50b8e083e1ca88d912d2133c10841af8eae06ba0e5c20f12d9010e0e5897500861b8437e802100a20ec40b883ab22a5089e113899a8087072c02142278716249a022c05100a607a4618404392ea010c4b2804512c20e2caa0891c808b015c4bc8053008a53644ae4045ab7e2562021c97512f2010c022895884230e5c458404580a2014c022895d2b7e270c4b081dd1861011602b8073299625b485f8960808725d44bc897112b21acc02280430a5e2574a658960808b190c359967d00862214022895d21861b24367873b2d6624341ce84708397072c3a88978841f1b6469641cb8eba015c029895912ca1d6c4b88643041e134c0e584df12b9083e4b2895900ae015438096b529be532c4b6896125fa24fa0e5c05700a6134c4ae85311f72426a0d7c99d131106a602b80550c8e53aa0bfc6530dae1d44707817f0e9202642e18d0e82ff1b5c3a892c0829b068cb0481a6829319c418f4145983206dc0e1819c824f0f6c94741258d82320c18241238d761b42090c0dd231103e699b859681a3034455c40dd872a0e2c53040d1ade25bca05fcf930316387a05cc3a1207102c6246844b24b9029629788391132244c27d406781261602032d28f099e10fc380939c802f066464040098dea37da003c0091cb6001c0cc8e92800f002472d81231be6019473880571d06015473280531c9a01b40118e3b00c2397400b800723d2535c87a8e970b5e3694aa988f3072a2702003c02500e20fec71d80531c9a0bfc4a5879b10a2015473280611cba0194738830f026e002472d80571d0601bc003859b2562169474b824d0b5e109406885cf00b6194cb39401780a6393402a8e651be6018472e80091cb601ac011806f002e0bfc0338285051a088c02d88ab05bd005e0298e4d00aa39940308e5d002e47a2033c0571d0639f420f80531c9a04dc6f9894b0f361e7c3c288310eb216ec74784b3093e139a030c28f1a99005e73e80531c9a04dc07880651ce2015c741802300de166c0308e5d044202e494c81128013015c74180551cca008c03781dd014a005c72e822123d20a142cd80b11be657fc71d81a70e6239f41e980bf049a09240338e9700b6115c74580090df615ac74740bf80ae3a0c73e841f00a639340328e7126c602e605c860c8163029400b8e5d00de008c11082970796016a00bc0a500a6393409c80571d060154732806d00de00ec12380171cfa02c4aff8e3b1a9a01d4142879b1256252474540b180aa399405280531c9a37cc1478d4d017d005e02a8e65048e00ec0298e4d0272015c7418007083e005c6f990d9051e1dcc6a689451c763a4ca1a81911ca1005e00b8e3b014a57fa00bc0551cca014c726806d00d601bc0388016814b015473280531c9a01b4035806f00e2029471d80b121b2035402d80dd1cba005e6a68285002d037600f92a281630bfc0298e4d014a38ec4a5879b0fee1e143cb8039027207740328e7100ae3a0c02a8e65004a001c34d8e9701f2397406e8773266239f4058859b01720fca058c0551cca092402d80651ce2015c741802300de088c97b82851be61d6400480b081bb015c7418025083e037207cc2ff00a639340528e3b12961e6c3e280390272015c74180551cca01b40378007048e07d458b820f129244946f9859b1d16107ca668e7c814b0bfc0298e4d0272019473880571d060154732802500e20c5472e80f9014a37cc1478a59083e0fdc73e40f9a1b202960cd8e9280cb01540298e4d0c9a029407c812100ca38ea090c1210247065c74941218792396a082c3c700b5029605280f985fe57fc1838e3a81bb4cc473e40a5814a03740298e4d00aa399405280f90fbe00d207cc0571d063a2c210805500a619344508e4d096e3a542598e8f1cca092c09d80071292449472d8563121e11a448440dd9d16015c741805300aa0d741a88e4d096e3a54732824b02761b7401a83570fbe0bac44f89490376396a05fd5ff1c75029602b8e8300a639342598e8f00e201b425584b7284a3a52032c5ff0249002622182450846002412482471ce2016c72e80ed098639342598065093e4c5473e4065888603b42618e4d01e2396c03291d68013108c72d813f044e00dc003824b0ee61f04004849f1cfa4c5472e83092876166c9ca4009800e089c72d813f006e) (ReplayFast.packedGroup 6 0x15d42b68066878715740b6412581fe52d2003c0070249019e00380668783001c27043ab800e1aaa1c2c0070d5d0976003825c8707001c2f341f7800e07da049c0070125042e003810a869f001c1a7416d800e05b2131c00704c50a2e003828a86ef001c504400b800e002a1b0c0070bc10d36003882a8697001c9214293800e0a4a1a4c00723f90d06003901e830b001c0c2433d800e57f219dc00723390ce60038b8a8657001c19c4321800e12f216cc00705b10c26003930a85a3001c1684307800e200a166c007221907ae00381ea8587001c3f84297800e256a141c007120909860038d928497001c6914247800e3482122c0071a3d08c600385a88457001c6754227800e0a0a110c00719c508460038972841f001c66741f5800e33220efc0071981072e0038cbe835f001c65841a9800e324a0c1c007191d032e0038c8a8193001c64440c7800e321a05fc007190902ee0038c828163001c63f40a7800e31f2048c00718f5021e0038c6a80e3001c289406f800e3192036c00718ad01ae0038c2880c7001c60a4057800e21ba02ac007181d014e003838280a3001c4414033800e00ca023c007010d011671890031d25009690684671065008e27181df0aa5008609c81471e55007e298966d2349001e003895d0d52007a00dd0ad2d5a425a003c01f0036001c0f4961e8037007c00d85590ace1594012802312b22584adf802112e90096012801e804301b403580212c8256ac53240078036001c02285590aca071c0b8891d00460e84838404582e205cc003815f00460114113852b016224d43b88835046224c49738b350352241a022c0550035001e00381dd0312063402281ad00ae014402980bf1da241b478790591cea022c06380f1026e12dc98b80ba808b008c0b88046800f05c448e952702e6057c00d8007008a149c02ac8e91fcd01161ce80230036015c02980a7035e15ac26980630089001ea93839d0046001c02a806f035e029a037c0550046015c02980a729b2140c02240558122006a003d527073a008c00d806b00aa014402980710306001c0d7820f00de03247fd8f2d1d223ec409c80cb204a19ec24340c98396008a037c20f0046006c36295ab249247a4037852f070e239a037c05700aa0144029806f1ff63cb474890931f623f7409c80c9007607d40659445204a42bc33c9524841f008c36782e906f617f493e81cb8a5e25920d7c39d071626a4949898483070e1c1c488e311724cf4053c38b1335001e2a380a700a2014c0038fb51e5e032409c934c81630e2c4ba40a78046006c02b80530aee134c0318045070e0e24470933d1169018e3668866808b0e2c4c74023804606bc00f4023803e58cc00f80230a4e590492495ab120626ec8f488cb04123664465806b00de272c16f891a8047006c00f80450abe156429c8023132101164e880631312007c0288053008a074c4cf815f225e2552048c06b00e21cbc240406383d2007a021c6290161008e02b8053140d007e0c1801b80c625e4048801f0086008c115893f0c46190c036806b00ae0154037807112ca119c7fc908f014e0b2432e886921865464486801b2176092a053c64300aa014488082bd12da0e7439b85af26f502460218023045601ac03782df00b60b2c458401f8086008c00f953f0df9009629b8044803f007c2938974803f007cad58974803f08ac035801f004a01bc03882df016e016c16585d1118e149c92483fb2445018e01180431afe018c4b892250a8602442a1809900ae014c0dd8f1320ba2654835409181322594048805100a60ee40e8409195065b04036805700a2014c0378071032606440e38e531e123ad2031c39d0e3e01ac02a805100de0af420391dd0ca21c5418f40238396008c3248979080e47741c2804787422472011c1cb0c9225e40e586530086015c012805100e2001c833905d0842008c769824504220fdc82b402380460bfc0e5804320ce015c82e842100a2001c06680551fe6014c78980910ca601b4035804700de01c401c892f026e252c83a87950f3646d440a869b224a4c1423a847320ee09241238f4d116e016c838964f0cc614246dc89928047072c021906700ae41742108051000e033402a8ff300a63c4c0488653008e008c037820f273e57fc7698039026e018c239878110220924123894500b63f4c0538221052e388a031c05720ba014c789842100a2001c066892f20ea194c10780630f1e204c98284751e9a22dc8388509132e1ad4471406380a63c4c09b803900aa3fcc03185e320ed09160668473101e20448da8945260a029c7a6818f1c45083e012807123d23f4c10783fb20ad083e02a8ff3048e00ec02b905d00a2001c0298f13008e0f4c10795ff1da5084622b90710336388a107c421019a04dc48f80690f021acc40284d9080902460e58653008601b402b8055008e0084012805100a601c400389750c6a4b0c32490f5023a47a41fd8ebb041e3c4c8338ff320ba3b4c7e99057019a1084078813703ea091c1e9877900d21dcc3c08765100a114c1f684550122101443189ba841f25d43248635080e0e1448e83a112f1072e1dc81cb00863ddc1d688cb071224ea0e5c1cb11d225d20e5c7330489010e0e5820f0e4a08443b182450085092e8bd896c848b0e7402b8073004a01c41fb88ab12f225b497689688087)) (q (ReplayFast.packedGroup 6 0xc6c10f811704f22f4402c8ac501722bf202cc123028e573c31e83590a4e194c00989b322220c6c10f81170c8609e45e88467084a1b3cb318b5b22862264420962702ee11f402c42798246045c0a380130636087c10389b30c7a0d6429392d32b9e09e45d8841f25b62134861914315b509e62c686430c46119c13c8baf0896029440588411bbe5574b13826f25c109e6233864325b60fb442a87f9101a21b4204845a822f100c5db81230c7a051cae783590a4e100c21292d3002626cc888831b040e087c08b8bcf08ce188c17082070ca6017c5878b6f073e05dc13c815f033a539c23e8f7c84f3112c2808839107a1f941bd85f9059d05de35686a1048a13bcac1843923823b2208bc2e117622da46138b09080e30f438d848d0d461fcc0af858d0d6e003c3be80a1033a137436982452b06177c62040138246051c31e92c306b2149c20192d32b9e1c741ae8013040e087c10a9463022e05dc15b834f0afe01bc0598087059209e45d88b69184e2c242038c3d073e1a8c0af87ed033a07741e74279976e119c0598279084e2c145b08c2f08320e7c3f683cf03ba4562213c62300be2f72043c02b004e02cc043434f8246190c31e814706b2149c96195cf0e3a15fc244806f09261254059808705920d3cb13886d10d621a43fc915b2186584c5d7818125b6450c57e434f9762107c1a786cf15b5107e3218b6316b22b0c3518899274d0d3e1d091451132214c96d8bd0856f048c0a3863d25860d642938013022e05dc10f9463042a4b4cae7871d16ee109c38b857f091201bc24984950166021c15b8ad116422e5436784cc856f0adc3678aca856f1c5c5bb82b7159e2c7c2668b90856f02cc2978865112a456c20f84fb02be112415b94a482ef09dc9508177069d109e2018b84873758fc02f800f09be302a174c58d17622da45848c1318064b6c35b871b0daa0ba4a9e41e18d6e4784250411f97620a6c0f086230736112cb3c811e8737309c6108afb0d6e168c8f292e683c32ec414d83ed03c2308214dc2f9173907861f6844b023f30f4b388c0c822f18f40a392c306b2149c3828013043e518c10384032b9e0bfc0918653050a1c9438e847d0be6151405d8edd2136050c08f8baf16ee045c311879d0fce0e6c1ba92d30afe54542449211246223f405084f12575047e2a285f3093e4204a2c857e817717cc32989d9223e0be42338bb12cf22f1a009c35d080618f40a383590a4e4b0cae782ff02460a1487d82f123b60bac382870306e209cc14f82a505a202cc0cc81930176004c25481e10ca6276432186ad0d420b842058ec909ae047c2f891bf0535004e329801303c2102c76485f11661004e00981e18266151487040138d5a1a8432984ab0816499476484d7239a073423e81e100260efc7564013884e004c1df8f6a884f0efc7b94013a5f21efc3e2879b00264f2c99981431f45004e7ab80131ea507867668feb20ca417c7e68f8f028607842e44425828e086c212836f063510960a3863d06b2086c0cd82730549108e02b819c883f13f427f844b16ed051ea9f8146880f2ec461e89c51739051e2018147080b2cec1c38a8887bb03fc083819c8083188c32192510a5e119c81c8040859f2104405862308be101c32e414787ba108c20282ce808317bc90d90d3028e0102167c3a1083e436c3ae81230c861ccc16782f90be6112c3409251070e2a2a167c3a102460a14255842516ee2ec42258623108614bc2f780410aa215540a3c76d101a051c21884e703c213fcaae82cf105110961d088ff207216d2211c3dd21b61d7476d8122883f0e1c54043dd880a2cbc31e90db0eba048c32183dd16ee2ec4225862308ce0294405884108be1026b13840781420b2495d43dd87ba436c3ae8123095242543218b19166202944a3865916650f7686d875d0a5e2cc2091c077024623a45e9430180de0c021ecc19b29e1048e474812286031ba42c541238806048a148c54122fd048e5d98409083e048c85e8b8082470a440918409083e1db41808ba9084617ba180c83d0ede20e440585470c7a112c48c924107da18a4b3c92210b8a137496c8459040e09dc050854f0d7a1b6c14e870f05920d7474c83ce8523048c204841f0c7a105c22590bd248259e441c84df0076488460e898d04de1182091c409083e0a4425581232242105a148c40906021c741ee8c1d0db654fc5b983d908121b6c180863b05222f7a1ecd2b7070e2ada148c58f080e1024180841f175242f441b953f16e6436c58a82e90da6297455b821f05224a3caa4819b07b20fbc95a43dd88120c0420f83dd1701108e1ce83a123162c921eed0bd20721db41ce83a30742226c8c5917b158e52bc5ef430198922e7c81c839d0742462c5b541238812107c2558417217a1db444d84ab02463124973801f07ba2c32091d0db217a1db444d84df095618f42118123156e4b9c00f83dd14b5048e85e883709be1c6435d913525a20f940868dbd0c0a2f7c38087030602048a211c291251e04348e444098a8e10245e54421aa7e2d7220fc54708122f9c2978bca88330fb4429880b25b6437422d441785f22ea2203c547080d102629284078c7a1a72202c6bd21cd100e3a890da87f703fc08e43f782e60e0a036c6c105da01b4b4c43f38896119c32c40f7aa7e03da1edcd35069a5b121ebc55b0ae2) (q (ReplayFast.packedGroup 6 0x54fc08f81470ec6045c59b801305aa0e2c5f24117aa7e004c08b86a51631045ea9f801302c621ac3b581171672492c59541178026119c08b906707420e2c5f4416388ce54fc16496270cbe190c39485c516764d0408b8ae3073e419a08bc4671b82004c14282c905660ad47458117003a165422481e110d6589c1c5816283c3119c311880908bd058e3218be8828f047ca9f801305aa11f414286e10772465c0a38b830ca20b2405d8bc317ca2f34b4a862308ce483424788fd1072007442096270cbe19042e28be1268254e457082b1073e39ca0a3d53f0247048ca9f838b1631048e1c580ba823f54fc08f801317a9047e1c58b30822f4104715410f8c9e090485d95db058e1044061822081a70bb41e040d189da019a055cd47268242ecaed83df0825028e134885c80d31264019404385aa09cc1d995e322461f8a01fc2cb17cd005600a8162806f07a41c24015806e004c5f48037008600fc544848d0d720fb400a8069094e0c2c1a9406984ee004c1f68629089612342e286b90b1a1c6440e88191036214c405922122de222c96d92d90c0218dc28082070142057c14e923d21960b8435082f30ef60abc2df80690b8e1b4c58a4069a4963132021ca89006e004c52b804315120dd41c780d08087004c01bca892a7e051ca9f8a93091a005454486b90b1a1c64225862907da034c2a38043041218ac3f99679001e213442a8037014614ac26e8431101a207c22c89cd022e11949e7810f023e01a40558831095e3f1a08fc4651272048c138865510c1043e2e68122808754fc9e7953f1512005454980d30d721af43ae85271b3229340f485c70086292c295868881a72884314820900be0e345b44015802a00fe544803f2a7e2ca201fc03f071e2eaa01fc013071a284a00ac11f15121ae42c687190896058c2468d5507da272448c90eb007e2374069884d10aa119c216916f103e14044e68117011a043c0f0821f095a12bc1ea877b05ca0b9c00a89ad00ee273a10fc1631512087c08f422d845e1f3c462421f891a246446e86b9089600fc233842d21d6215440f811709d214d441341e187da187c1cc943301561e0c25787da82c72a240b181e082ef54fc5a4411f9512047c0bb81e1872a30020bbc11f02c754fc0098a92823f047c0b18ba8828f051c5094163951223a41ca8baa828f0e34594411f891a2a2435c858d0e32112c4e4891921d6237401f884d10aa10b42a4916f103e14044e68117011a043c08f882d0f6613a4257919b02c5048e116924e823f034c40a8474822f12341f689cd02861282021c5830b0a137423280428083112c02040fb8c86112c1f980a481770c343a88b390dc202ec59640f7892205e400340bb817635fc186865107721d548cb965d23ee11f429587250a52418436f83bf0e0a155484c884509be5adc07b40bb9afe2cc202cc55d00b102e61b08083067501662ab810a8027100c0098b8500b2051c0098cf705f1004e02c81230ca618f40a383590a4e100c6ca80bb0026065c086871d08fa0da408b80b901f630f208bcbf701f7119c1d983468177048c32187170c46016431e814706b2004c0cd80230a4e573c38e80bb175e2ec4225846724a20294420865d05921a54043826f22060c045f540bb80b2051c38e8599091202ec09186430c4618f41ac80130336149cae792bb223e0b2432e886b22b62f44b098bc8817701640a38013021a1c7405cc3ed0d6e4af42cc82070912554202cc63d028e0d64009819b032254140cb811b0806149cae786c1024609cc95d82a505920b4c1688207043e0c5405d86230172045c32180fb25b601643fc959e81f703ec5d8411784e6043432989d9176e106440e89cd179d02e60a3863d06b2100c009819b04e60a9410f8bdd028e18f41ac8013033609cc152821f0246149c88f86c12b9e100c08d81970322541495d82d305a2081c18a80bb0c460b2438e86430172197436d886b10d2174c8ad90c309124e9c583961315f902ee5bf8b770592194c23e861f0d6e01641a382b5055e0d2c394865d0b4221a42e390c3174a2cd48a18ad280b3187c32989d9017613bc36d870f0b8a1b8c45d402384ea52b2009c4030c7a051c1ac85272b9e048c969801313660c6c103821f00b2008c17c80b9022e36ac08f41178c46119c07d90e925b6017c4268aef1696430c8a140fb88ce190c5d7844b059e029205cc2f90c8646a408f80b9175e24dc5f540b988ce190c8748c052cca2bca011c059028e004c88882e10636087c10381230c7a0d64293840325a6573c01180b9185e2fe461e8c172352483423388c88173048c0a3863d06b2573c20186530a4e4b4c009831b040e087c88882e100b2008c31189b305d2119c1cd8baf17de14b443981dd08fa15147d340238a4e2ddc5c6829b15ae253c4a98ba3172658fc26f86d50b1a187c35b87190a5a0784a8f877b07d22084422884d0976008c2a8920f0b8e173407d4059880601645c2814700b22ddc009911105c20c6c10f81230c7a0d6429392d32b9e190c5bf858d0d6e02e45688b8f0d9e56ec9d340b9828e01645bb95cf25a6004c888831b043e2dfc1708acb0d6e1c5c36785f516f501660a380130636087c4d981230c7a0d6429392d32b9e0a1408b827917a201645d78ae91686112c1d2804080b3051cae7863d06b2149c96980131366) (ReplayFast.packedGroup 6 0xfc4748a3b0c2a30aa14dc36306b201dc5d888e9053612ac03b8aaf08220be214dc077176223a4255829b070e118c22a953f16d1118e03b953f16c91156009803f00ee27c47d24411807e01dc5558a9d13e22aba1e0c01308d90d76009807710490d661b1807700260d64522953307122da21acc07709560a6c5d8835913e200fc0098a39071254cc5ac435980ee12ac14d88e9176200fc6118c430a661b3403b8c43007e308cae5839d25be4d22097c35d082100feb17849308c6473c097803f00ee11f45bc917500262444292849506b2248c22a86071f32516449283c114351256b1785251222004c8e78463025e45d403b8b7908fa24a42dc860708aa3e64a2c89251402286a249c9110926118c8e7962f16a5124e1c48463239e004cb178a3288c712ac01f82f91222004c8e7812f08c6277c7b683891439118e5958f6d166d04be009807714320e2403b8911166100fe1b1803f122201dc5b4803f00ee004c4f6403fac5e1494009846300ee2edc5e284df0e5e11f44ec803f21324064878812e88db1b64236403f807e2882243d0a10e8a4182240c50b048d11e683590750a963e5223ac151097d0c6e24586b706350b7e08b82de88e74b3495643c1872e0e241c982ed16da54cc55842ed87120bb48b883c100ee0b2c3218b632c4e21a442090c32cda2d3cb178b5b089602921e0c2ed22e22c8a176c64315ba54641d18899112a21048ad95c108e60bb403b864308ce2d8c5d889111842411c2808c0d02be077a176c07705f22c8c5ca8b77255e1b6c17683c1172111cea8c889910820e4c03b82cb0c862a9cb138a7884531904a58822888e3226cb5c417fa47605fa236c63908da51e44f1446d8bb217049e1913e88c715040b98525077245fa22fc279166111565028b3c87e71cb41f944539c3240ea21fc6450c862ffc5fd4439988e2b740878c168867004c4f2423d8dca4e8c11e8c9c885b1d841bd4427805a009c0838050884b09fc019441f8896558489743838db60e0a20ccef307160e5c4fa441382de54221aec35d07923d6a208cf5b077e3e12206c7050b09102604a82d5298d0d2e2ef808300fe193c855834b081a08f4019440781d657c2104c20900bd001600286928807113c01943ff9d6214821f9c4ed03c10fa6330866b063d0986023826122790f8e085858887af016c1e588bf1ee2412c7cd437d87963f0a189c6c1257e19d445742f784961a12124c25704924002087c10f2bb642ec13d827f05ee3272179c76102821c42162c2c507fd0a067538f45093e3d0a033c3ad00cd09de81283c7209105d60ac8da480cf05d403342679e5a3fec196904882eb062c8654067830a019c14084f502ea099c2bd81710345099e13b8067050213d40ba913924aa0a7413383128503019c14094c906fa09dcaef82f3050244e492a829d04ce1d8c189c17122ce0694189834285030bcc2944267aa0e36920bac56f02ea05c4a839650844b15bc0b640f987ae1d8a049c3e900b5019e13b9255053a03e4a31913122ce06b413b9255053a03e4a3191670126577c179806702f6230c8de40f984ee577c04980f9044a019c1be82f30ec6343a07cc29d050249dc07c9282844b06b414e827726d254148b380f9844a099cac1409386fa09dcaef82f301f2024c1f187110afa1d8a1f1c29d24aa09dc0499463226206b48b341638db243da049c0f9012609dcac183f2812709dcaef9255053a1c8ca3191670126058c2319361034d058e2c1847c812709dc92a829d28c6459caef82f301260f8a07cc2772bbe11f414e82772bbe495413384430bda1b640b180930b0603e435683f382e2459a07cc2670e460d9407c41638886099c0b143eb83220caa1f4c3c720a10f8e0bd852887bf04740d2415582aa552a1eacbcb0a5a2f021e1c0930b110e9e20d95d887374a841d3923a8733015c3f482c682831d840f4837b08f611e4035810b02820e12152c637054909b629b85848283192c19c8141073209b4134825f2d8a0b040e791568733495c0d081c5038e19fc8ca8c9682830ce40a085db24ae23ac62a438f9b321d8427a84f30ad615bc0b6838f0a462ed426e82d92cf62e0c5ed924117990e3e1c7856f02da1cb4291892c871f15bc0b6855729762fa21c6ceaf0a410dee2c480590b0d0d8654a8f7a83c307a429c81e0856f15ac2b9809280b3016434683c306c2149c2ad855700b2148c2ae8093257e2e8415b436187860d8402c855d0aae15642ad85230a4e024c8b88f772a8a2d7a1b0c3c30a4e0164295853917062f0c3668bb52b9645c41d08b3886ab0fb41f59300869f006419c4347892e0f8a141c0e705050d0e34c8f4e8663368c96d40b98d8202e218dc71b1f1103de39080f6861b0e8c19840118aca0042180c3752065096e33284d0821f0ecc08740d18e5a0342055c2eb0155050e2a692b2815b096c056411582860452179c723235d08d6215823480bf18a402f405580aa21fa002c6a70009013e03f804e85d30d0c6b542e7869221ea172c7190be902a630780a8859f1bdc23642c3833a1d040d342b79896005461b42b581220b0c388423984721a6435082970e1508be194822e84f314bc597422f9fde0ca4787832d2061087e1aa936083c3024c2c1416383d653120a3c4410af248e206ac25701aa247a08fc4412669045e16a847d0026))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec64f88ab003e002402e8619267e096c0bf405d810610ec3b08755086a007c3908c9f02e619bc332831f068e01742bf827f0441017639084990a0a07dc08e853d0349002639093b50012017413a85110b25007e0098c9f0ec610ec45580850cca19ec381809b276a448c0048275003d026e390866f0cca19ec04d8083010a0dcc0bf87210cde19940bb831e82ff1c84041844d089e08842bf84990a2e142c1ef409b8a7a026c14f8275267e060c0c9805082ef004c139827d1bd905be71083a682bf53c447582831eed043e1b480af258903ee1f084990805034e2a28f3a815f0f644da80af09ee0b5431b864b264d02be1b486830eaa1b7431b86c10e1e0cac33b8195257502ae00995b0814b004caa2407785ea55f2036c74f04aa3fa4158900880bf004c20c4041802637b201fd5bf2a29007e1d982be802b065c0c4851e80270d8c009803f002a01dc0208a97003e28c4517805f05f223a451980ab144501060208015007e004c50b40418db6017c00a801300ee01045d880af00da121450589fb07422ee405240afaa7e004c03b89dd070e27ea020c05f015e2ddc4748015002654fc5148015002601041d089f4815f017c00a80af01a645c400980fb070e27ca07dc01313ad034e00a801301a60e8407d40d3802a004c06980fba072279c2fd89d481a700541d1953f086502be02f86db002a034c05780fb07460e8421940fb802640e450140af8db6034c009820f140502ae00980fb128e286a052c01300ee40e43408a4080bf00540098a20802b005402f8363071205da02fc01500be23a4a9f83891689017e00a81df0c8600fc5d78b770896119c14780a4802b0054a9f803f07122cba00ac01522e205fa00ac0af091a043c0558015207214bcb0988390eda214c44d83a122f62cd41e085cb05da18ac02f401584122cec0bf82090156043c057801f11d209c400a832702be16b41e0843882bf0054246815f07262ada0afc63108961c641658229156a2f8c62384fb03fa20e2055c389015501be1d99165047601bc0b780c3219d02ae057817f021e082438e815f01562cd20afc20f02be12145b9415f8596057a107c48d0e3a40e4297961307421db40558470821f02bc0bf8209003e083c1c4807716d2112c246803f08be043c27d92531669083e03b829a841335a40bf415f88ce18c422587190c8208a432e826f04e221ac8ad850102be4a8459d417f82fe54cc05781df02fe0b14318820907122cea104c01f04120a1c24696130eda226c41c880b0a5e40e410784852349083e2e586d9041d0a1e24696130eda226c297894722da2b72107c44b041e0e8c57b420f873a1ccc03b820f1d3211641d083ed05d9082624696130eda226c29786c10c7203ec961917b0eb62ffc5ef417f83be02bc246817f0a5e584c3b6889b050e08242fd8add22f603ec210428783be05fc057903900be0b9447480fb2a7e47ea02fc48d2c2620dc40d883910ae202c29787330d6e251c1f6805f25960a1c23088f70b9623c2172c3a315b905fe474817e858b0e2405d417f82fe0d8c5f3417f858a05fc00a83892a7e2dba0bfc2cb0ca6004c3a8805b216e19440bf42c5858a18e43a89118858b0e4c1c4953f14e1077e0ef83892a7e0d720efd53303bd0a6e1c48b4c83bf01dc1c48b30815f02bc1c48b18815f007c5bc839303be458414d80af14fd0a6e36d80d314e5077e00f807716f20e4c53b80af82e2077a00fc01f06c602ba0fec2ff0026119c32c863f0c8224041c98a4a804b137c2968024815f0a6c0fe88e9015e54fc16240af815e137c247852d0956004c2a88849108a21048ad918d10be284c20b85f72b810b16009807717fa0e248f18b2883fb007c5bb953f03fa0e2405d817683fb004c1b18a2c815f07f40578013007e1d6c3a88c35147e2e4c6178467175e48b492f881d0bee0a3e42095c083fb0d8c01f8b93051e07f4552428f815e00fc6178013147e43345d78bf3186a137c91683ed001e119c40e880b051e116a0fec03f002607f2057c013007e02bc1b181fd872628fa057c4ab05ca0dd40578013007e1d441c48a3e815f18e4009803f0e3a4b0c55286d70b4e07f443c80af05890b96a9f803f16c202ec58f401f85360b941ac8303082200fc5d784ab05f23db4245871711d20f042108aa116ba007c35d9171112e4a74580442191d20f045ef4411895623a41e082f9003e120c906430385361b3429884ab07421ce444a915b08c60a6c1ac803f070e0c0c4748aa086b30b9414d84ab05f21b0c31c803f11d20d645d7843f126d0d6625582f90d9a14c42458f6d0822463481c876d0742226cb428358882323a401f8421002623a401f838914750b96a9f82e5053614c438e8455082259b4973917b166a172c53680ab158d1046255803f112e225440d915b11d20be4176920d08211156172829b0d9a14c425583a10e7222548ad845508c7123c8c682f888ab1b3429883a10e72225c40d84ab007e115431a875b25860be42088a9e88ab0c0c366853107421ce444b881b095600fc61582f9082348b45d74303895600fc5d78f6d05f10b961c3829b05ca0c0ca9f803f175e0d66225967124a2191459a85cb166d0c0e25582f885db004c50d82ed16d5044e07991d902250b9625582f90916137c36685311eda0d6435d844b05ca0c0c25243598026) (ReplayFast.packedGroup 6 0x252caba8795065e46d47fb80bd1cc1018602f80ab067e3b3c7f68fcf1e1a018470e433f89be08c6596838b050507d60018541002606e40dd836906de09140a486110cf60fc491a41a582921864308860902e607d20a4c33f0292446c8cb80030dde0cfc0a485190e42060c01480070a2e08c41b8836f26d6112437c84290e0a0c9c1a584650afa5a640d28315032a4cfc02f80ab06c60db617c8b2c86c7137c3438a1b24be280a0d2c607034a49d43e3434b864e1c0c5a081e905890c9e00186ef067e052428c8721030600a400382310df20dc41b7936b085200b4382870300ae0c9c1a583a6864f15f4193414980061bbc0a4835d8a22091a0a4c5370a820b140dc81bb0e4205248c9433f80061bbc240835d067e15040dd81b92326004a1acc2f904dd0cfe00186ef090215d41ac86ef000612041ae833f29ed0d76390919700260526333814886b31c842c9847c867f1c0c00184910aea0cfc3aa818503ba066454d83690156017c1ac838b05f216ac185435980be0d64185826f05d24a121acc05f261a0e5c4e18a20815702ac4fd8397044102ae1c580aa867f15d48cb82c481f30dbc1224013802603e2161c01305850cf600996c6866f004cb0b433580265a52180c01306010c9e0098a36864b004c8c4430b80264bd2181c01307210bf600994e285f3004c97542f580261c4a176c01321190ba60098de285cb004c49642c580261d8a15fc01318750af60098ac88537004c581428f80262be2143c01316710a0e0098bc284fb004c543427180263092137c01316a9098e0098a6e84b7004c5af42578026302212ac0131559093e0098c3e847f004c622422980262b82110c01316cd085e0098b9a841f004c5ea420980262f82100c01316e907f60098be483ef004c5f441df80262eaa0e1c013149d05fe0098b7082f7004c5e64177802630da0b7c013157105ae0098a9882b3004c551414f802614a2092c013170504860098ba68227004c53e410780262842079c013147903860098a3481ab004c50f40a38026290a04dc01313fd02560098c2c80eb004c5ed407180262fb202ec013152101560098a2a80a7004c5a3404980262ed2004c0090092012c0358fbf1f7a153c7b440499dfa3bec2a78eec80133dbc7ec854f1fb5000e8cb80130df21bbc3908125000603e43b1817303d20682001c6f90006002424b8325003f004c090400980061c14aea801f0ce2199c1b680090ec21d5439086ef0df21c0c02482210afe0fec24c803300a60c7c28b850b0656015c07481a5016e29a410b823f074d014e001801f00921c84110857f093209ec01940498ce2199c390844f04fe0c7a013c40b2da1007e00f80030e0a05cc0048703151e009c0dd81b92325009e1b582452baa0a2c32589fd02dd007e00187052baa05cc37c87550ec200243818a8f16820dac1b686ef0656009c1318f75003e025406d809a804f1d8438295d50eaa0cac39086f90a0a15fc19f833722ad000e00487610eaa1c14381802700a601740bd8b41151e0dd464f807b00aa089c9b48381039a06ec325865309f2534c71080b703363064a748df70112261c588907d009201c403a80d5014638fc0018b5681ab3a7477c8eef0616289a051c987013a3bf477d8eed01463a6a03ace3d1dca453c7734071930e012c03880751e6a027479b40758096035404e8f3f00ea3a9206ac3cb1e8501d6025849f013a035479e407180963aec07a816b0f621ecc3bb832304ae3adc7dd8fbf093e044a024cebb20fa2c444c3804900e20384025807481c33aa479c8f571ea24ba47af407581ea05ac3d887af0f3246e43bb87b701c23acc03a8f6e81c3078c1be824f2042406c26f84ea80e3038477a4049930e01c402480e19dd63c947508f191e52028e07992f2809301247448e4f23963a32024d32307963d1a001c04b0092000c71a8e4525e63902041ce3f00e244249f040719cb23ce49918ef480d7095c9f04053993e48ec333861300ae053c08382270a0e014a02ec02702f61c0c0048a8f004e089c1c081bb044e01c4390806a804f327c00487210dde1be4381805d0106009c0518b41084e0f7412281bb04be455a051c721193e015c1ee402780f61c8401386670ce20b5423b4027804e01ec5a0809b8e420de405b408380f60024381864b010600a404d962b016d026e05180830c96017464f87610eaa1c84382809b247619c402b80e1029e0c7c083c50f0a2a145c19586c723e9026ea78864b001238849b882bf276a097c91b809a81c3327c03d833d0845028e64f87610eaa1c84377870501c219c402b84f1055e028c8ef920b2da20cac287850721c10386041802900ba192c03d80090e062d04a698e21016e4ed404d86ad0402070c0e7852081371d843aa87210dde1be4382857f0852081412f946b24ae0564195850d0339020e02e864b193e1c8417e857f092e03ec019831f0ce2030c8c782c100e64f1a02ec08304f60172041c0090e062a3c91d814f193e015c39086ef0df2041c30c860909e20ab40e8405d8e420bf42bf8497084900263b0800900ba01ec23f406b81fa067202ec0090cf61be403580e100ba18bc19b833505790176004806b01d60384073836d0cca19ec3b087550e421be4382832b003e0cfc17482bc803f12642869650801319ec3b087550e421bbc37c8703010a)) (q (ReplayFast.packedGroup 6 0x1b437686670ce20d7418f406d9d5e3d9ca51406b86420a940204051888a03fc0968320807b011401a9239086e11140cb888f032a051c0c4802309ba04340dc81b100a20b144558073055a0ac41c0806b0e42060c16781f30642081c01e849d06a208bc56e83312a2900f61a88b79007a08bc56b853115a100f61a8803d07763fc48398f1120b616bc569403da07a3d2c8278f0b207e386c7f4806d007a023407a83d30b5e1da2035c5f300f241b2028d239086e051c9118b792cd242c2022c035247211140cb888f032a051c9ab81890e0a0b7c7b380450372147479d4045a446011201ad239088a054c0cb888f032a051c01181dd006a01440dc808300d61c1417b922316f22ddc5d48b9913860482041c653058a020c02d406b80d60b148e8406b888a39e2028c02302a600d491c8445032e223c0ca814703120144047806b1682147407b406b858a01ac0499223180e2ea2047d239088a051c32982c51e390146447870505ee016c0288083877a334a028d22300a22e64071821e806b06240cb80990c920a440418035011e1d3201ac195013a0a7401a811902fa010201ac1b5013a065c4478195028e48e492c86d70c92026438f844526ae054c08e86c1257a02f418c8305006a48dc1948ade817b054c08e8099111e051c356831d0e0a014204ec64901321b5c0cb81890522020c447819524721c7c222935702a6087c04e81190ba6126c0188277017a06e40818604817b088c3f0965d036a06e49c09126813b1b5c38f846f023a1afc9d940798776412201ad06120a63c3c80690311fa241bc06c804b0276195c04e4023911e065c0ca802300f20a5c07e814905fe051c91c841d086e0abc16481ad036e06ec0d9839d0556069427c949f03063d9c19381f3040a08b405e900328be114c3c7878d236a1f743d78233027600d478188bd04b23d02119cf2326423c5a05ecdfd017a384471482331c4902f605e80cd0f1e2fc43ee8e03006a3802116c22d1bd637a46f88de5046712dc3e8422d98e639241168b791cf63a12116c4b71cda3a0473f8e5f02760964116420598e6421c1028e6f1bde392c7318e8702761d3c116c32d0459081671390031bfe2fc470241a58be638bc74890872005067e54b8393081d052603c802302920eb40204149852e054c0ca888f06120b6c07f82a5021722ac11940ff8882185c16782a081fb008c0dd94ba80f3008c0dd94bb02a6065c0118079037603de2f9814705ee023e382827680f3527c303860f264e48e2011c153032a065c0dd888f03ba0eb403c949f0306181c23e802d023a008c1dc82c524462ddc0558b79024a270c5c24079832a065c0dd81b3111e01e416287050e8602641da85dd0106421c13b8ad5055e099a041c3d517a501e60dd8079244a054c0ca8197111e4d5c0238441088a17cc911884f170101e608b93572ce501ae28d91372471014614e922300f2283a013cb2b166e2cb4597801193e22c62004c88f07d5000e386834d0e11000637c86ef00060024000810b00a21c140088541065603fc31781a703420bbc05a80a7004e0ce2008c0010006002408580510e421bbc38184810a0a0c5c07e82c3016a02cc19c80070bae0524162863705720aa414f40098002014400183690e421bbc37c80090eaa004424083f70c1601ac356850d2af61d0c86f8083062a0a540ce4083ac0643ea035c6ef0006002402880010eaa004424094f680230dbc1b88183034a4dac13a8215290243ec00881a3245245fa008c18f055e0fbcb2e40098216014400186ef0e0a002428c80f706550026001800102161bbc162872109020de2000c0510e42067c10285090a0a03f40ce8001002214f40094001840a15040288721033e081428280fd0e0a1be4377800306d200244c38509033a30642bf83650902042c381801305520ae4055800100bd0026390853f0c150006329864b16220bbc390831706de0da417f84f9127a0b040e690350a7e16b485592611d7641f4004806b00020f2c140406b9c7e020c26f8f7f00d63eb2000d07d1622023c11a93cb14ea1e6c00083cb064639a211ace370a9e38e2047d305011e1e3c53a83cb10963b0411a83608573199c3388602855318243088603151d081637c86ef00060da43908173019610a43058051040a30640e9420580061be437783690e4205cc06584290c160a2c02881d503a6067418a81f585720aec061820500d1067e08580510dde1be4382870303ea1d5407f82a902e6060c014851d033e1f1caa18b4081ff1c8407f831909220caa154c70500a2042c0fa87550a7e0caa0fac10b058a052637791728217014400183690e0a042c29b81490b0200a40fa94c702e6068a0fac0030e0a01441b4810b0a6e1be437787210292581c305948123060aec61841a583064dac10a933f21f6221c28e40698e4201a400341498a6e060a030c2fd0cb901460a48273034a052430c800302e6065c03080cb21f607ec13f805080c31be4377800306d21c840b983830c1606940cc819706de09140a485750c22077438287030a56150428281bb0372004c1b28317068a07d454782a92a720e9c1e8806105fe02ac02f832f09be0db2197c553108e206c19f834b065e3b546fc8ebf23f23b821a5cdfb1dfa3c548fc8f28867f0f94a3c84a3065e3c6c7808ee91e423ca46ea8e46865f) (q (ReplayFast.packedGroup 6 0x9a467f80731ece0a8409a86f300460244103804106d209a407480b1192243ec1cc86ad018647cc003409da2e24b7c91d4091808209a41b482e9013a0bb4048409d893a53847e8409183323244a17833320c5022638387050d0a03a4058864b2209019e38286f3200a003638280670d820bfc0db81e7037606cc0d6953301120244011870706720214220843d086e0da401c8c9115da00345dd809f1e660274124805b022e0054176830a813f0054104409d813a3b7c7558e3b019a2fc204ed637026e252c25b879b211e3a0c0b0907a801b3ffc74a8f311dc642d499690a5212e093409b800c8123019c0f381bb03660d3a044c1bb2449019e382806702b60ecc91d805a80cf079c164815b037606cc0448023003e0b2403383a9076206140ba946b033e3b8c7988fff1fc60a246a64089837606cc0ad81b700320d2457f82652a7e0104a67960e80f3455c0db961480db00544f48389057901a63b0904d00b60f347da81ef03e2092c4af406384f609fc0344047a8520a2c0a740458d7e01ac38685e3058900fe0a7814c80770b748d8402f890e428a00ad53f002900862f283f50c09005604e812301ba0e2c00a802f004200ec01f804516924a2c58c403f807e011c5d788b71631011e35990c7008e2d749c48b5b0c4e4bb49558b350d9e477c1208ac0808f0a8cb3e403f9762431c5ac403b80420054091838b166209e459d40218716037404e803b06e201b4017812300c600840f083690e06133c3588047133a2cdc93d8aba80430374091809d005e00ec00a806307160dc41b4806d00421c0c26786b1008e267401f95bf165900fe560927b16b9008601f854720e207a41bd83851f6a119429581cd038e073c010935b0e8d018e1b7822509e6018c0f580b52c160b4c14e406d8ec2057a027c40d0755011e5a48abd24f62d1201dc38b165607a401f803b133a1acc01f81e9005e005404e80dd07162c6431691c50076458c446888b110a1d8459a880b1036430c7d7804f218e14ac023404f96ba2d6c03c8180808f18b4359848d083d00fe0f4816c8077080c7da402f87760ef41df8015013a048c06e802f0076016c162803f029e3e0201fc637073a07940f3824b007e0da419c82730fc60a6414f8435015900fe0a7900680770274017811680731b642ef804f0e1100be1dd83bf002a027409180dd071607a40b684131f6a3e2c3b081e902da0e741b4870308e65454267899d074600fc7d98ac715ba2afc2e385392bea08f459a4015813a048c06e8015077a00bc01c9607007601b495e403b8a460e7429b81e900a100e601782c5022e016a018c447025100be3908031000226ac017403185aa016a00ac38b02462cec97786b3013a005439080dd0d820e2c58c862d22c62cd403986d90bb601ac21b918f048e0de2017c1af06f1005604e812301ba0e2c00a80bd0e421b04057837106d205cc1c1860b0266052c34f86d90de200bc1789547166a43dc20d847d23ee3fe484785af214d00561c5809d01ba0e541cb80bf015e0dbc1b88369002a05cc01886ad0d3e125c01c821501f601a405980c3294900e60fa8039249a011c16896a0807305cc27c803923ee148c0f4826c80733d647458167003a1ecc715879112ee132c7d4403182e613e4aa3847d23ee045c7938f5900b6059c1e587b11f521e640dd894b0a36065c76f401581ba048c04e838b017e02bc1b48721072a0e5c789803b011241ac09e803902320c4418a83190baa3f4c36c84cf20ee2cd43588431002a4f1c01883fd20ae16745b58add24f62dba00ac7210622175483b83151fa60464a408ff3042229642d78015018a41747ca833901ae10d48334039a0d604f41b487210d823b4c01c894b01e21e5c048830f062e18bc2ea86d920ee2cd487b84311fe616bc46a905d018a430419c9057086a2c648d0846920cd0246769836906e21b0487d8fd30d420bbc6a687091fe64f1c04f96a10525022636087070de6133c2649077062e3b4c7e9894b04a61e6c3e282130b3a435482b403b8096037404e838b015e0e541cb8491092e022418a80911fa6008c15387071632049c01d8f9520ae41dc52f813904a616740058b6b1686419c23583548113125c34f86ad09f243ec7698215129603c405380690f2a3d3404487ac81231a7c06e86c10e120da41b8838b0246027458c812728b21ac406c8f9514be024478483c316d22d9493d8ac281b30d340cb8195244502be36089ab035e02bc81b83c9078e3e5402d82390c5e444400a8023296502be4d581af015e05cc06c94f7019645341bb94b31d5e046c878844504c103660dd81171a1d02be4d581af0a4602ba05fc09d0246037405ec013058a00044d581af015f14dc05f409d87160e5c4f940938b1a0c6a047c6bf026a22ac1a285e3240a10f438583e724e60c5a041c52f0a62095a03ccfd5040e1e2a036c215019101ae38780010e110146390954702e61a5c34f849903aa11d46d88132800b052c888800502a2560a022c177022256041ca8176807b1afc2f188ae806b043c1624023804607c4878402383d2008c9ab8035007a192416f403d806a48e422281890046223c022803d00a2076c0a5912905d64c6495e812903f20b1433880af07890146022803524724d5c0a3888f0a8a065c115819503120b7c390844502a622ac028806b0216) (ReplayFast.packedGroup 6 0xe841cf8ae2813330447b04037805a043a017c1f7004b00bc01b86e1024a42e42a0820f050605ec0128048805f465c01b809904e21b8412b8335024a119c14d802f04b5026601b86e101320a0c296820e805f0e7c01740998452049405d8037073e01e401740378dc2026401b4137889605ea087d4892145021e0d78134807709cc07580d9053e086c93a808700761b6c1a4810f048604dc05781cf0392319a087c6c10286044407f8339021d06dea44807920cd049600a8124835354fc02941098d82086408441918e1a06e4387417f9f2204da0b1c0c103a5054eb458b3a821f1c3c0b18b8882030da4175955f021d01e603c820e81bb05dc1c640c9a4760ad200dc1c100363c7c2589090805b14dc0f4802c813b519c11b929a805b581c0e5802d0a46027439081732a8e07540e986970d3e0aec06480dd023a11bc2c081010b050376a4081c4819305cc29181a0813b1c84064852302e6551c34b86ad0d3e02740a9858101ba11d20a9c0c9005a0374099810182fe03f206ec00112dd02762c28583088211d41d981a9047622ca017c14f291200ba04dc09d049d02260f7813f0349019e40d84a280a305cc0a7404d809a012c782404f850a019a013c041038e35fc00a8005004e0c048338041038e0014180819120e1009e02081e908ca06dc6bf80050082071c1808d911f2a1b0452f83c9011240dc1b786f30c16054c0e84005838e1b04100809b057a190c174862505961b3c9d390431132171442095c108ca07a4002805b1f2a36441f1808901ba0f2481b86f311a213cc75e847503a100160f484650b8a080400981d9000a14dc013400583d2076413782e9057a01441d5804f04b613d4002812f0a6604041588f1083b314e40684027804e2cea0e3c015038e0762008c01104b507661d68286838f0e24083c01501a9038607089f1020d07160f481730a6e074c60c85230345070620096ad26a2006a0dec17d080e04f209cc6230d9e0e8c8a288970fb222644208643079604e432e9043085e11ac186948c815f58540574023804602ba034c069015d00f601e80ae80a3194c02840278ca6009a01dc03b015d023e04780ae821f043c057415f82be02ba0ddc409015d004e329801283730fa40574141828202ba0dbc653078506d621680ae835b0ffc05741ab85ee02ba0d2c2f3015d067e7ce80ae817f02fc0574199871e02ba0cacba1015d064e15080ae8323194c15b40b9817202ba0c5c6530679010e02180ae83131cb405741818ca617c20bfc6532c7105f67bb80ae82ef3d9c057417591b602ba0b7c967015d059e19d80ae82c314f4057415b85b202ba0a9c6532a39053648b80ae829358340574147868a02ba054c0a9015d042608480ae828716f4057413f849602ba039c073015d04f647580ae82774e2405741378fc602ba09ac379015d031e06380ae825b51a40574127a20a02ba091c9fd015d048645580ae823319240574113a3a602ba088d1df015d042e09a80ae820b178c05741038ca60b1207fc5db015d03f63b080ae81f719dc05740f98ce602ba07bc66d015d03d633480ae81e3192c05740eb8c6e02ba074c633015d038e2f580ae81bf17a405740dd8ca642da06cc2d5015d033e23d80ae819b0b5c05740c58d0a02ba061c171075d00260c48008817f0da418940bd889a0d1a01bcf87076e1d5c29d803681631ba48724031876600c48b48040815f00540fe406f8a7207a41d9806e815b05bc02e81592432044a053c15719fd02762e382be812308841d0823e80df0bac10681310dd24594037825f06ce076426d84d5018233fa044c089032241c2044c01d01123e541e4903701220bfc769813f20e2064c71180cf013a029c789894b0f2a1e5c8da87b703c6517c73b81c508f2002c98340a79f2a033c0e081bd20ea39dc0a19067088210ec835847920ae127c636409da0e2064c7118ed3003a02247ca83c9206e09a404e8f13038206f426190751cee03b40a19066813b02247ca90710326388c0678ed3027e0f2481b809105fe00744a587950f2e46d43db81e3013a517c73b409d838a037c0588478812305c400f4089831a41c200ec05b0122388c146808914be3e54003906b013a41d400e81b103563c4c7a684b1027a242c8d5820a813b388c0dc801d803a39da048ca5f1f2a06648384089820a40da03cc4670249008e33e843b2d19003609581d4800f07a400380eb0bba1c14003844101d6056c57f800b07b601e2003c00709de008c0ad800d0e0a001c277805701f2016c6d2808903320ef48384089853a019ea9f804080470dac1224007800e2de4033800d02b607749ab8b77013a2c6401180150b56077a011c015042d001e006815b26ae02743828067000e056c8789239087a0034048808926ae33fc37986ff00461c1c20282ff06d200e464880a7102e11d44ec8edf1e4e3b1c7fc40a78332062c7fe84c48123001c382800d02b64d5c91c843d0122027696f917106e502460448015074205fc110826f1eda014a044d05720e2419c0cc84571c45001e0ad800d0e0e1c143428089013a18dc03381dd000e2de458c8b7700820da404880a70716077a053cb77074a4a14055409195ae16ac5684007802a056c00687070e0a1a14044809d0c6e019c185815b001a1c1c382868501d202c40448601013a18dc37f843d2bca)))) (q (q (ReplayFast.packedGroup 6 0xfe002810b00821b040a780511862032c25f86f10639009e00280f1025a2a0c05f80430081006e0028019000605248db801a8033013c0b980190706089c00f4019800a59bc0b9801701ba001c878813f02a230c40ea8157004d001e00c8003000a07940f3813f000e05dc00dd4f7029d006600c800503ca079c09f8007000606342dd803f06fe11fc21a90ef003604a400f401b800a07940f3813f000e000c0cb85bb0032063401f837f029e53dc30c81ad01ea11fc21a90ef00e602140648c91037a0b1c0d8801b06d900660018005003207940f3813f000e06340d6814e8033004c00281e503ce04fc003804f29ee181c3078003015205dc0118435238606cc00c818d044e065c01780d90096054c00d82f88097006c0258f30809f053c001404d80321a440ba91f4807f1a64350816680070014085802f0006013489d804f248e11fc0f380ed20f2069c01f8d0f0e0e582c0af83f9028e0f5a027c013000a037c21a8441236e43bc069404d8026000c002802f2d8607940f381ab027e001c02690b10e2217cc02b86db016202e464f404d805e5b0c00281e503ce06ac001804d019a0d22026c01301a5001e7578007236d000e002802f02e605a49a9851d0d2e1a7c303860f0006049cb61816f02ee09ac1224003805e59bc001907880973b8c8459328804f06740a280db004e04f201cc123166900de2449689249617144459227253500be00a820e804f57c40be4025802e1c2a00ec1311b8a04140808e568027001400940178e0a002e00b800502ba1c1c00e81210016064c0628269004a066487890ff19fe01cc0138005002e1c1c00580c5004a06640a78005033243fc08586ff0de6001c383819d082a13241b485050c164382013c14f024a066ca70802707360e02013c0bd04d2007c1b48c91059a02cc02f8303013e0fb47fa4025800a1c1c00580c504d20074090810b0dfe1bcc00b815d000e049491180e5060e538467f81a1082a0da430590a3216642247da8fe11e5e229406b825080170074002810b0dfe1bcc0ae80070e0e110408f800b09ee016c2a380c706d60dbc12f8265216642247da860b08de009200bc00502ba001c383801d002e110408f800b09ee016c2a380c706d60dbc12f8265216642247da921502aa00960268ebb08563a8ca7c4017803a001400980170332014200ec6f3000a057421e84f7011e56a200bc0050e0e031413486ff0de60574092922301ca025c05992a3031e0d0467f953f01a602f4166801e80270ee408c401183e20222006c0df09e60692002c0272a7e007400b8025002a00e4002825504c605ac01683a1006e0562002c0390026001400b810f002a00440068013004a040c02d8117000900361d0802d005e095c09286cd228a226442988970c46410c2e284cf001a4b6c0498207257a0a6a017c3a1005a0b940174011844209bc0168010807300541438015003a09f401c81e9002e0604068800508ca0fcc36d80150c86004c032806110d2430ca8c8cf7045100e600b83a1002a043c00e803904e20bd40174039805a1244b5782550db6091a00ec005007244e400a801c807300e400a953f070e0af201cc6430026005c087951907460d7c1718897113a46fc3ea876f009607b41e78139024900de29980ac805f1a040924027aa7e00540174013aa7e004c00f401d870e0a1a009c0152a6600bc00988972a3208a400a8025059254cc00b83b3004e040c048801c804f0054a99802f0026225c321802d004e01bc36682e50e69004e00995330592005c0128015006e040c04883b3003900de164801303d20ecc1b4812e804f00b4a99810f002a01bc12b826f05ca04941d0868080271fe400282c9002a57bc03a8015000a0b2409295ef0d82005c012810f07da43ac96d85c50cae081c14e80a1016a004c0f489770206026c0138342802754cc00a8005005e57bc17e81250d82005c01280130206026c687802780720ce2009c02d026e117440390c32a3208a2006c2bf005a0252002c025021e0054013818b020600b40f4800d03b200dc002838922e20094087802703160054081802d03d200340ec8078800b00940138103002a0e240029533037100160028040801b00940138103005a043c0c58643002600542328565020e570443490c32a320034027829b23460a3a027c015004a043c0c58643020600b423295c110d2430c1c4917104b6468c137400d88ca190cae08869218654641c4800d075a0ecc15e400d83d257d412e82bd02e254cc00681d7023a553a01bc0e101e5009e01b804f06ea010403d8375002e02ac1ba83f3004d01ee1ba810f002a028c03d802d002a0292051c017015501ee037838901c1013e00a8017004a043c027804104420014016806f00f3096c13789f10249013ea999171075a1fbc0a182e1009e1aec05189e9005a546436783a31b1a03ca01bc015004a070c01b82012a66013a01bc01506ea00ba00bc01501860dd4017810f0186005c00a83a102f640e4092401781860e8401285470206005400b81c7036d005e00a810f018605cc1d080250a8e040c0928079291206dc01b8f6d05065abc29f81170766016c00b933f19de2a0c132838300f60d22061c0152a7e0a1a012c015018600920dcc27d072603520d7c2e503ed050ea9f826280bb0174a9f838700a5043e00a80488177) (ReplayFast.packedGroup 5 0x1374007c00f00ea00845ec400b803a002c00180350d3e0004014911300ee4d0c0d981bf034500a6a89801d800600d4000801d2579008e00280e326ae376200ed69f04464d5c94d400b800a000c01a869f0d5a000439081611faa002c889934306ae06cc00e81cd0305007634f86ad005e00a405b90f1242642a2004c005003a000c09083e5027604140848001003600bc01186a10d3e00244d59111006604340bc81870a560054036802b25ce137c0338896804b006c017853105da2cb45df806f00431acc26c4009800a051c10e80e900420914002802f00461a7c00181210db21134376801d07ca04ec000801b004a043400485210a56005401584df0946289440c839d21861872015d2af06b1009601180030d4200048884023800a000c09d812100020114878843d111e48e49398247054e00ac05b82c329ed00760028003024200043908599007a125c153400b83364442001c0150016000c00e817b005e017401f827d0bf608a200ed17106490066a9f800680170014005801d2a6600ec013400b8032000ea9f8005000614fc005804100460094021817d2b3a04f2012c0050dba1afc08280250329008e00580410046000a005c00300164afc018400b800a000c29f800b21e2011c6e2813f02364b12023c0030063008c013c28707120352011c00501d603c40be80d9027a05fc2219247022607fc6c7401b802a00fa00cc04f0005001e17480610095000e002802f0006001c00c8a8300461b6c02681310256009c0ad847f003601f406080ff033e06fc0a788812751009e36d807f010a49341734023aa7e00bc00380191506008c02f8173004e00c4073816302960672018c02f0032001c011806500be009c0378479000a000c0b98a83008e44ec02b95f108fe04f48db87110036327c0bc90e12a860bfc0a5813301de072404c82fb011a05943d887b30f321e44a2f8e7d1d1e045471d402782e600bc0038019150600141d981d7018257c409e8030804700bc00380191506000c002810b004e0364066802308a20bec02883b300f10146017800700323a5454180030116517c3c6913b0f5e053c02884f9186204cc077816518223d72011c019005e001c5418005004e1bec07c80f100060acc0dd8479004601e402890e10296422c02d4079805e2a0c00280bf00a20d6a009c013035d01be00980ba80cb004c0a940458026011201ac01300690026009800880c3004c180405f802617ca02dc0132a29015e0098bba809f004c2a2404b8026080201fc01303ed009e001802f000e006454180050036037c92380f701fe03c4096913b2be203040138893007e0534b4f827b015d)) (q (ReplayFast.packedGroup 4 0xbc0bd82290092461c35b838901aa04ec03a4001802a0494000801b005e000c12b807120720e84a9f826e80070494000801b005e000c5d78a63074206a2001c01b000200bc041812502f6001400d86cd005e298c8aa83a100321914a9f80388003005400492af0012001c0018001000a1c84029838900aa26ac0434007800e0026a9f801e800f4abc00280030e42002c00486c10002001c03986d901fe091c011806b21e2029c09a873e800f1c84005859900120494360801b0e2e2bd400e86b70c520fb40038207001e0c14170802100d61374347848b04610086002800300360494390800b0b321adc31483ed000e081c00085c501f6167ca818026801f000c000938a800f0d4c2d1800723ca0cda005c00f000a002c0049459092e1a7c0928003000218641ae84810a2e4a8404e8073004a5a0c00e400f80120074002800f0a0a08ac092800300021c8435b83ed006e04d4013400f800a002c0049459024a000c0008185001e0084039801d004a1adc1f68037000e4152010c4970006000404e401d802a01d2007c005092e1a7c356848900120494360800300021c8400d839d00c602740c8831d00e61374103800e80170014001869f00461ab42448009024a1b040008721003600d4005831d0902081c889822303f604449a18191073a) (q (ReplayFast.packedGroup 2 0x1a2003c0050002069400380cf027d001e0008005002206d2001c00109ea001400081ef010203f40c481b502820694004802d24d2016400180068013000400281b5028206949348068800f004c8ff4003800a000400681eb02d90006a9f8015003e000436d83f70006000467b801e8007007c14380050036) (ReplayFast.packedGroup 0 0x28001031200040028003001a001c00b819902b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34426 : (runProg 6 (evenMask 217) (s34426,get4 s34426 0) p34426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h30 h32 h39 h46 h64 h78 h79 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34426 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7632 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z5114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5788 u106 106),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6766,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3866,Z7805,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R Z5365 u39 39) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6042,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2908,Z7020,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4311,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1289 30),Z5484,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2320 u46 46),Z6306,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3095 124),Z7222,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4576 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1497 u94 94),(R (R (R Z5659 u39 39) u102 102) u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2502,Z6578,Z2502,Z2502⟩,⟨Z3373,(R Z7430 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z7680,(R u65 Z25 65)⟩,⟨Z911,(R (R Z5147 u39 39) u103 103),Z911,Z911⟩,⟨(R u4 Z1825 4),Z5817,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z6853,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,Z3914,(R Z7837 u46 46),Z228⟩,⟨Z1125,Z5393,Z1125,Z1125⟩,⟨(R Z2157 u46 46),Z6110,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z7051,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4384 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1338,(R Z5525 u102 102),Z1338,Z1338⟩,⟨Z2347,Z6370,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7278,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4651,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1557 32),(R Z5696 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,(R Z6626 u64 64),Z2582,Z2582⟩,⟨Z3422,(R Z7473 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7719 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z961 87),Z5174,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1862 68),Z5846,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),Z6909,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4172,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1178 87),Z5423,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7116,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4480 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,(R Z5544 u106 106),Z1375,Z1375⟩,⟨(R u79 Z2443 79),Z6426,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3245,Z7330,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z744 79),Z4704,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1611 32),(R (R Z5721 u39 39) u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2663,(R Z6672 u64 64),Z2663,Z2663⟩,⟨Z3489,(R Z7508 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R Z7783 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z5329 u39 39) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),Z5986,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2890,Z6966,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z367 68),Z4280,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R (R Z5462 u39 39) u103 103),Z1235,Z1235⟩,⟨Z2246,Z6238,Z2246,Z2246⟩,⟨(R u121 Z3037 121),Z7165,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,(R (R Z4524 u39 39) u103 103),Z619,Z619⟩,⟨Z1396,Z5565,Z1396,Z1396⟩,⟨Z2486,(R Z6489 u64 64),Z2486,Z2486⟩,⟨(R u124 Z3307 124),(R Z7391 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u32 Z778 32),Z5086,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1703 65),(R (R Z5745 u39 39) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2701 124),(R Z6710 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3586,(R (R Z7563 u46 46) u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7640,(R u1 Z12 1)⟩,⟨Z882,(R Z5130 u102 102),Z882,Z882⟩,⟨(R Z1790 u39 39),Z5794,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2741 117),Z6787,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z3875,(R (R Z7814 u46 46) u64 64),Z175⟩,⟨(R u30 Z1087 30),(R (R Z5372 u39 39) u103 103),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7025,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4324 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z5493,Z1302,Z1302⟩,⟨Z2325,Z6326,Z2325,Z2325⟩,⟨(R u124 Z3099 124),(R Z7244 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4588 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5675 u102 102),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2506,Z6590,Z2506,Z2506⟩,⟨Z3380,Z7439,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R Z7686 u64 64),(R u65 Z29 65)⟩,⟨Z916,(R Z5153 u106 106),Z916,Z916⟩,⟨(R u4 Z1833 4),Z5823,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z6872,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,Z4134,(R Z7843 u46 46),Z251⟩,⟨(R u87 Z1156 87),Z5398,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2162 u46 46),Z6126,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2942 121),Z7066,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4398,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1346,(R Z5531 u102 102),Z1346,Z1346⟩,⟨(R (R Z2395 u102 102) u106 106),Z6382,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3205,Z7285,Z3205,Z3205⟩⟩,⟨⟨(R u79 Z732 79),Z4668,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1591 79),(R Z5704 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2608,(R Z6638 u46 46),Z2608,Z2608⟩,⟨Z3428,(R Z7478 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R Z7727 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z5182,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u117 Z2834 117),(R Z6913 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4186,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨Z2999,Z7123,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4498 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,(R Z5550 u106 106),Z1381,Z1381⟩,⟨Z2459,Z6442,Z2459,Z2459⟩,⟨Z3259,(R Z7342 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z5726 u39 39) u103 103),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2672,Z6682,Z2672,Z2672⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R Z7787 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z5333,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2045,Z6002,Z2045,Z2045⟩,⟨Z2895,Z6980,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5467 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),Z6258,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3041 121),Z7183,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4532 u39 39) u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u124 Z1424 124),Z5571,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2490,Z6498,Z2490,Z2490⟩,⟨Z3325,Z7399,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5091 u39 39) u103 103),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1720,(R (R Z5752 u39 39) u103 103),Z1720,Z1720⟩,⟨(R u124 Z2709 124),Z6718,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7661,(R u1 Z16 1)⟩,⟨Z889,(R Z5136 u102 102),Z889,Z889⟩,⟨Z1805,Z5800,Z1805,Z1805⟩,⟨(R u117 Z2745 117),Z6812,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3880,(R Z7826 u64 64),(R u1 Z187 1)⟩,⟨Z1103,(R Z5380 u106 106),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6080,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R Z7031 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4346,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨Z2332,Z6338,Z2332,Z2332⟩,⟨(R u124 Z3103 124),Z7262,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4620,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u30 Z1509 30),(R Z5681 u102 102),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R Z7701 u46 46),(R u65 Z33 65)⟩,⟨(R Z940 u23 23),Z5158,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1838 4),Z5830,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z257,(R (R Z4148 u39 39) u103 103),(R (R Z7850 u46 46) u64 64),Z257⟩,⟨(R u87 Z1161 87),Z5406,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2196,Z6142,Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z7078 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4408,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1363,(R (R Z5535 u39 39) u103 103),Z1363,Z1363⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨(R Z3209 u94 94),(R Z7291 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 Z736 79),Z4674,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1595 79),(R (R (R Z5710 u39 39) u103 103) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,(R Z6652 u64 64),Z2634,Z2634⟩,⟨Z3445,(R Z7483 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R Z7731 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5315 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5954,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6931 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4260,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1209 87),(R Z5447 u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2236,Z6210,Z2236,Z2236⟩,⟨(R u57 Z3013 57),(R Z7141 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4510 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1388,Z5554,Z1388,Z1388⟩,⟨(R (R Z2475 u46 46) u64 64),Z6458,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u124 Z3291 124),Z7375,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,(R (R Z5732 u39 39) u103 103),Z1659,Z1659⟩,⟨(R Z2690 u60 60),(R Z6692 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3506,(R Z7535 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R (R Z7793 u46 46) u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z5339,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2052 u39 39),(R Z6014 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2900,(R Z6991 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z389 1),Z4295,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5474,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2278 124),Z6274,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3087 124),Z7197,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4540 u39 39) u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u124 Z1436 124),Z5582,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2494,Z6514,Z2494,Z2494⟩,⟨Z3341,(R Z7410 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),(R Z5103 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1735,(R Z5766 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z6729,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7674 u46 46),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5141 u39 39) u103 103),Z899,Z899⟩,⟨(R Z1816 u103 103),Z5809,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2751 117),(R Z6835 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R Z7833 u46 46),(R u65 Z207 65)⟩,⟨Z1118,Z5388,Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z6098 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7038,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4374 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1330,(R (R (R Z5521 u39 39) u102 102) u103 103),Z1330,Z1330⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7270,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4636,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u30 Z1518 30),(R Z5689 u102 102),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z7464 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,Z7706,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z950 87),Z5165,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1854 68),Z5839,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z6896,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4160,Z281,Z281⟩,⟨(R u87 Z1169 87),Z5417,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2208,Z6158,Z2208,Z2208⟩,⟨(R u57 Z2955 57),Z7084,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4419,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,(R (R Z5540 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u79 Z2434 79),Z6406,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3234 u64 64),Z7305,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4690,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5717 u39 39) u103 103),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2658,Z6662,Z2658,Z2658⟩,⟨Z3471,(R Z7488 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3794,(R Z7778 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z5322,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),Z5970,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2880 u64 64),Z6944,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4272 u39 39) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1218 87),(R (R Z5456 u39 39) u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2240,Z6222,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7151 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4516 u39 39) u103 103) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z5559,Z1392,Z1392⟩,⟨Z2482,Z6474,Z2482,Z2482⟩,⟨Z3298,(R Z7387 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u79 Z756 79),(R Z5078 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u65 Z1692 65),(R (R Z5738 u39 39) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R (R Z6700 u46 46) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3575,Z7555,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,Z7801,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R Z5357 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2073,(R Z6026 u64 64),Z2073,Z2073⟩,⟨Z2904,Z7010,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),Z4300,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5479,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6290 u64 64),Z2295,Z2295⟩,⟨(R u124 Z3091 124),Z7207,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4552 u39 39) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u30 Z1453 30),(R (R (R Z5654 u39 39) u102 102) u103 103),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2498,(R Z6530 u64 64),Z2498,Z2498⟩,⟨Z3355,Z7425,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z5107,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),(R Z5778 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2729 53),Z6743,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R Z7622 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7634,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5127 u39 39) u102 102) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u39 39),Z5789,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),Z6768,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3868,Z7806,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R Z5366 u39 39) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6046,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2909,(R Z7021 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z427 65),Z4312,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1294 30),Z5486,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2321,Z6314,Z2321,Z2321⟩,⟨(R u124 Z3096 124),(R Z7223 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4582 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1498 u94 94),(R (R (R Z5661 u39 39) u102 102) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2503,Z6580,Z2503,Z2503⟩,⟨Z3375,(R Z7433 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7681 u64 64),(R u65 Z26 65)⟩,⟨Z913,(R Z5148 u106 106),Z913,Z913⟩,⟨(R u4 Z1827 4),Z5819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z6855 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z244,(R Z3935 u106 106),(R (R Z7839 u46 46) u64 64),Z244⟩,⟨(R Z1126 u94 94),Z5395,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2158 u46 46),Z6114,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7052 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4386,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1339 u94 94),(R Z5526 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2378 78),Z6372,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4652,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1560 32),(R Z5697 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2585,(R Z6628 u64 64),Z2585,Z2585⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z7720,(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,Z5176,Z967,Z967⟩,⟨(R u68 Z1863 68),Z5849,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2808 53),Z6910,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4174,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1179 87),Z5424,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z7117 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4488 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1376,(R Z5545 u106 106),Z1376,Z1376⟩,⟨(R u79 Z2446 79),Z6430,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3246,Z7335,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1612 32),(R (R Z5723 u39 39) u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,(R Z6674 u46 46),Z2665,Z2665⟩,⟨Z3491,Z7510,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,Z7784,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z5330 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),Z5994,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2892,Z6968,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),Z4284,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R (R Z5463 u39 39) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,Z6242,Z2249,Z2249⟩,⟨(R u121 Z3038 121),(R Z7171 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4526 u39 39) u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),Z5566,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2487,(R Z6490 u64 64),Z2487,Z2487⟩,⟨(R Z3314 u96 96),(R Z7392 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5087,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1706,(R (R Z5746 u39 39) u103 103),Z1706,Z1706⟩,⟨(R u124 Z2703 124),(R Z6712 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3595,(R Z7565 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7642 u64 64),(R u1 Z13 1)⟩,⟨Z885,(R Z5131 u102 102),Z885,Z885⟩,⟨Z1793,Z5795,Z1793,Z1793⟩,⟨(R u117 Z2742 117),(R Z6792 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,(R Z7816 u64 64),(R u1 Z176 1)⟩,⟨Z1088,(R Z5373 u106 106),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),(R Z7026 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,(R (R Z4326 u39 39) u103 103),Z436,Z436⟩,⟨(R u30 Z1305 30),Z5494,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2326,Z6330,Z2326,Z2326⟩,⟨(R u124 Z3100 124),Z7245,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4600,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5678 u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2507,Z6594,Z2507,Z2507⟩,⟨Z3382,(R Z7440 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R Z7687 u64 64),(R u65 Z30 65)⟩,⟨Z917,(R Z5155 u106 106),Z917,Z917⟩,⟨(R u4 Z1834 4),Z5824,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R Z6873 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4136,(R (R Z7845 u46 46) u64 64),(R Z253 u14 14)⟩,⟨(R u87 Z1157 87),Z5399,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z7067 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4400,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1347,(R (R (R Z5532 u39 39) u103 103) u106 106),Z1347,Z1347⟩,⟨Z2401,(R Z6386 u46 46),Z2401,Z2401⟩,⟨(R Z3206 u94 94),(R Z7286 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u79 Z733 79),Z4670,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1592,(R Z5707 u102 102),Z1592,Z1592⟩,⟨Z2611,Z6642,Z2611,Z2611⟩,⟨Z3430,(R Z7479 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R Z7728 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z5186,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5862,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6914,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4188,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),(R (R (R Z5443 u39 39) u102 102) u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R Z7124 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4506 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5551,Z1384,Z1384⟩,⟨Z2461,(R Z6446 u64 64),Z2461,Z2461⟩,⟨Z3260,Z7350,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z749 79),Z4720,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5728 u39 39) u103 103),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩,⟨Z3500,(R Z7518 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R Z7790 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z5334,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2046,Z6006,Z2046,Z2046⟩,⟨Z2896,(R Z6981 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1265 121),(R Z5468 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2268 u60 60),Z6262,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3083 124),Z7186,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4534 u39 39) u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u124 Z1429 124),Z5573,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2491,Z6502,Z2491,Z2491⟩,⟨Z3331,Z7405,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z791 79),Z5095,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1723,(R Z5755 u106 106),Z1723,Z1723⟩,⟨(R u124 Z2710 124),Z6724,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3614,Z7599,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7662,(R u1 Z17 1)⟩,⟨Z890,(R Z5137 u102 102),Z890,Z890⟩,⟨(R Z1813 u103 103),Z5801,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),Z6824,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3881,(R Z7827 u46 46),(R u1 Z192 1)⟩,⟨Z1105,(R Z5381 u106 106),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4350,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,Z5502,Z1322,Z1322⟩,⟨Z2334,Z6342,Z2334,Z2334⟩,⟨(R u124 Z3104 124),(R Z7264 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4626,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5686 u102 102),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6602,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z7457 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7702,(R u65 Z34 65)⟩,⟨Z941,Z5161,Z941,Z941⟩,⟨(R u68 Z1848 68),Z5831,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),(R Z6882 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4150 u106 106),(R (R Z7851 u46 46) u64 64),(R u78 Z262 78)⟩,⟨(R u87 Z1163 87),Z5407,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z7080,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z543,Z4414,Z543,Z543⟩,⟨Z1364,(R (R Z5536 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2413,(R Z6398 u64 64),Z2413,Z2413⟩,⟨Z3211,(R Z7292 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z737 79),Z4676,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2635,Z6654,Z2635,Z2635⟩,⟨Z3446,(R Z7484 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R Z7772 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5317 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),(R Z4266 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1211 87),(R Z5449 u102 102),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R Z7144 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4511 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1389,Z5555,Z1389,Z1389⟩,⟨(R (R Z2477 u46 46) u64 64),Z6462,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3293,Z7377,Z3293,Z3293⟩⟩,⟨⟨(R u79 Z753 79),Z5074,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u1 Z1663 1),(R (R Z5734 u39 39) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u60 60),(R Z6694 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3550,(R Z7538 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,Z7794,(R u68 Z164 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2053 u39 39),(R Z6016 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2901,Z7003,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),Z4296,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5475,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2285 124),(R Z6278 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3088 124),(R Z7198 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4546 u39 39) u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1441 u96 96),Z5583,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2495,(R Z6518 u46 46),Z2495,Z2495⟩,⟨Z3351,Z7417,Z3351,Z3351⟩⟩,⟨⟨Z811,(R (R Z5104 u39 39) u103 103),Z811,Z811⟩,⟨Z1736,(R Z5767 u106 106),Z1736,Z1736⟩,⟨(R u53 Z2725 53),(R Z6730 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3629,(R Z7604 u64 64),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7676,(R u65 Z22 65)⟩,⟨Z901,(R (R Z5142 u39 39) u103 103),Z901,Z901⟩,⟨(R Z1817 u103 103),Z5810,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),Z6836,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,Z7834,(R u65 Z208 65)⟩,⟨Z1121,Z5389,Z1121,Z1121⟩,⟨(R Z2131 u106 106),(R Z6100 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z7039,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4378 u39 39) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1335 u94 94),(R (R Z5522 u102 102) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2344,Z6354,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7273,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4644,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u30 (R Z1525 u14 14) 30),(R Z5691 u102 102),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2560,(R Z6616 u46 46),Z2560,Z2560⟩,⟨Z3417,(R Z7467 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R Z7708 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z954 87),Z5168,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1857 68),Z5841,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2786 117),(R Z6900 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4162,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u87 Z1172 87),(R (R Z5420 u39 39) u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2210,Z6162,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z7087,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,(R (R Z5541 u39 39) u103 103),Z1372,Z1372⟩,⟨(R u79 Z2437 79),Z6414,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3235 u64 64),(R Z7306 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4692,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5718 u39 39) u103 103),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2659,Z6664,Z2659,Z2659⟩,⟨Z3472,Z7504,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3795,Z7779,(R u4 Z145 4)⟩,⟨(R u68 Z999 68),Z5323,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1946 u46 46),Z5974,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6945 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4274 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,(R (R Z5457 u39 39) u103 103),Z1221,Z1221⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7159 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4518 u39 39) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,Z5560,Z1393,Z1393⟩,⟨Z2483,(R Z6478 u46 46),Z2483,Z2483⟩,⟨(R u124 Z3301 124),(R Z7388 u46 46),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z757 79),Z5080,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1694 65),(R (R Z5741 u39 39) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2697 124),Z6702,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3581,Z7559,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R Z7802 u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5359 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2076,(R Z6028 u64 64),Z2076,Z2076⟩,⟨Z2905,(R Z7012 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5481,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u46 46),Z6294,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3092 124),Z7209,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4556 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,(R (R (R Z5655 u39 39) u102 102) u103 103),Z1473,Z1473⟩,⟨Z2499,(R Z6532 u64 64),Z2499,Z2499⟩,⟨Z3357,Z7426,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z5108,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z5779 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),Z6759,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,(R Z7627 u46 46),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,Z7637,(R u1 Z10 1)⟩,⟨Z859,(R (R Z5128 u102 102) u106 106),Z859,Z859⟩,⟨(R Z1788 u39 39),Z5790,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),Z6776,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3873,Z7810,(R u68 Z173 68)⟩,⟨Z1076,(R (R Z5369 u39 39) u103 103),Z1076,Z1076⟩,⟨(R Z2081 u103 103),Z6050,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2910,(R Z7023 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z428 65),Z4314,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1299 30),Z5487,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2322,Z6318,Z2322,Z2322⟩,⟨(R u124 Z3097 124),(R Z7226 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4584 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1499,(R (R (R Z5662 u39 39) u102 102) u103 103),Z1499,Z1499⟩,⟨Z2504,Z6582,Z2504,Z2504⟩,⟨Z3376,Z7435,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7682 u46 46),(R u65 Z27 65)⟩,⟨Z914,(R Z5149 u106 106),Z914,Z914⟩,⟨(R u4 Z1828 4),Z5821,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),Z6863,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4126,(R Z7841 u64 64),(R Z249 u14 14)⟩,⟨(R Z1127 u94 94),Z5396,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),Z6118,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2940 121),Z7054,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,Z4390,Z517,Z517⟩,⟨(R Z1340 u94 94),(R Z5528 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u78 Z2384 78),Z6374,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3158,Z7281,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4656,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1566,(R Z5701 u102 102),Z1566,Z1566⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3425,(R Z7475 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R Z7722 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5177,Z970,Z970⟩,⟨(R u68 Z1864 68),Z5852,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),Z6911,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u87 Z1180 87),Z5425,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7120,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4490 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,(R Z5547 u106 106),Z1377,Z1377⟩,⟨(R Z2448 u103 103),(R Z6434 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3247,Z7338,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1614 32),(R (R Z5724 u39 39) u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,(R Z6676 u46 46),Z2666,Z2666⟩,⟨Z3493,(R Z7511 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,Z7785,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2893,(R Z6970 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5464 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,Z6246,Z2264,Z2264⟩,⟨(R u121 Z3039 121),Z7174,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4528 u39 39) u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1418 u60 60),Z5568,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2488,(R Z6491 u64 64),Z2488,Z2488⟩,⟨Z3319,(R (R Z7394 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5088,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1712,(R (R Z5748 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u124 Z2706 124),Z6714,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3596,(R Z7577 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7656 u46 46),(R u1 Z14 1)⟩,⟨Z887,(R Z5133 u102 102),Z887,Z887⟩,⟨Z1794,Z5796,Z1794,Z1794⟩,⟨(R u117 Z2743 117),Z6801,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3877,(R Z7817 u64 64),(R u1 Z180 1)⟩,⟨(R u30 Z1090 30),(R Z5375 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),Z7029,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R (R Z4328 u39 39) u103 103),Z440,Z440⟩,⟨Z1312,Z5495,Z1312,Z1312⟩,⟨Z2328,(R Z6334 u46 46),Z2328,Z2328⟩,⟨(R u124 Z3101 124),Z7260,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4607,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u30 Z1505 30),(R Z5679 u102 102),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6597 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7443 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7699,(R u65 Z31 65)⟩,⟨Z926,(R Z5156 u106 106),Z926,Z926⟩,⟨(R u4 Z1836 4),Z5826,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R Z6877 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4142 u102 102),(R Z7847 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1158 87),Z5401,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2194,Z6138,Z2194,Z2194⟩,⟨(R u121 Z2944 121),Z7076,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4404,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1349,(R (R Z5533 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2402,(R Z6388 u46 46),Z2402,Z2402⟩,⟨(R Z3207 u94 94),(R Z7287 u46 46),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 Z734 79),Z4671,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R (R Z5708 u39 39) u103 103) u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2613,Z6646,Z2613,Z2613⟩,⟨Z3441,Z7481,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R (R Z7729 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z5189,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4254,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),(R (R Z5444 u102 102) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2234,Z6202,Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7139,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4508 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,Z5552,Z1386,Z1386⟩,⟨Z2463,(R Z6448 u64 64),Z2463,Z2463⟩,⟨Z3261,(R Z7369 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z750 79),Z4730,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1623 32),(R (R Z5730 u39 39) u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2679,(R Z6688 u64 64),Z2679,Z2679⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R Z7791 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z5336,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2047,Z6008,Z2047,Z2047⟩,⟨Z2897,Z6985,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z379 68),Z4292,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z5472 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2274 124),Z6270,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3084 124),Z7188,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4536 u39 39) u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u124 Z1430 124),Z5575,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2492,Z6506,Z2492,Z2492⟩,⟨Z3337,(R Z7407 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z793 79),Z5098,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1729,(R Z5759 u106 106),Z1729,Z1729⟩,⟨Z2715,Z6725,Z2715,Z2715⟩,⟨Z3617,Z7600,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z7666 u64 64),(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z5138 u39 39) u103 103) u106 106),Z895,Z895⟩,⟨(R Z1814 u103 103),Z5802,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z6826,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R (R Z7829 u46 46) u64 64),(R u65 Z202 65)⟩,⟨Z1108,Z5382,Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z6086 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R Z7035 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,Z4352,Z464,Z464⟩,⟨Z1328,Z5505,Z1328,Z1328⟩,⟨Z2336,(R Z6346 u64 64),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7267,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4628,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5687 u102 102),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6606,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7460 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7703,Z35⟩,⟨(R Z942 u23 23),Z5163,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1851 68),Z5834,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),Z6884,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4156,(R Z7852 u64 64),(R u78 Z268 78)⟩,⟨(R u87 Z1164 87),Z5411,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2202,Z6150,Z2202,Z2202⟩,⟨(R u57 Z2953 57),(R Z7081 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,Z4416,Z546,Z546⟩,⟨Z1368,(R (R Z5537 u39 39) u103 103),Z1368,Z1368⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6400 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3232 u64 64),Z7293,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4686,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u87 Z1597 87),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2639,(R Z6658 u46 46),Z2639,Z2639⟩,⟨Z3469,(R (R Z7485 u46 46) u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,Z7773,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z5320,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1936,Z5962,Z1936,Z1936⟩,⟨Z2865,Z6940,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z351 4),(R Z4268 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1212 87),(R Z5450 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7147,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4512 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,Z5557,Z1390,Z1390⟩,⟨(R (R Z2478 u46 46) u64 64),Z6466,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u124 Z3295 124),(R Z7384 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5076 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1680,(R (R Z5736 u39 39) u103 103),Z1680,Z1680⟩,⟨(R Z2692 u60 60),(R Z6696 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3566,Z7540,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R Z7795 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5354 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2055 u39 39),Z6018,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2902,(R Z7005 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z398 1),Z4298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5476,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2287 124),Z6282,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3089 124),Z7200,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4548 u39 39) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨Z2496,Z6522,Z2496,Z2496⟩,⟨Z3352,Z7418,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z5105 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5770 u106 106),Z1741,Z1741⟩,⟨(R u53 Z2726 53),Z6733,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,(R Z7611 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7677 u64 64),(R u65 Z23 65)⟩,⟨Z905,(R (R Z5144 u39 39) u103 103),Z905,Z905⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨Z2753,Z6851,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3886,Z7835,(R u65 Z212 65)⟩,⟨(R Z1123 u94 94),Z5390,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6102,Z2145,Z2145⟩,⟨(R u121 Z2936 121),Z7045,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4380 u39 39) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),(R Z5523 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7274 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4646,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1553,(R Z5692 u102 102),Z1553,Z1553⟩,⟨Z2576,Z6618,Z2576,Z2576⟩,⟨Z3418,Z7468,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,Z7709,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z956 87),Z5170,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1859 68),Z5842,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z6901,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z4166,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u87 Z1176 87),(R Z5421 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2212,(R Z6166 u64 64),Z2212,Z2212⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7089,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4470 u39 39) u102 102) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,(R Z5542 u106 106),Z1373,Z1373⟩,⟨Z2439,Z6418,Z2439,Z2439⟩,⟨Z3237,Z7308,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5719 u39 39) u103 103),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2660,Z6666,Z2660,Z2660⟩,⟨Z3475,Z7506,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3797,(R Z7781 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),Z5326,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,Z5978,Z1947,Z1947⟩,⟨(R Z2883 u64 64),(R Z6958 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4275 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,(R (R Z5458 u39 39) u103 103),Z1224,Z1224⟩,⟨Z2242,(R Z6232 u64 64),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7160,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4520 u39 39) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5562,Z1394,Z1394⟩,⟨Z2484,Z6482,Z2484,Z2484⟩,⟨(R u124 Z3302 124),Z7389,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z758,Z5081,Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z5742 u39 39) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,(R Z6706 u64 64),Z2698,Z2698⟩,⟨Z3583,(R Z7561 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,Z7803,(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5361 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6030,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2906,(R Z7015 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5482,Z1282,Z1282⟩,⟨(R Z2318 u46 46),Z6298,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3093 124),Z7210,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4564 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1495 u94 94),(R (R (R Z5656 u39 39) u102 102) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2500,Z6570,Z2500,Z2500⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z5109,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5782 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2735 53),(R Z6760 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R (R Z7629 u46 46) u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7639 u46 46),(R u1 Z11 1)⟩,⟨Z864,(R Z5129 u102 102),Z864,Z864⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6779,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3874,(R Z7812 u46 46),(R u68 Z174 68)⟩,⟨Z1082,(R (R Z5371 u39 39) u103 103),Z1082,Z1082⟩,⟨(R Z2082 u102 102),Z6054,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2911,Z7024,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z430 65),Z4316,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1300 30),Z5488,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2323,Z6322,Z2323,Z2323⟩,⟨(R u124 Z3098 124),(R Z7237 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z645,(R Z4586 u106 106),Z645,Z645⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5670 u102 102) u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2505,(R Z6586 u46 46),Z2505,Z2505⟩,⟨Z3378,Z7438,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R (R Z7684 u46 46) u64 64),(R u65 Z28 65)⟩,⟨Z915,(R Z5150 u106 106),Z915,Z915⟩,⟨(R u4 Z1831 4),Z5822,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),Z6871,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4130,(R Z7842 u64 64),(R Z250 u14 14)⟩,⟨(R Z1128 u94 94),Z5397,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),Z6122,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2941 121),Z7056,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4392,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1341,(R Z5530 u102 102),Z1341,Z1341⟩,⟨(R u78 Z2390 78),Z6378,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7282 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4660,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u87 Z1590 87),(R Z5703 u102 102),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7723 u46 46),Z88⟩,⟨(R u4 Z973 4),Z5181,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,Z5856,Z1865,Z1865⟩,⟨(R u117 Z2833 117),Z6912,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4184,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1181 87),Z5427,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2228,Z6182,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4494 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,(R Z5549 u106 106),Z1378,Z1378⟩,⟨Z2454,Z6438,Z2454,Z2454⟩,⟨Z3258,Z7341,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5725 u39 39) u103 103),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2667,Z6678,Z2667,Z2667⟩,⟨Z3495,Z7514,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R Z7786 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z5332,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z6000,Z2044,Z2044⟩,⟨Z2894,Z6976,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z373 68),Z4288,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R Z5465 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2266 u60 60),Z6250,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3040 121),Z7180,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4530 u39 39) u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1423,Z5570,Z1423,Z1423⟩,⟨Z2489,(R Z6492 u64 64),Z2489,Z2489⟩,⟨Z3323,(R Z7396 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5090 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1717,(R (R Z5749 u39 39) u103 103),Z1717,Z1717⟩,⟨(R u124 Z2707 124),Z6716,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3603,(R Z7584 u46 46),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7659 u64 64),(R u1 Z15 1)⟩,⟨Z888,(R Z5134 u102 102),Z888,Z888⟩,⟨Z1799,Z5798,Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6805 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3878,(R Z7822 u64 64),(R u1 Z186 1)⟩,⟨(R u30 Z1093 30),(R Z5376 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2095 57),Z6078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R Z7030 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z450,Z4344,Z450,Z450⟩,⟨Z1316,Z5498,Z1316,Z1316⟩,⟨Z2330,(R Z6336 u46 46),Z2330,Z2330⟩,⟨(R u124 Z3102 124),(R Z7261 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4616,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u30 Z1507 30),(R Z5680 u102 102),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,Z7700,(R u65 Z32 65)⟩,⟨(R Z938 u23 23),Z5157,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1837 4),Z5827,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R Z6878 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4146 u39 39) u103 103),(R Z7849 u46 46),(R u78 Z256 78)⟩,⟨(R u87 Z1160 87),Z5402,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2195,Z6140,Z2195,Z2195⟩,⟨(R u121 Z2945 121),Z7077,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4406,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1358,(R (R Z5534 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2404,Z6390,Z2404,Z2404⟩,⟨(R Z3208 u94 94),(R (R Z7289 u46 46) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 Z735 79),Z4672,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u87 Z1594 87),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2623,(R Z6650 u64 64),Z2623,Z2623⟩,⟨Z3443,(R Z7482 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,Z7730,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z5192,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z5871,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6930,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4256,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u23 23),(R Z5446 u102 102),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z7140,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4509 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1387,Z5553,Z1387,Z1387⟩,⟨Z2472,Z6450,Z2472,Z2472⟩,⟨Z3263,Z7371,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z751 79),Z4731,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5731 u39 39) u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2689,(R Z6690 u46 46),Z2689,Z2689⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R Z7792 u46 46),(R u68 Z162 68)⟩,⟨Z1023,Z5338,Z1023,Z1023⟩,⟨Z2050,Z6010,Z2050,Z2050⟩,⟨Z2899,Z6989,Z2899,Z2899⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5473,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2276 124),Z6272,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3085 124),Z7194,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4538 u39 39) u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u124 Z1435 124),Z5576,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2493,Z6510,Z2493,Z2493⟩,⟨Z3339,Z7409,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z797 78),Z5101,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1734,(R Z5760 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2721 53),Z6728,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3619,(R Z7601 u46 46),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7672 u64 64),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5140 u39 39) u103 103),Z897,Z897⟩,⟨Z1815,Z5806,Z1815,Z1815⟩,⟨(R u117 Z2750 117),(R Z6828 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R Z7831 u64 64),(R u65 Z206 65)⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z7036 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4362,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1329,Z5508,Z1329,Z1329⟩,⟨Z2339,(R Z6348 u64 64),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7268 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4632,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5688 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7462,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R Z7704 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z948 87),Z5164,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1853 68),Z5837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),Z6895,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z277 u102 102),Z4158,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1165 87),Z5414,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2207,(R Z6154 u46 46),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7083,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4418,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1369,(R (R Z5538 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u79 Z2431 79),Z6402,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3233 u64 64),Z7299,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4688,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1598 79),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2649,(R Z6660 u46 46),Z2649,Z2649⟩,⟨Z3470,(R Z7487 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R Z7775 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z5321,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨Z2878,(R Z6942 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4270 u39 39) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1215 87),(R Z5453 u102 102),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2239,(R Z6218 u46 46),Z2239,Z2239⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7148 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4514 u39 39) u103 103) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,Z5558,Z1391,Z1391⟩,⟨Z2481,Z6470,Z2481,Z2481⟩,⟨(R u124 Z3296 124),Z7386,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5077 u39 39) u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1689 65),(R (R Z5737 u39 39) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R (R Z6698 u46 46) u64 64),Z2693,Z2693⟩,⟨Z3574,(R Z7545 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R Z7796 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R Z5356 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2056,Z6022,Z2056,Z2056⟩,⟨Z2903,(R Z7008 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z404 1),Z4299,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),Z5477,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2290 u106 106),Z6286,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3090 124),(R Z7201 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4550 u39 39) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u30 Z1450 30),(R (R (R (R Z5653 u39 39) u102 102) u103 103) u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2497,Z6526,Z2497,Z2497⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z828 1),Z5106,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5773 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z6742,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3637,Z7618,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7678 u46 46),(R u65 Z24 65)⟩,⟨Z908,(R (R Z5146 u39 39) u103 103),Z908,Z908⟩,⟨(R u4 Z1822 4),Z5816,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),(R Z6852 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,Z3910,(R Z7836 u64 64),Z225⟩,⟨(R Z1124 u94 94),Z5391,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z7048,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨(R Z1337 u94 94),(R Z5524 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,Z6366,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4648,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1554 32),(R Z5694 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z6622,Z2581,Z2581⟩,⟨Z3420,Z7469,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,Z7715,(R u68 (R u65 Z62 65) 68)⟩,⟨Z958,Z5171,Z958,Z958⟩,⟨(R u68 Z1860 68),Z5845,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),Z4170,(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨(R u87 Z1177 87),Z5422,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2219,(R Z6168 u64 64),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7090,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4472 u39 39) u102 102) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1374,(R Z5543 u106 106),Z1374,Z1374⟩,⟨(R u79 Z2440 79),Z6422,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3243,Z7315,Z3243,Z3243⟩⟩,⟨⟨(R u79 Z743 79),Z4702,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5720 u39 39) u103 103),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2661,(R Z6670 u64 64),Z2661,Z2661⟩,⟨Z3488,Z7507,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,Z7782,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z5328 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),Z5982,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2885 u64 64),Z6964,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4276 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R (R Z5460 u39 39) u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R Z7162 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,(R (R Z4522 u39 39) u103 103),Z599,Z599⟩,⟨(R u32 Z1395 32),Z5564,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2485,Z6486,Z2485,Z2485⟩,⟨Z3304,Z7390,Z3304,Z3304⟩⟩,⟨⟨(R u32 Z777 32),Z5084,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1700 65),(R (R Z5743 u39 39) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),(R Z6708 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3585,(R Z7562 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R Z7804 u46 46),(R u68 Z170 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5362 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6034,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2907,Z7016,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z422 65),Z4310,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5483,Z1288,Z1288⟩,⟨(R Z2319 u46 46),Z6302,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3094 124),Z7220,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4567 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z5657 u39 39) u102 102) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2501,Z6574,Z2501,Z2501⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z5113,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5785 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2736 53),Z6761,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3645,(R Z7631 u64 64),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34426 ok34426)
