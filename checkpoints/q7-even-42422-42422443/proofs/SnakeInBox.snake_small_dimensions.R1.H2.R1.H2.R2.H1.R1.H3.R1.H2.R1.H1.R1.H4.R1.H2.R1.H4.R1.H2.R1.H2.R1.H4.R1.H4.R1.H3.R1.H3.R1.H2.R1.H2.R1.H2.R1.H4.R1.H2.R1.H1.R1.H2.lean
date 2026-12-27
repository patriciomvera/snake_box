import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s25244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437783598) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 9371909862027747311674) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 1022421580158320678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 1153040262600785952) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 117656804573262) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849681) (lf 981902372551442510) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748167) (lf 140752723869788) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985273) (lf 120953259130940) (lf 17248985273) (lf 17248985273))) (node (node (lf 1220629) (lf 1144046255808168048) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9298239996915272777818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523620431) (lf 6789194530728616263694) (lf 8523620431) (lf 8523620431)) (lf 3260685)) (node (node (lf 270363) (lf 8265060178308352278580) (lf 270363) (lf 270363)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1153018271696814102) (lf 57731273252903) (lf 57731273252903)) (lf 3473749))) (node (node (node (lf 1335435) (lf 1008905281503756340) (lf 1335435) (lf 1335435)) (node (lf 1400971) (lf 9371981919621785370682) (lf 1400971) (lf 1400971)) (node (lf 62128917192777) (lf 1022438073504071728) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 7674674293757002055728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155211) (lf 119855827861588) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 1135033558256894030) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 7674566187574735667212) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 1153042464845299792) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 8486340039101441851438) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 9298240003512342544486) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 1153035863346249742) (lf 6510321697) (lf 6510321697)) (lf 3227941)) (node (node (lf 1318945) (lf 1144013269855010868) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 1022425977131155478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 8117288053041151606810) (lf 909421) (lf 909421)) (lf 3514795))) (node (node (node (lf 188423) (lf 102263507501114) (lf 188423) (lf 188423)) (node (lf 129754184581260) (lf 1080976068271833164) (lf 129754184581260) (lf 129754184581260)) (node (lf 1080987069898653840) (lf 124809065988156) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 1153035865627951152) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 1144031962022789206) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319124) (lf 1026943867054456916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820241050) (lf 1153035863212032012) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 140754603163886)) (node (node (lf 1269787) (lf 981880382318870574) (lf 1269787) (lf 1269787)) (node (lf 4228325409) (lf 1022425976460066828) (lf 4228325409) (lf 4228325409)) (node (lf 123709622460577) (lf 8117396136133673811988) (lf 123709622460577) (lf 123709622460577)) (lf 3473717)) (node (node (lf 1351717) (lf 9298239976024551850036) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1130524463084568602) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 140747823972378) (lf 2056431) (lf 2056431)) (lf 3408241))) (node (node (node (lf 1187973) (lf 1144016568994218042) (lf 1187973) (lf 1187973)) (node (lf 131404458746023) (lf 8855446073854818779212) (lf 131404458746023) (lf 131404458746023)) (node (lf 51133264076869) (lf 124807723941956) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566565) (lf 936853181466918972) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1144037459580928096) (lf 14027071633) (lf 14027071633)) (node (lf 104465551376534) (lf 8855446079352376918102) (lf 104465551376534) (lf 104465551376534)) (node (lf 123709890977997) (lf 1153003977508569102) (lf 123709890977997) (lf 123709890977997)) (lf 3227907)) (node (node (lf 10403094669) (lf 9298167915131978907694) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 1022425976594284558) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 693636810013884438) (lf 1859747) (lf 1859747)) (lf 3359043)) (node (node (lf 10846892702916925472774) (lf 1080966172667134010) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132727140421) (lf 1022408385884373028) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 1153022670414479392) (lf 16175177957) (lf 16175177957)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 1080959577006932014) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 8855419042361449857082) (lf 12416524455) (lf 12416524455)) (node (lf 5436465167) (lf 1022435873809694758) (lf 5436465167) (lf 5436465167)) (node (lf 17114734831) (lf 828752498369429540) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 123154228576334) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1144031961552699470) (lf 1466419) (lf 1466419)) (node (lf 118761685926086) (lf 5903597691702104670220) (lf 118761685926086) (lf 118761685926086)) (node (lf 17181868216) (lf 1153035866567475262) (lf 17181868216) (lf 17181868216))) (node (node (lf 10182981044251920580612) (lf 1144052852877934716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 9298185957018279116896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8523571287) (lf 855761998687207438) (lf 8523571287) (lf 8523571287)) (lf 3178773)) (node (node (lf 270351) (lf 1008905279020580916) (lf 270351) (lf 270351)) (node (lf 1026932878649892996) (lf 1022435872601735188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130857387704486) (lf 972859988790181910) (lf 130857387704486) (lf 130857387704486)) (lf 3277145))) (node (node (node (lf 1597603) (lf 1026919680147488820) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 112155823816780) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298454544) (lf 124806918275128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 855780690384879664) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 131950321729620) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 981902372551442516) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272217) (lf 7231862344203410636812) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675216444) (lf 140752253157468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972959257) (lf 918829987132964910) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1022395190134030348) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800657) (lf 6493974571253223391252) (lf 53332555800657) (lf 53332555800657)) (lf 3211559)) (node (node (lf 6509830169) (lf 8265123228703135580212) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 124804636934166) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1153018271965249562) (lf 909411) (lf 909411)) (lf 3457381))) (node (node (node (lf 1237127) (lf 1008908580038639674) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 8265105227498765598796) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 17181728828) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 855785088431390776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1135026961925505114) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 1144037459110920276) (lf 12819308723) (lf 12819308723)) (node (lf 1810525) (lf 140746884448268) (lf 1810525) (lf 1810525)) (lf 140204511707326)) (node (node (lf 50031738707987) (lf 1080959575597416494) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094042145) (lf 124803965845516) (lf 4094042145) (lf 4094042145)) (node (lf 1013430876934635680) (lf 990873288056471572) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391803)) (node (node (lf 10773348921001831055364) (lf 7896125300132025040954) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972891882211819716) (lf 1022413883174158368) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859755) (lf 792721499374354464) (lf 1859755) (lf 1859755)) (lf 3539313))) (node (node (node (lf 1253521) (lf 112159246417996) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 9298185946023162839116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 1022435875957178438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 990899676335603772) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 1080989263820882020) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423310975000) (lf 9371972927815693402198) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 1153006176531857422) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 14832378005) (lf 7527109350565335220276) (lf 14832378005) (lf 14832378005)) (node (lf 14161633475) (lf 1130524462279262222) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 693636812966674454) (lf 59930162274341) (lf 59930162274341)) (lf 3293511)) (node (node (lf 11745419427) (lf 981886979388637242) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939109294114947140) (lf 1022421580024102948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 990879885126238240) (lf 16980484325) (lf 16980484325)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1144009971924451374) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8486511182484352008250) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 140754334040102) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 972867686445547556) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 131950455947342) (lf 11476885643) (lf 11476885643)) (node (lf 1482931) (lf 1135026961187029070) (lf 1482931) (lf 1482931)) (node (lf 118211594469526) (lf 7674485122781442850828) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056315) (lf 1153035866970128452) (lf 2056315) (lf 2056315))) (node (node (lf 810731505810817156) (lf 8412526041208705155118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 9371981940512506298464) (lf 4094124085) (lf 4094124085)) (node (lf 1040475) (lf 140747018305550) (lf 1040475) (lf 1040475)) (lf 3293461)) (node (node (lf 221207) (lf 1135006070466002996) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 140752723279892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1153030366324899862) (lf 62129454243941) (lf 62129454243941)) (lf 3440987))) (node (node (node (lf 172037) (lf 1135006071070359604) (lf 172037) (lf 172037)) (node (lf 11879620749) (lf 1035940071326990412) (lf 11879620749) (lf 11879620749)) (node (lf 132506252353741) (lf 1022438074040942648) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 140749300006960) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 783705509597364358) (lf 139646903238740) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1135024762163740756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 828739304229896204) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131228)) (node (node (lf 12416393367) (lf 9371864819434403758126) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 1022405085738827788) (lf 17114325179) (lf 17114325179)) (node (lf 12986944727638820388896) (lf 720657311219318804) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408175)) (node (node (lf 123156108083344) (lf 8486511179185817124916) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 84669375152154) (lf 614443) (lf 614443)) (lf 3211625))) (node (node (node (lf 335889) (lf 1035930177802911802) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 9298122895628379537484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1022435875420307518) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 7231979461982978293816) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 1144034161180262490) (lf 9731956877) (lf 9731956877)) (node (lf 12819308695) (lf 1135039055815114836) (lf 12819308695) (lf 12819308695)) (node (lf 51133398294605) (lf 1153002877996924942) (lf 51133398294605) (lf 51133398294605)) (lf 17249067233)) (node (node (lf 12550627467) (lf 9371909855430677545006) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969646010400) (lf 1022401787338113038) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9445746396616225063072) (lf 882786897804951572) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522875)) (node (node (lf 125906229436579) (lf 8855355991966666555450) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 1022424878290599968) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 8117360113933724549152) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619))) (node (node (node (lf 1646745) (lf 1080976069681348684) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 9372081008709192351820) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 1022435876628267088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007221) (lf 990900775847247932) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1144039658134208519) (lf 12013707411) (lf 12013707411)) (node (lf 1515689) (lf 9372081014206750490710) (lf 1515689) (lf 1515689)) (node (lf 1135030266232520908) (lf 7231844330904412749838) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211529)) (node (node (lf 990879889287708812) (lf 8043618184630142189620) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55530505150531) (lf 1022401787740766228) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260036) (lf 7010483406417541988374) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457357)) (node (node (lf 1384489) (lf 1080966172667183162) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1022435873675477028) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941709) (lf 8117423164328507850784) (lf 1941709) (lf 1941709)) (lf 138547391594503)))) (node (node (node (node (lf 1204359) (lf 98964972617780) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 8855464078357723643962) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434513) (lf 1022424879364341808) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 140748628918310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1206973497100812292) (lf 139646433083399) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1532083) (lf 1135030259721961550) (lf 1532083) (lf 1532083)) (node (lf 12691760790363645214744) (lf 8117243009348296425484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 8117504250012521594950) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 7896044228741662457902) (lf 1677910037) (lf 1677910037)) (node (lf 1423205656064114740) (lf 9298194966416557129828) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1040463) (lf 1153029266276384782) (lf 1040463) (lf 1040463)) (lf 3359011)) (node (node (lf 4228046863) (lf 1008905279020630068) (lf 4228046863) (lf 4228046863)) (node (lf 127008023060679) (lf 1022408384944848918) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 140747555536918) (lf 62129454227529) (lf 62129454227529)) (lf 3195229))) (node (node (node (lf 1220741) (lf 1144013269854748679) (lf 1220741) (lf 1220741)) (node (lf 129754184630436) (lf 981896874993287244) (lf 129754184630436) (lf 129754184630436)) (node (lf 132506252353681) (lf 107760394469436) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 8117423173124600873008) (lf 974965) (lf 974965))) (node (node (lf 95667109314694) (lf 1008923973335646294) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 1035947767908483156) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439131) (lf 140746884087820) (lf 121510733439131) (lf 121510733439131)) (lf 1139548161054703836)) (node (node (lf 14563877013) (lf 1035923578652573742) (lf 14563877013) (lf 14563877013)) (node (lf 4228358201) (lf 1022413881831981068) (lf 4228358201) (lf 4228358201)) (node (lf 141302345474257) (lf 738671709728833556) (lf 141302345474257) (lf 141302345474257)) (lf 3211569)) (node (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1022425977399590938) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 8117423161029972967450) (lf 2056429) (lf 2056429)) (lf 3391851))) (node (node (node (lf 1187975) (lf 1135009369739460666) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 8486484170782192386124) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1022425980218163268) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8117504242315940200504) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1080987064797626464) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 8855419057754612645974) (lf 12819161239) (lf 12819161239)) (node (lf 68725987057749) (lf 675618013457858574) (lf 68725987057749) (lf 68725987057749)) (lf 141304224686305)) (node (node (lf 981886983751221386) (lf 9298140893534214635566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 1022413881966198798) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 1153042460818767892) (lf 811043) (lf 811043)) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 963872580610670650) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 1022438072430329888) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 7010591498306157215776) (lf 7584194637) (lf 7584194637)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1144026464598868044) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 126450682986574) (lf 11879702697) (lf 11879702697)) (node (lf 5973401623) (lf 1022438076188426328) (lf 5973401623) (lf 5973401623)) (node (lf 8523800679) (lf 114356189265980) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1144040758115811430) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 9371954915616207143002) (lf 34638710399003) (lf 34638710399003)) (node (lf 794715) (lf 1153009475066789902) (lf 794715) (lf 794715)) (lf 3326217)) (node (node (lf 120957017686156) (lf 918833285265195060) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926090784102505085681668) (lf 1022413882368851988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 720658410730946582) (lf 65428391796839) (lf 65428391796839)) (lf 3244369)) (node (node (lf 7046766631) (lf 8265105217603160948794) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 140754334023716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 1153030366995988512) (lf 7584211023) (lf 7584211023)) (lf 837765197262700590))))) (node (node (node (node (node (lf 90119) (lf 1008901982968873006) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 8265123232001670463546) (lf 7046897705) (lf 7046897705)) (node (lf 5436465223) (lf 1022424878693253158) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 990879885931806752) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 119855693643854) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 1008923970718318670) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 17181728872) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443449529) (lf 140752253059132) (lf 16443449529) (lf 16443449529))) (node (node (lf 46732801122323) (lf 1144052852273938437) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178115550791936065562) (lf 9372026973210245202010) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 794703) (lf 792711603769704462) (lf 794703) (lf 794703)) (lf 3293453)) (node (node (lf 2214780943) (lf 9371864822732938641460) (lf 2214780943) (lf 2214780943)) (node (lf 8412634141899923931268) (lf 882786899080019988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 855766396733718550) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))) (node (node (node (lf 1597579) (lf 1008905281637974068) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 9298239979323086733370) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192721) (lf 124806381764656) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 8117396151526836600880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758472331) (lf 123154362794068) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 1135039055815114830) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 720652913172807692) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 140751447851088) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 9297996778346138517550) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 9372026979807314968678) (lf 516143) (lf 516143)) (node (lf 6510288977) (lf 1153040261392826382) (lf 6510288977) (lf 6510288977)) (lf 3260709)) (node (node (lf 270361) (lf 8265105214304626065460) (lf 270361) (lf 270361)) (node (lf 1035945575462789254) (lf 1022431474689376278) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 1153009475872096282) (lf 893027) (lf 893027)) (lf 3375461))) (node (node (node (lf 319495) (lf 102263641718842) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1135019264605585484) (lf 1433647) (lf 1433647)) (node (lf 1080987069898621072) (lf 124809334456380) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974899) (lf 1153040263674527792) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 1144031962157006934) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1035951066443415636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820175514) (lf 972854492306014220) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1153061709118554302)) (node (node (lf 3959644179) (lf 1008901980485746734) (lf 3959644179) (lf 3959644179)) (node (lf 4228259873) (lf 1022431474018287628) (lf 4228259873) (lf 4228259873)) (node (lf 141302345441441) (lf 1153022669609173012) (lf 141302345441441) (lf 141302345441441)) (lf 3506485)) (node (node (lf 55528894275619) (lf 9372026952319524274228) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399365) (lf 124804905369626) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 1153011675298037792) (lf 1958091) (lf 1958091)) (lf 3441009))) (node (node (node (lf 1253509) (lf 112159112151116) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 9298167931624653324364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076821) (lf 140752723673156) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566549) (lf 990896377800671292) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 9298167937122211463254) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 5903651735997144842254) (lf 139103322218715) (lf 139103322218715)) (lf 3260675)) (node (node (lf 14832328853) (lf 9371954891426951331886) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 1022431474152505358) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 1135009369000886330) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 855771894291857440) (lf 16980517101) (lf 16980517101)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 1135002772535476270) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 9298140900131284402234) (lf 11879653541) (lf 11879653541)) (node (lf 5302181903) (lf 1022438072832983078) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 140748494700580) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 123154362794062) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1008926169741606990) (lf 3959857203) (lf 3959857203)) (node (lf 118761685926038) (lf 6051171644292049518604) (lf 118761685926038) (lf 118761685926038)) (node (lf 140753864687800) (lf 1153042463637340222) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10182981059645284720644) (lf 810743595673223214) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126004372998013082) (lf 9371972933313251541088) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 745559) (lf 936826793187835918) (lf 745559) (lf 745559)) (lf 3195157)) (node (node (lf 516129) (lf 1026919677798498356) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 1022438071625023508) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 990874387568099350) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293529))) (node (node (node (lf 7158066364012550996100) (lf 1035926879402246196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 963882476215320652) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 1022424879901212728) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419117745) (lf 936845484885508144) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 43433863536651) (lf 138547391594580) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638464533) (lf 1026938369496236116) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 738667311682322444) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14020088513050138345532)) (node (node (lf 5973155865) (lf 7896125293534955274286) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 1022398488668962828) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800609) (lf 7231844334202947633172) (lf 53332555800609) (lf 53332555800609)) (lf 3227943)) (node (node (lf 6509830161) (lf 8855419039062914973748) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 1022405086678351898) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 855768595756974106) (lf 909387) (lf 909387)) (lf 3506533))) (node (node (node (lf 1368199) (lf 1008908580172857402) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 8412679180088710447180) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107603027) (lf 17181925436) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 936849882932019256) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1144034160575987717) (lf 3288604689) (lf 3288604689)) (node (lf 12416606375) (lf 1144039658134208596) (lf 12416606375) (lf 12416606375)) (node (lf 53332555817045) (lf 6051198666989325418510) (lf 53332555817045) (lf 53332555817045)) (lf 17249067261)) (node (node (lf 50031738707979) (lf 1144009971320127534) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825606689) (lf 140752723214348) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214430691488) (lf 81370840268820) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3440955)) (node (node (lf 10773348927599102173188) (lf 8043699252721969889338) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1663051) (lf 1022418281220735008) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 7010555469509138186272) (lf 2056395) (lf 2056395)) (lf 3359091))) (node (node (node (lf 1384593) (lf 963882479503720524) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 9371972922318135263308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762089264516544363790356) (lf 124807858159686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 107759119401020) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570207763) (lf 1135032459349426276) (lf 5570207763) (lf 5570207763)) (node (lf 12416622761) (lf 9298194958719975735382) (lf 12416622761) (lf 12416622761)) (node (lf 15101305037) (lf 6051252710184853962766) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 14832377997) (lf 837768491972378676) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 124804100063246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1153006177068728342) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)) (node (node (lf 15503515811) (lf 1008908577555513402) (lf 15503515811) (lf 15503515811)) (node (lf 100344827885064449117683724) (lf 1022424878559035428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 87967910035488) (lf 15906676941) (lf 15906676941)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 837768495663366196) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 8855446063959214129210) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 1022418282294476848) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1153018272770555942) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 138547391594574) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 1144034160575987790) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1153040265016705092) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 8855247898978539700270) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 9298240000213807661152) (lf 8389107771) (lf 8389107771)) (node (lf 8523538511) (lf 7231979438893234110478) (lf 8523538511) (lf 8523538511)) (lf 3326229)) (node (node (lf 4228079631) (lf 1144013269854961716) (lf 4228079631) (lf 4228079631)) (node (lf 98531217821732469624815622) (lf 1022401787874983958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1153035863883120662) (lf 57731273498697) (lf 57731273498697)) (lf 3473755))) (node (node (node (lf 303109) (lf 1135006071204577332) (lf 303109) (lf 303109)) (node (lf 15906250917) (lf 1135019264605536332) (lf 15906250917) (lf 15906250917)) (node (lf 123709085556881) (lf 124806918635576) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107209818288) (lf 7231979457584931782704) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 79174434898054) (lf 139646433132551) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 1144031961552699476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586587) (lf 855760899175579660) (lf 6107586587) (lf 6107586587)) (lf 1153060609606975724)) (node (node (lf 14563877015) (lf 963865983540903982) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 1022407284762116108) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961617) (lf 1153009475469443092) (lf 123709890961617) (lf 123709890961617)) (lf 3440943)) (node (node (lf 2617548835) (lf 8855446060660679245876) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 124804905009178) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 140747823611930) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3228009))) (node (node (node (lf 598033) (lf 1035930177937129530) (lf 598033) (lf 598033)) (node (lf 105015240155307) (lf 9371909871923351961676) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 124807321288766) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 7674701319752812838968) (lf 2056419) (lf 2056419))) (node (node (lf 10805715087) (lf 1026943869269082208) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 1144046255204073556) (lf 12416508055) (lf 12416508055)) (node (lf 68725718605909) (lf 5682272792713718054926) (lf 68725718605909) (lf 68725718605909)) (lf 141304358904033)) (node (node (lf 14698111115) (lf 8265123225404600696878) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969645944864) (lf 1022405085873045518) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 827491) (lf 1153029266679037972) (lf 827491) (lf 827491)) (lf 3309885)) (node (node (lf 12148088997) (lf 9298077849736501100602) (lf 12148088997) (lf 12148088997)) (node (lf 13758980291) (lf 1022425977802244128) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 792721502327144480) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 1646761) (lf 1135019265209892940) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 117653516222542) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1022438075651555408) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 140750776483900) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 1144039658738401380) (lf 14161191059) (lf 14161191059)) (node (lf 1515673) (lf 8486511200076538052698) (lf 1515673) (lf 1515673)) (node (lf 6510305367) (lf 7674566188674247294990) (lf 6510305367) (lf 6510305367)) (lf 3227913)) (node (node (lf 120957017735316) (lf 8264979113515059462196) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042021443) (lf 1022405086275698708) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 7674566193072293806102) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490125)) (node (node (lf 2751782949) (lf 1135009369000935482) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 1022438072698765348) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1153025968949411872) (lf 1957999) (lf 1957999)) (lf 139646903238663)))) (node (node (node (node (lf 1335431) (lf 98965106835508) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 9371972912422530613306) (lf 1433771) (lf 1433771)) (node (lf 62127843418185) (lf 1022425978875985968) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 1153025969352065062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797105876965343236) (lf 139647037456462) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466531) (lf 1144037459110920270) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 7010456379322219577356) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 1153035867104346182) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 8043618181331607306286) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 9371981942711529554020) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8117459183229922230286) (lf 1843297) (lf 1843297)) (lf 3457315)) (node (node (lf 188431) (lf 1026919677798547508) (lf 188431) (lf 188431)) (node (lf 127008023044291) (lf 1022413882503069718) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 6493974574551758274586) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163))) (node (node (node (lf 1351813) (lf 1144013270459334708) (lf 1351813) (lf 1351813)) (node (lf 1062946280492531852) (lf 1008918473160163404) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1080987069898653896) (lf 124807857881148) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958547) (lf 1153025970023153712) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 1026938371845161046) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1080983764853276756) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 1153025967607234572) (lf 121510733373595) (lf 121510733373595)) (lf 2089087)) (node (node (lf 12416458905) (lf 1080959575597367342) (lf 12416458905) (lf 12416458905)) (node (lf 4228358193) (lf 1022418279878557708) (lf 4228358193) (lf 4228358193)) (node (lf 123709890896033) (lf 1153011674492731412) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 11476967587) (lf 9298185932829023305780) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1022431474957811738) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1153025968546758682) (lf 1941707) (lf 1941707)) (lf 3457387))) (node (node (node (lf 1253511) (lf 1144016568389681157) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 8855419052257054507084) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1022431477776384068) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1153042463234687032) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1080987064931844192) (lf 11879456909) (lf 11879456909)) (node (lf 104465954128038) (lf 9298140915524447191126) (lf 104465954128038) (lf 104465954128038)) (node (lf 68725987057741) (lf 7010438366023221690382) (lf 68725987057741) (lf 68725987057741)) (lf 17248952545)) (node (node (lf 10805797013) (lf 9371927869829187059758) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 124804099702798) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 140747421319188) (lf 1876195) (lf 1876195)) (lf 3440961)) (node (node (lf 1368103) (lf 981886979388588090) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 124805308022816) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 7674674284960909033504) (lf 8389501029) (lf 8389501029)) (lf 3391869))) (node (node (node (lf 1812045835) (lf 8926167118) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 131948912214094) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 124809066119256) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 140751447654460) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1144040758250029158) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9371972930014716657754) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510272591) (lf 7231862345302922264590) (lf 6510272591) (lf 6510272591)) (lf 3178765)) (node (node (lf 2214813719) (lf 918833285667848244) (lf 2214813719) (lf 2214813719)) (node (lf 112713432342723) (lf 1022418280415428628) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 1153009475603660822) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 3825541157) (lf 8486466146488078221370) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1022413883576811558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 8117504229121800667168) (lf 7584210991) (lf 7584210991)) (lf 918829990421299246))))) (node (node (node (node (node (lf 155659) (lf 1026916381478387758) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 8412697184591615311930) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 1022425978204897318) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1153042461624074272) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 119852807864327) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 1080981565829988430) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 17181925480) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248755897) (lf 17180721212) (lf 17248755897) (lf 17248755897))) (node (node (lf 46732801155093) (lf 1144052852743716988) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124557991190806554) (lf 9372081016405773746266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040481) (lf 1153018271159943182) (lf 1040481) (lf 1040481)) (lf 3326221)) (node (node (lf 4228128791) (lf 98961684283444) (lf 4228128791) (lf 4228128791)) (node (lf 1026930679425286276) (lf 1022425976996937748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 891795194289553430) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841))) (node (node (node (lf 1335443) (lf 1026919680013271092) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 9372026955618059157562) (lf 12550791339) (lf 12550791339)) (node (lf 101553310987325458780586000) (lf 140752723509296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419347153) (lf 828759095439196208) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1187981) (lf 125353251864660) (lf 1187981) (lf 1187981)) (node (lf 29140480991253) (lf 1144046255204073550) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384921) (lf 1153009474932572172) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 1153042465382170712) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 9371783754641110941742) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 9372081023002843512934) (lf 8523341871) (lf 8523341871)) (node (lf 6510288929) (lf 1153042460416114702) (lf 6510288929) (lf 6510288929)) (lf 3309861)) (node (node (lf 270353) (lf 9298122882434240004148) (lf 270353) (lf 270353)) (node (lf 1035945575395639430) (lf 1022435872735952918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 6789194537325686030362) (lf 893003) (lf 893003)) (lf 3391845))) (node (node (node (lf 581639) (lf 102263507550266) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 1144026463994544204) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609772716176) (lf 15234564156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 1153042462697816112) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1008926172358901850) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1080987063388209236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 1153040261258608652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140754603163838)) (node (node (lf 3959644171) (lf 1026916379263664174) (lf 3959644171) (lf 3959644171)) (node (lf 4094107697) (lf 1022435872064864268) (lf 4094107697) (lf 4094107697)) (node (lf 141302345375905) (lf 882786895388966932) (lf 141302345375905) (lf 141302345375905)) (lf 3309881)) (node (node (lf 55528894308389) (lf 9372080995515052818484) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 1022407286104293408) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 1153012774809681952) (lf 1958059) (lf 1958059)) (lf 3457393))) (node (node (node (lf 1384581) (lf 112159246368844) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 9371954907919625748556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 140754334285892) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 140750239547452) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1035953267547095140) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 9371954913417183887446) (lf 3825639465) (lf 3825639465)) (node (lf 15101305051) (lf 7010456380421731205134) (lf 15101305051) (lf 15101305051)) (lf 3293443)) (node (node (lf 14832328845) (lf 9372026949020989390894) (lf 14832328845) (lf 14832328845)) (node (lf 13624729795) (lf 1022435872199081998) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 7674539171474529533974) (lf 59930430971941) (lf 59930430971941)) (lf 3162439)) (node (node (lf 10847144904496058220550) (lf 1144016568389845050) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 1022418281489170468) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177933) (lf 936836688792485920) (lf 16175177933) (lf 16175177933)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 1135002772669693998) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 9371927876426256826426) (lf 12416524453) (lf 12416524453)) (node (lf 100949364581849158054887438) (lf 124805710676006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 882795693897973796) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 126452897726542) (lf 11476787339) (lf 11476787339)) (node (lf 3959840803) (lf 1035947767908483150) (lf 3959840803) (lf 3959840803)) (node (lf 972895731106496662) (lf 6493893502061884063756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16376332472) (lf 140750239891518) (lf 16376332472) (lf 16376332472))) (node (node (lf 12147925139) (lf 810743596075876398) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 8855473106447699329120) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523571279) (lf 990869989521588238) (lf 8523571279) (lf 8523571279)) (lf 3227925)) (node (node (lf 1812127759) (lf 1035926877187457076) (lf 1812127759) (lf 1812127759)) (node (lf 56630687948871) (lf 124804502716436) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008761233574) (lf 140747555176470) (lf 127008761233574) (lf 127008761233574)) (lf 3342681))) (node (node (node (lf 1089541) (lf 1080962875541815348) (lf 1089541) (lf 1089541)) (node (lf 11879669925) (lf 981896874993238092) (lf 11879669925) (lf 11879669925)) (node (lf 123709085556937) (lf 1022425979412856888) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153054011731837136) (lf 990888681219260464) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301985295) (lf 138547525812308) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 1035945568885194836) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 1153011673955860492) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 10268893333) (lf 8043699246124900122670) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 1022399588180606988) (lf 8523341883) (lf 8523341883)) (node (lf 53332555735073) (lf 7674566191972782178324) (lf 53332555735073) (lf 53332555735073)) (lf 3309863)) (node (node (lf 15100813465) (lf 9298140896832749518900) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 1022407285701640218) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 936833390257602586) (lf 909355) (lf 909355)) (lf 3457383))) (node (node (node (lf 1630343) (lf 1026922978548154426) (lf 1630343) (lf 1630343)) (node (lf 61027123585063) (lf 8486466156383682871372) (lf 61027123585063) (lf 61027123585063)) (node (lf 6107619411) (lf 1022424880303865918) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 101162049568824) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1144034161046044762) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 1135033558256894036) (lf 12416606359) (lf 12416606359)) (node (lf 53332555817037) (lf 7231790287708884205582) (lf 53332555817037) (lf 53332555817037)) (lf 141304359002337)) (node (node (lf 12550627475) (lf 8043744282121173909550) (lf 12550627475) (lf 12550627475)) (node (lf 11806195463340117327904) (lf 1022398488803180558) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1153045214430625952) (lf 140747420958740) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3473723)) (node (node (lf 12148056227) (lf 8265060181606887161914) (lf 12148056227) (lf 12148056227)) (node (lf 5302231115) (lf 124805307662368) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 7231916398394055458848) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 1646737) (lf 1008918475777507404) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 9371981929517390020684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 140752723689542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072821) (lf 140750642249788) (lf 2072821) (lf 2072821))) (node (node (lf 10134659219) (lf 1135032459483644004) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 9298239994716249522262) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 720654009731645454) (lf 16980386013) (lf 16980386013)) (lf 3383707)) (node (node (lf 14832279693) (lf 837768492375031860) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 6493974572352735019030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375437)) (node (node (lf 15503581351) (lf 1026922976333430842) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947084) (lf 1022425978070679588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941733) (lf 140748226265120) (lf 1941733) (lf 1941733)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 837768495797583924) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 9298167921729048674362) (lf 3154468875) (lf 3154468875)) (node (lf 62127843434569) (lf 124806381404208) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 1153022670817132582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 138547525812302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1035951066443415630) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 7231790286609372577804) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 1153042464039993412) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 9297969756748374245422) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 9372026976508780085344) (lf 68723570860085) (lf 68723570860085)) (node (lf 712783) (lf 8117423154432903200782) (lf 712783) (lf 712783)) (lf 3211543)) (node (node (lf 221199) (lf 963869282075836468) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848774) (lf 1022405086409916438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1153040261929697302) (lf 57731273498665) (lf 57731273498665)) (lf 3490139))) (node (node (node (lf 565253) (lf 1144013269854748677) (lf 565253) (lf 565253)) (node (lf 15906250893) (lf 1144026463994495052) (lf 15906250893) (lf 15906250893)) (node (lf 132505178579089) (lf 124807320944700) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731607728) (lf 7674701315354766327856) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 783705509597364358) (lf 139647037456468) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 1008926169741606996) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 882782497342455820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1153060609606975708)) (node (node (lf 10805780629) (lf 981880382318821422) (lf 10805780629) (lf 10805780629)) (node (lf 17114325167) (lf 738667312957390860) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 6125057704176870785044) (lf 141302345474265) (lf 141302345474265)) (lf 3457327)) (node (node (lf 2885984291) (lf 9298167918430513791028) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 1022421579353014298) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 7231979445490303877146) (lf 1958125) (lf 1958125)) (lf 3309929))) (node (node (node (lf 79791760605869320014184452) (lf 1080966174210916410) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 8265123241897275113548) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 140752723623998) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 855785091249979448) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 1026943869403299936) (lf 11879456911) (lf 11879456911)) (node (lf 12819259543) (lf 1144052852273938516) (lf 12819259543) (lf 12819259543)) (node (lf 68725718605901) (lf 5903633721598635327502) (lf 68725718605901) (lf 68725718605901)) (lf 17249050865)) (node (node (lf 14698373275) (lf 8412697177994545545262) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969377509408) (lf 1022407284896333838) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 843875) (lf 1153035863748902932) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 125906229469349) (lf 9371864826031473524794) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698520779) (lf 1022431475360464928) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1153018272367902752) (lf 7584194661) (lf 7584194661)) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 1135019265344110668) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 119852807913550) (lf 7583703057) (lf 7583703057)) (node (lf 5973401671) (lf 124808529248336) (lf 5973401671) (lf 5973401671)) (node (lf 16980549813) (lf 972891874627551292) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 1135033558861054054) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 8855446081551400173658) (lf 12416622761) (lf 12416622761)) (node (lf 6510305359) (lf 7969714093854136991758) (lf 6510305359) (lf 6510305359)) (lf 3260681)) (node (node (lf 120957017735308) (lf 8412553066105004310580) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042054213) (lf 1022407285298987028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 7969714098252183502870) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457359)) (node (node (lf 3288670247) (lf 1144016568389894202) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 124805576458276) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7674728328156437577760) (lf 7584211047) (lf 7584211047)) (lf 810743599364210734)))) (node (node (node (node (lf 1597575) (lf 98964972666932) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 8855473085556978401338) (lf 1400995) (lf 1400995)) (node (lf 62128917192781) (lf 1022431476434206768) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 828759092486406192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1207006482449645572) (lf 117656804573268) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466515) (lf 1144039658134208590) (lf 1466515) (lf 1466515)) (node (lf 12691792317210304249880) (lf 6051252709085342334988) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 8117540278809540624454) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 8264979110216524578862) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 9372026978707803340900) (lf 4228341807) (lf 4228341807)) (node (lf 6510321753) (lf 1153030365788028942) (lf 6510321753) (lf 6510321753)) (lf 3178789)) (node (node (lf 516119) (lf 1080962874132299828) (lf 516119) (lf 516119)) (node (lf 963880284776317062) (lf 124804636573718) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960348811304) (lf 720660606801412122) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457))) (node (node (node (lf 1613957) (lf 918836587491065914) (lf 1613957) (lf 1613957)) (node (lf 129754184630412) (lf 1026932871938080844) (lf 129754184630412) (lf 129754184630412)) (node (lf 1008921229187940496) (lf 138001997414460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 1153029268558086192) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 1135024762768031830) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 1135026961187029076) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120410684874907) (lf 1153029266142167052) (lf 120410684874907) (lf 120410684874907)) (lf 14093884496544902529086)) (node (node (lf 14563942553) (lf 1135002771931119662) (lf 14563942553) (lf 14563942553)) (node (lf 4228358177) (lf 1022421578413490188) (lf 4228358177) (lf 4228358177)) (node (lf 141302345474209) (lf 7010555462912068419604) (lf 141302345474209) (lf 141302345474209)) (lf 3375413)) (node (node (lf 12013838499) (lf 9371972909123995729972) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1022435873004388378) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1153035864151556122) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 1384583) (lf 1144016568860000314) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 9298140910026889052236) (lf 131404458762415) (lf 131404458762415)) (node (lf 981902380672499858) (lf 1022435875822960708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1126034062429536434) (lf 140749837238328) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14026940557) (lf 1135030260326170720) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128022) (lf 9371927891819419615318) (lf 104465954128022) (lf 104465954128022)) (node (lf 68725718556749) (lf 7969669057857863204878) (lf 68725718556749) (lf 68725718556749)) (lf 1157564759124345056)) (node (node (lf 10805797005) (lf 8412724199592309817390) (lf 10805797005) (lf 10805797005)) (node (lf 97322144410151951708749891) (lf 1022421578547707918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 5903651740395191353366) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 56628003282983) (lf 1008908577555464250) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 140752723378208) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8117396142730743578656) (lf 7315693645) (lf 7315693645)) (lf 3416479))) (node (node (node (lf 2885787659) (lf 9060384846) (lf 2885787659) (lf 2885787659)) (node (lf 16174686383) (lf 138546787287118) (lf 16174686383) (lf 16174686383)) (node (lf 7986667591) (lf 140752723837016) (lf 7986667591) (lf 7986667591)) (node (lf 7986798679) (lf 990910671452045372) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1135039056553410672) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 9298194960918998990938) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523620439) (lf 1153011674090078222) (lf 8523620439) (lf 8523620439)) (lf 3195149)) (node (node (lf 2214813711) (lf 7896125296833490157620) (lf 2214813711) (lf 2214813711)) (node (lf 125907840311491) (lf 124804502355988) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127239) (lf 792716001816215574) (lf 65427989127239) (lf 65427989127239)) (lf 3375445)) (node (node (lf 7046766629) (lf 8855401027962940342330) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 124805710315558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 936836690403262496) (lf 8523735143) (lf 8523735143)) (lf 95666437734446))))) (node (node (node (node (node (lf 548875) (lf 1035923580733145134) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 8486484160886587736122) (lf 11879653543) (lf 11879653543)) (node (lf 7449747535) (lf 1022431475763118118) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 140748226625568) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 119855827861582) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 1135024762163740750) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 5534662810227242549260) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868248) (lf 1153029269497610302) (lf 17181868248) (lf 17181868248))) (node (node (lf 10182836929063844724740) (lf 1144052852273938439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998078634) (lf 8486529217773582450784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6107619407) (lf 1153022669206519822) (lf 6107619407) (lf 6107619407)) (lf 3162383)) (node (node (lf 270359) (lf 981883680853704756) (lf 270359) (lf 270359)) (node (lf 1026932878448541828) (lf 1022431474555158548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857387704518) (lf 936831191234347030) (lf 130857387704518) (lf 130857387704518)) (lf 3211609))) (node (node (node (lf 1597587) (lf 1026919677798285319) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9372080998813587701818) (lf 11745452171) (lf 11745452171)) (node (lf 101553901283135817486237712) (lf 140754334122032) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 1153022671488221232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1679501) (lf 126452763508820) (lf 1679501) (lf 1679501)) (node (lf 33538930286629) (lf 1144052852273938510) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272265) (lf 6125057699778824273932) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 140751984722008) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 918829986730311726) (lf 3825475609) (lf 3825475609)) (node (lf 1040447) (lf 9372081028500401651824) (lf 1040447) (lf 1040447)) (node (lf 6510223393) (lf 140747018665998) (lf 6510223393) (lf 6510223393)) (lf 3162407)) (node (node (lf 794657) (lf 9371909858729212428340) (lf 794657) (lf 794657)) (node (lf 1646665) (lf 1022438071759241238) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 792718200839471130) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 1171591) (lf 102263641767994) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 8043744298613848326220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 16845176892) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 140749300367408) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1080983766262743130) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 1135030259721961556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126020317460381850) (lf 1153042460281896972) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1153061709118554302)) (node (node (lf 6107389979) (lf 1035923578652622894) (lf 6107389979) (lf 6107389979)) (node (lf 4094107681) (lf 1022438071088152588) (lf 4094107681) (lf 4094107681)) (node (lf 1153045214430691536) (lf 972858889278554132) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359035)) (node (node (lf 10773132748219717271556) (lf 918836583800078394) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564335817) (lf 1022408385615937568) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 6789194540624220913696) (lf 1859787) (lf 1859787)) (lf 3482023))) (node (node (node (lf 1646725) (lf 112159112200268) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 8855464088253328293964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 1022431477910601798) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 972885277557686332) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 1035953267681312868) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 8486529212276024311894) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 8117261024846317568014) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 10805747853) (lf 9372080992216517935150) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 1022438071222370318) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 8117261029244364079126) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 10847144907794660253702) (lf 963872580610719802) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458639373) (lf 124805576097828) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974509) (lf 972865486348320800) (lf 1974509) (lf 1974509)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144009971790233646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 8412724206189379584058) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 140752723427366) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1153029267752779812) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 131950321729614) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 1080983764853276750) (lf 3959840787) (lf 3959840787)) (node (lf 118761685827734) (lf 7231763265011608305676) (lf 118761685827734) (lf 118761685827734)) (node (lf 17181638840) (lf 891820485338775620) (lf 17181638840) (lf 17181638840))) (node (node (lf 12147957909) (lf 8264952088618760306734) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 9298194964217533874272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745551) (lf 78072305385486) (lf 745551) (lf 745551)) (lf 3277077)) (node (node (lf 4228079639) (lf 1080962874132250676) (lf 4228079639) (lf 4228079639)) (node (lf 98530627489893313900199942) (lf 81372115697684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 1153025968278323222) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359067))) (node (node (node (lf 106501) (lf 1080962875676033076) (lf 106501) (lf 106501)) (node (lf 11476967565) (lf 1008918473160114252) (lf 11476967565) (lf 11476967565)) (node (lf 132505178579145) (lf 1022431476971077688) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837104) (lf 96764003057712) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723237347941498886) (lf 139646433132549) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 1080981565829988436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 1153018271025725452) (lf 6241869907) (lf 6241869907)) (lf 14020088509751603462204)) (node (node (lf 10805780631) (lf 8265060175009817395246) (lf 10805780631) (lf 10805780631)) (node (lf 12819325103) (lf 1022401787203895308) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 8117288049742616723476) (lf 53332287299617) (lf 53332287299617)) (lf 3359023)) (node (node (lf 15100813457) (lf 9371927873127721943092) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 1022408385213284378) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 990876586591354906) (lf 811051) (lf 811051)) (lf 3178857))) (node (node (node (lf 204817) (lf 1026922978682372154) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 8855401037858544992332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1022431477373730878) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 140749836877880) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1144034160575987719) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 1144040757645852756) (lf 12819308711) (lf 12819308711)) (node (lf 68725987057755) (lf 666610817155891214) (lf 68725987057755) (lf 68725987057755)) (lf 17249067249)) (node (node (lf 14698111123) (lf 8265105211006091182126) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969646010416) (lf 1022399588314824718) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1153045214162190496) (lf 1153025968144105492) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3506491)) (node (node (lf 15369281699) (lf 8486421110491804434490) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 1022421579755667488) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)) (lf 3539315))) (node (node (node (lf 1384601) (lf 1026932874152804428) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 9372026965513663807564) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 140754334302278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007269) (lf 972886377069330492) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1144039658604183652) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 9372026971011221946454) (lf 1515701) (lf 1515701)) (node (lf 16980353229) (lf 7010483402019495477262) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 87971266199692) (lf 7896044232040197341236) (lf 87971266199692) (lf 87971266199692)) (node (lf 46734412128323) (lf 1022399588717477908) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 720658407778156566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821)) (node (node (lf 8486285992611741450374) (lf 1035930175722389562) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939107644646129676) (lf 1022431475628900388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2072813) (lf 7674701306558673305632) (lf 2072813) (lf 2072813)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 918833289090400308) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 9371954898024021098554) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192783) (lf 1022421580829409328) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 990883183661121574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 139646903238734) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080987063388209230) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 666609717644263436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 140750642544708) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 837765193437495342) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 9372081019704308629600) (lf 8389107765) (lf 8389107765)) (node (lf 1040471) (lf 1153025967741452302) (lf 1040471) (lf 1040471)) (lf 3326231)) (node (node (lf 516123) (lf 981883680853753908) (lf 516123) (lf 516123)) (node (lf 118210990497987) (lf 1022407285433204758) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243913) (lf 1153042460952985622) (lf 62129454243913) (lf 62129454243913)) (lf 3539291))) (node (node (node (lf 1155205) (lf 1144013270325116980) (lf 1155205) (lf 1155205)) (node (lf 96768433094796) (lf 963882476215369804) (lf 96768433094796) (lf 96768433094796)) (node (lf 132506252353737) (lf 124807723647036) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011597390000) (lf 7969849220534656024624) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 95667176464518) (lf 981902375571374166) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716973740181) (lf 1026940568519524436) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 76972793757708) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606910172)) (node (node (lf 12416393365) (lf 1008901980485697582) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044462) (lf 1022408384273760268) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 7305649324896429572116) (lf 123709890961569) (lf 123709890961569)) (lf 3522863)) (node (node (lf 87650737709102135901454371) (lf 9371954894725486215220) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973352521) (lf 1022424877887946778) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7674701303260138422298) (lf 1941731) (lf 1941731)) (lf 3359083))) (node (node (node (lf 1106053) (lf 1135009369605242938) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 8412697194487219961932) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 140754334236734) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1153025970560024632) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 1035951068658057312) (lf 14026940559) (lf 14026940559)) (node (lf 12013854871) (lf 8265123247394833252438) (lf 12013854871) (lf 12013854871)) (node (lf 53332555767885) (lf 6789077437138304417806) (lf 53332555767885) (lf 53332555767885)) (lf 17249050849)) (node (node (lf 120409073868947) (lf 8855419035764380090414) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441184869865881632) (lf 1022408384407977998) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811075) (lf 1153040261795479572) (lf 811075) (lf 811075)) (lf 3375425)) (node (node (lf 15369412773) (lf 102260219166778) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 1022435873407041568) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 828750296393383968) (lf 8389533805) (lf 8389533805)) (lf 3219847))) (node (node (node (lf 1138699) (lf 1144026464464650316) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 123151745450062) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7986683991) (lf 140752723771472) (lf 7986683991) (lf 7986683991)) (node (lf 16443547829) (lf 990906273405468732) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 1135033558995271782) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9298167939321234718810) (lf 1531963) (lf 1531963)) (node (lf 8523620443) (lf 8117288046444081840142) (lf 8523620443) (lf 8523620443)) (lf 3293449)) (node (node (lf 120956615032972) (lf 9371783757939645825076) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042086981) (lf 1022408384810631188) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 8117288050842128351254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 3825541159) (lf 8043744288718243676218) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 140752723410980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 882793494874718240) (lf 8523751535) (lf 8523751535)) (lf 837765197128482862)))) (node (node (node (node (lf 1204363) (lf 98965106884660) (lf 1204363) (lf 1204363)) (node (lf 1532075) (lf 9298194943326812946490) (lf 1532075) (lf 1532075)) (node (lf 62127843418129) (lf 1022435874480783408) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 7010591507102250238000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1207006482650996740) (lf 119855693643860) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550824099) (lf 1080990361923141710) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 7231844329804901122060) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 1153040265822011472) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 8412553062806469427246) (lf 5972893719) (lf 5972893719)) (node (lf 516155) (lf 9372081021903331885156) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 8117504219226196017166) (lf 6510321745) (lf 6510321745)) (lf 3195173)) (node (node (lf 516111) (lf 1135006070466052148) (lf 516111) (lf 516111)) (node (lf 1035937878814244998) (lf 1022424877619511318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960214593576) (lf 7010483408616565243930) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490145))) (node (node (node (lf 122887) (lf 918836587625283642) (lf 122887) (lf 122887)) (node (lf 129753781928076) (lf 1035940071327039564) (lf 129753781928076) (lf 129753781928076)) (node (lf 1080978823225868432) (lf 124808529051708) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 1153030368069730352) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319140) (lf 1144034160575987796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820241098) (lf 936825695286984716) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 141304358887615)) (node (node (lf 14564139161) (lf 1144009971320078382) (lf 14564139161) (lf 14564139161)) (node (lf 4228325425) (lf 1022424876948422668) (lf 4228325425) (lf 4228325425)) (node (lf 141302345441489) (lf 1153018271562596372) (lf 141302345441489) (lf 141302345441489)) (lf 3424565)) (node (node (lf 8338730055520019054755) (lf 9298194940028278063156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1022438072027676698) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1153042461221421082) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 1646727) (lf 1144016568389681159) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 9371927886321861476428) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734814781461) (lf 1022438074846249028) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 882809985133166652) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1135030260460388448) (lf 11879587985) (lf 11879587985)) (node (lf 101167016493206) (lf 8486511197877514797142) (lf 101167016493206) (lf 101167016493206)) (node (lf 12839366271999406669900) (lf 8117243010447808053262) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3162371)) (node (node (lf 14832378011) (lf 8855446057362144362542) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 1022424877082640398) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 6493947550754970746902) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 56628003266595) (lf 1035930175722340410) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132458688581) (lf 140754333990944) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 828750299346173984) (lf 8389501005) (lf 8389501005)) (lf 3441021))) (node (node (node (lf 5033271307) (lf 117656670355534) (lf 5033271307) (lf 5033271307)) (node (lf 132503030849705) (lf 139646433132622) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839052823) (lf 124809334554716) (lf 5839052823) (lf 5839052823)) (node (lf 17248985305) (lf 140751984590908) (lf 17248985305) (lf 17248985305))) (node (node (lf 7748434236364146507923) (lf 1144046255673950320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 9371981937213971415130) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794711) (lf 1153012773601722382) (lf 794711) (lf 794711)) (lf 3244301)) (node (node (lf 4228128795) (lf 8043699249423435006004) (lf 4228128795) (lf 4228128795)) (node (lf 125907840344261) (lf 1022421578950361108) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427989127207) (lf 8117360108436166410262) (lf 65427989127207) (lf 65427989127207)) (lf 3424597)) (node (node (lf 3825606697) (lf 9298122885732774887482) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 137999849848870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1153035864554209312) (lf 7449927727) (lf 7449927727)) (lf 95666571952174))))))
set_option maxRecDepth 524288 in
private def p25244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c04c8373191f02c46474d4b9a963e544054d2b9a56159c6984e9786360c9479c89049a9702b44494c97807200dc01d803d047e087c42b83111a8a159c6a54c95806e00ec31785c50475164e01c8037007a325c2b38c9486eb23d4455803d0b260dd474b4f978d86015c009806503de3e56305827d0c5d327605f80bd19393e3e01d803d0b260dd470646c39f2607b4303862d0b0e22ac01e8f8d11d601840088057002a019c2e08893016a0e743618f4b1f1e2412361c1ed101600f421884a110e61a3c1bb82cf0d86241419280ad1a253e4e3038588917b170445e8f4b12093e462208756917b224c280851311ba22f469bc4a10d0d34d601c803b1a7234dc2c08d349f1b156c7c64f8f91ba14044494f8d8cde15c27c5c7c70f511bce3e886f300a93de62148f7900a93dee02a8f7b038d3e263d387d30fbd3e1609880749f07095c0f74f7f85e601d27b7c4a900e9173609d85cc8deb1bd402a4c6f98de0424642c7870e171f5c3854c6f87661272632c0550132311e40a86f09823133c6084a55956a137452a4c1189aa134c51d44f3982213cc27a84f7151130466088a9b0a0e2b92608c5090a1a2a0a56bca8b0a262b5a5ffcadd09f62a4a5fcc4fd0a022a02266cbf9099a298c2688ac6899b132c2668a4297f32bdc52e84d715792bc621c807495b71f4c3e686488e0f1f54383479f8f3e2c145788507154d214e3bb88158fae1bf23cfc79f0a123dba3cfcadb0a262a42348c13d0b9b037c03a45c18b9a3e1432985c10c9618bc31686891efe083c07186910f3e01d4774804d0b12205447b46918d221e7e01d803d190a2fe42b38c648d23038c3258689041e09bc7bf80751dd217043298589009a19842ed864b0d120b8c34e86910d42205442988fb06260c841a7879f0d4d20566428c110b0231ba2e6cf850ca617043258f7f0b9a18bc31685710d1215cc10780e3007a01d47748bff0d42312c18b831303ae20525ffc5c10ca6162402686a111ee21645ff8c3d8622075c4194bff988e2ffc2c08c3c8b9b3e142e08f830b9a083c3174f858b82192c3168bdf878e1a1a2e6cf7f0b9a17047c2863317be23ac476807501ba08f25efc6a11896309c1898349109e21345ef8f8781c201d27c2cf7f0d423e146258313109e21347bb4f859efe23ac4768f769f07192c3444f81814a08f24bac317062625d27bfc64b0d0e04fc3444f7d80aa07247bdc71f0de11bd637a81090f7a1c3a780c0551e021e227bcc6f30fa21de27bbc28500e91c863e887209eeb23bc47980749ee7035c03a4f71827e01d27b7c50d150d3db613e8f6b8c1609a27b4c45306ce0e727b3c2e105b603d409881169ecb1a7c26185c30d913d8e79684c50ba2116c22c82211ec308740154f5f81c206c403884429ebb0a8414f8f289eb71d443af87968d871a7430686c29eb3037c0d84f57827e083c7aac0e300e93d4e3af87508f5b1f1c3d64f118b663c443a647e78fce1d1c35ec6950d7a190c17e4f5188821f6276cc699063e051c7a882ff0b623b627a8c31f1d6d3d3e06a80b29e5b171c32b84c49d5f1a84757830d1d660a7c1508f2c9e9b3c0402a4eaf8d42173c114822b1d5d1d163cd87448f771eec2d94f4b8c121b027a4c60b04c93cae350865b053e0a8479584c69e8f1a842728155098613042e7865b061d1b9e37387da9e8b104c30e46ed8dda1f643534f43844a17427a0c6a1066618443644f3f8be23cea79ec21f1e77029c11e478f8fd21e3a79cc6090d8d1e7e3ed87dd0eb11ba6374879e9e6f1a543528f358e6e3cce34a86790bfa1af2357c5df0cc61aba798c55d0ac207ba3dbc6ed0f6e16ca3cac6e90f293cbe35086b89e5b0f6c795c3d900553ca61eb83d300553c9e049836901fa00aa787c5f11e1d3c962af856100553c8e3f087718f8e1dc2790c61b1e3f1f6c3ee87c09e3b17c47754f1b8bee3c6634a86bc9e2f156c2f68eea8e6f3c1c3f346eb8dd61cda78ac0db050d3c4e2d987931e231f1c3dd4f0f814e08fa786c45309213c2e1098271049d3c263c78f078fd21f62782c7c70e693c0e07681109e031ef437a4eff86be0e7a163c03b040a06e40ec42bd857a19441634efd88a6130277dc0f301e2197277cc293060d3bde14882dc9deb0efc21f4ef39de6371c1018dd29de707fc1008dde9de319c41604eef9dd6174434f81589ddb081c10282389bfb3bb46fb83b11bf93bb61dc83b51be93bae350821f0ba13ba6025820900e93b9e10d85f11dcb0f542e84ee39c0e185c6ff4ee18ce20b1276fc16705891c7e3eb871e9dbb04ec0d84001800e000c0008055071e1bbc3b2c7d50ec93b6e21680749db3191c25a4ed7843e08fc0b2830c8bd31a6c2f486730d653b5676a86ad0fb21bb43a387cb05fa16bc3244ed58b46169c32482fd0f9a1f4c3a54ead80d212aa220c7e90e8d10ee21d806d0881398675684c69967397c65983e31cc13b4e14982c49da31a6c2f7866d0d653b3e2ad85709d9b19b4763c69b09d23b1a3aec6eb0eb93b2e1e286869d9319b434d8ec78bde1ae2762c6ab0b4e0bf2761c37d00553b06350821f06193afe3f58ebd8fba1d2275dc28b05f90c2e10f830a9d730d7c1de866f07093ade34b814706013ad63f487e69d67131432d830c9d63135c2344eaf898a3ab622c845b0055163e2ae860f03da163a755c3650749) (q (ReplayFast.packedGroup 6 0x3e4a001c2150005004601b803d08621002001c011007a3e342e08c97000601fc3a386a8800700443328c970006157401e8f8d0b820c5c1a68805100e176c37e8f4b101d0d360088317192e000c2ae803d1f1a00ec2e087491e721d4447c885d063a2fa462688ef0ace0d323a8c32518a91d2600185c9007600dc64b8011062e08ec13786650d2600f47c6803906362e445fb82ab069e1d643ee87db0e921a9c2c985db10991b0e01b803b047d000e008803d1f1a170400186c3192e01fc3a3c6ed0d2620943fa88130bb6198430183130ee91cd601c803b0ce23b4a361c07f0d533d2c41b45b38d261aa22c9c2131d75000e15180110d2600f47c680030b66325c3618805109a25d437685928d87068400885db0cca1a4c01b803b062e1bb437e86a70fb21f6c3f487dd0e8e1d641a9826f0476117c1088ebb10a116ce2e08f4b007a3e3447785c11e96004418b8c970bb61994349880f10ba084c145831d0b65000e0088693007a3e342e08003100a0c5c7a588ef064a164c64b884c8b27180c01e8f8d04260a2c17e874d0ea21f1c3af87350fde3ccc4728f9308be15fe0ed826f049d117e303862e8007004422f8c970afe1bb42ed85530cca1a4c01c8037005a00ec01e8613062e1bf46e18e0f1a7632b43538121018a1f843ed87c70fba1ea43ac856d076a3254137834f05ca16743d987b50fa21e6c37f86f70132000c02a457f8b82004422f8c970b263ce4407885d062e0c742bf459386361704008845f192e0c5c7a5857f8bb6154c3328693101e2174109828b05fa1d1c3f487a30e7a1f642b782b30d5a119c458445f802217042bf86c30b26117a3bac2130e671a9c78387e688bf0c5c349803d08be1bb4399445f992a09bc79c880f10ba0c7422f47339d1a159c743472f8f8e1dd2361c3171e72176c33285930d861bf61ba86ed864a0c843fb46c3862e00f4407885d063a0d342b38e5e8b270a6410f830687bf0c9c1ba434d8bb6154c3328693006e00f442e834d101e084c14582fd07961d1c3f487a30fb215ac35684c907be0ffc43b457f8022164c2b38c9504de0c6c2ed8039062e1994349857f1ab516ce17e86ed0e8d164e64a826f0636176c01c803d062e19943498d530aff1a9c15585698fca1d741a7445f90ba23e4407821305160bf47c9874d03b61f1c44b87350c0a093a1bac6931e6a1a9a1b9c46518dd0d3642e880f04260a2c17e85ff1e2101fe338807e842b00dc01d827d043608ea0efc5c50c65040e782874c816b0edc009407f807200ec148807e81571fa4397407f85de0b0a008c01100762fdc008803d1f1a23ac6318567190500560f98c0c8027311c02a40119f2a352c36188f5101617fc01e8f8d11d622f445585c10ce2040c00980151f1e20c46658105101606843f88037005a00f474b8c9500fe09bc128872f0fd21e74055837708ca119c439801100ae032429888dd086213ac200405780aa311c04f401180c200dc0088057007602c464540ab80c2004402b803b007a02c467d401591ea20c464a826f04fa202c74b85ff00fe352c0d080610072004402b82510e5e1fa43ab80150156159c0588cce8157018401c801100ae00f40588ccc80ff00dc01d8211047d005615582ad0699004e45e8671106200dc01d807f1f2a0054009828b06e6215a00ac0610022015c05a81de8027040c00a880b0156040c00a880b042a1b0c47a85ff00ca015c00981ef00fe00f47c688eb117a0dd433888311156197c2a987f1006e00b401d85c11996041474b80550de232543eb826f0dfa094439987d30f9a15a41bb845f013e32ac6538b350afe19222b4c03b007a383a03fc103002a00f47c688eb117a1b0c1ba88f50ce220c445580370b823254137827d101617fc74b8215193a094439787310fd21f743ab87b90ad20aac156834d00fe323c06680c503560ddc2b38cbf11ba10c4439407f8ce220c42b482ad1156041415587f1006e00b402a86f10fae1bf403f837708ca159c04f8c9e80ff00dc01e8cb50aa600b401e807f013e177461c85b28ad3154c01c859300fe2e0c2b38569171e16ca5c1c553007200f45c18d510aca16ca64ecc9504fa202c055c0ab1125040e36188f5117a19c441888ab007a3e344758039007616540e28d391c1a1194708868305ca382200ac1030029325e01b803b06e7087c11f410380c2004402b810303be325413e80b483bf077c01b803b1916031467541df806e00ec64e4103917a19c441888ab007a3e3447587f1006e00b40e181df192e0aac0818c8f06ee0dcc2328567001e1b843e886ff013a327e65886831985323e64a827d00c200dc0088057007a327c0628c8e993f01840088057007a02d46784c97807200f42c980c51a55077e01b803d017e02f464f8567194500567cb803d1f1a23ac45e86c306ea23d4338883111561fc4016803b1a96325c0ef880b0c1618bc00a810500aa1bc43eb86fd19520ddc7074ca9806e00b400880570076026c7a78c8a802b015c00a8067073e34d20efc6c311ea22f43388831115600f47c688eb0fe200b41218ccb020a040c02a86ef0de21f543eb86df0dfa026401b802d007600f46548ca706e6077c0074ccb80c200e40088057007602d46654c97992a09f441881c30fe2018401b802d0022015c01e8c97020a040c02a86ef0de21f543eb86df0dfa) (ReplayFast.packedGroup 6 0x1c42117c5ed0ba208bc2b94fd180f202ba7e7c08301a202ca35eceb508821af27e6c65905bd3f2e31f86451f933c6475fcebf05f93f1e10581d89e433c843524fc58cc613642d94fc381be3b727e0c3b70a5e03347bc4af389d6383a561caf31586133c55c4af389b2134c5794fbf88a6122a575c9fb06262baa7dec60304261cca7ddc3b718e930266348c090b0231ea7dcc46302113ede10982509f6b020c0584fb38366071a7d8c2ad17de2fc45e28beb0a5e0dca7d7c03d006e0fea7d6c2931d81089614c82249f57034c05b4fa9820e1c2c38a4fa78822293a7d2c2e306a13e8e2ee8efe9f430264380870e9f3f0a2c18882fe9f3b01a41434225865e08941874f9b879e0fba7ccc66d0d0d3e5e3658ed09f270a641978d2a9f1f03d408b4f8385320cc47584f6f82823b027b6c2ef1e953da614c8eb09ecf278420889d09ec70a6432e4f398ce23ce27a7c3150b253d2e1488ef09e7b198c2d94f3985de1a2a79ac67703ae3cc614882ef057d3cb610d823c9e23086c1344f07818a027a781c14706053b5619882991daa1b1a77fc3770add3bf60eb82c499e319dc6784ef991560c3276bc5df14c13b562e283069da7020c0154ecb815a18141284ec58b9e08f22bac1d70ae93aee0aa8eae9d730f547074eb3889211a2758c21f060d3aae1ea84e709893a5e149865c9d0f0c7c69d4e618bb619843524e5f839a08e23f4c3d50fd1386e1b183809c2318343604e0f8be2029c1fe4e0d8ece1de2704c7370699354606b82689a970a2c18a8d3b869a3d4417f4d3982f6363a1bfc5eb06fe3b3a69ac08b016134ae112830699f7022c05c47d58bba1f52678c1d7057d33ae78486ac999f0ddc24a84490cce3ac2666c21b0ba1332e27686b49987022c6514cbf811602ca65ac6110d8132c62f685d0995b15ac655c46919531e0c3d54ca789b630f62ef86a491bb035c05b47e989c212fa3eec45309ca12fa3ebc453097d1f561bb856a8fa7176c35647d181aa02da3e7c04511b9015e01780568f9b1a7c7b147cb8d423b5a3e3c6931da91f163498ec4811f011c04747bd8ab61f323ddc7471ecd1ed634f8e608ae3156c2b847a7862630f23d2c6a11d65164e34c85928f43012c7c145cd841e1732180c699060115ae2a9856a820f00c408345838aaa160a0e4c0330391071e01981c686f300d41bc409d805e027204cc02f0131026e017809a813f00bc04f41138082044a057c03f015d078e02181e283cb010c0f241e180860782085c0310215072e01981ca83cf010c0f34109806204221c8c04507210e4e0228392871f01141c74395808a0e522c2c5550b091dbe3ee876e8f371f743d246f98fd21be21aec7e906b91bde3f486f6801f1ef400747238f7a1c8a380c7bd0e011b863e886e08e571f44395470d8fa21c323b3c7d10ecd1e0e3d087828ee71e843b947998f8e1eea0dbc7c7036d1e363e387c48e7f1f4c39f477f8fa61dfa3b1c7d30f4d1d563aa87628ef71d543c6476b8eaa1dea3b0c7550ed51d4e3cd87b48e771e6c3a9472d8f361cea393c79b0e591c963cd87248e371f5c3cc46df8faa1b7a38cc7d50e4d19263e786488df31f2c324435d8ec20d720dbc71b036d1bde38c81b680ab1be402a46f18dee0152377c6f100a91b8e3778054801f1b8c00746e58dca003a370c6e1001d0bf634c82fc860b1a6418242ff8d320bfa181c69906051a9634986a48d5b1a4c35646ab8d261aaa25ac697096915b62a9856c8adf154c2b74365809a0d923fac0470fe9328e0238f4e8d3717c479e40118bca00422e0c69b0b81327e0268f6886171a841854c9d84363db264ac69d1e95323e01c8f029917013477f4c6f8d3e3bf262ac6a11df107be02581ee874301341d043a5809a0e921cfc04d073d0e76026839c874701341d14c47809a3aaa362c69d0d891b1e34e86c68d831a7436046c98d3a1b22261c69f0985130634f84c0861f1a8418744c78d3e131a25fc69f097d131634f84c48d6b1a6c35a41bf8ac206fa1b5c55f06d502e602380b8822f012408b40b7808e02da058c047016102ce02380b2822300e408845738ab615ca2bac55b0ae916362ae858c8b1715742c545898aba16222c3c55d0b0d076601d81d8870700f41c14381807a0e021c3c03d070d0e1601e8384871300f41c443078d420c1a184c6a106110c36350830c8aef156c2bb46b98d361ae235bc69b0d6d1ace34d86b28d631a6c3584807808e201a3a4c03b0e9130e62f08f8c971f1a7c7964b8380963cc259ac03d1d7123ae0d38dd48dbf1b7c00748dd819e0eac7bc408f8162023404785d0917b0154083870b0de10d9e1d0855f06ce1972455c5c9045608a432e887388aa115c015484d8b922132428cc51189a2dfc1b9c125006a0dca426c5c7012a3c92405cded1c9e0d2c718480781ae1fd21b2c365073d201632686868feb023c05947f18aba07b47c947e78cde1a1a3d4c7a90fb7013424747cd8ac217240ec823a8f73345c1238e1a8ebf0bcc3af47b38f66140427e8a868f672a642898ae28ae319bc76585708f53123c2458367073d1e762538f6e8eeb04cc098868a8ebf0bc403a475185e21a223a4c05d003607623a3c04900960b82399c6930e651bf632784830d151aa633085db0aa61a4c3d1873d0fb215bc15984670d591a9e33085db069b1a4c35342158aba))) (q (q (ReplayFast.packedGroup 6 0xe847ce823f047a00ec10680e32092419403a507b808600fc5ab4c0da0f6308c0fa8c0ca0f708040fc8bfaa0f3308c1a48c44a0ef41d45eb852317a941d6293852518e11f3e20180310aba2a7c5e38bfb02421f3a839c55d171a2e1c5bc8b770c2e2e1454fc4030b022a7a838cb8508f62dba837c0e906e541b6201847514e541060309040a0d72dfc2328c4ca08b156c2b09044a0d3159c5e85067808a01045d050658262418e32b855d0abe0e7c246506188ce266a82ad06117b241545eb5061a0c214bc2968c78a0c331cc2958c70995b17741bb8caca0bf10741bb8c5aa0bb2f442328bd6a0b7156c2af83848f7b018403580dd01c61ef282cd059178d1d4e3a986f0a0b316045e943f187e20f0c1c150578b22320a82ac52917a9410e01c9042a0a70f0c1c250518ab615745658ad30b222b3a827cc330696308a826cbe50ace30aa825c55b0aba235c46a859111b53e7606e8f9ca09304fc03a820f041a08ea823c0dd08792f7e3268bde950714645415045841a076256bc6bb09e62b5a821c0ef010a3c92820c06b01be03643de46738ce61ae281dc153029e00aa413c041104e3382780cf01092d2cd62f68ece904f40ec338804319fe0b4c683903b008a34741838cd1166a19bc68c82c7104e349a81fc0e1087940f61af8384904f33f41558567104d40ee0218cff05a61a22647c4870cb90c1e0968c8e853f0a7c1148306924f107420b8926a07317ac1be8576a06f17c411f503581b6038c1fd50338d021972818c0d907f93abe0aa84e71d5d18a631486230ba140be28c8505126d40b61ea84e109853cae32d8f2a8457173c114822b0f69406e1bb901aa0570f5425f46378c0e18b231ac6370b6a18d2814c5e5086218b2813c12f022d409678484b48b3307f42cc4def9b9e37bc19f8dda9e57131c1ed8f2a9ec7114c24447398d423d8a13bc201018e026413b88150e71408e78c85ad05f9408614c8306a03f386c1c0835f091140767c58792a03715ac1f490198ee61eaa80bcf91069d405634e901385221972808c1d70bda08e23cdc79b0f81403e09e900d81c206c2805c297021a0b0277bc2ef1ded4026332831506993aae2298eaaa00f136433186a4a00b092c0f050018556071a7ffc0f901ee19727fbc7610dc510062da85c307f50fe620085bb07f13d7e14f822906190de61d4835b02123d7c1bc41e38b02078a3b0c71903c2090c058475585720442396c6770aed1c5e3b087168e571bc439682768b33010c01981b31fee078c38c871d0dc616640e4451f86f21d5438241dd996a140c28f827103ba400228fc51f03ba184c28d872b07ba107465a8fff200a37fc72085251d3e370c25550058a3610ea7ffc06d00e60a1c6ea8e410a4a0f1c72148eb81c61112395c51f03ba184c39581a711d53e761f984449c0f037422148eb8a36375406d88eb1bfe148c7008cb51b8b0a1c652c07300de12aa475ccb51fe91cae28f86130a361cac0d584231baa32946ff80bd19f240147fa472b8a3e077430988eb0e56069c67c81950336368c6bd80f5196a045c6e1c06f1f391cae28f86130a3640143958ca50a4e3fd4660472b81aa184c8028287040e082c0f8851f013e1bfc8038e071b863714390872b03663ffa803c0d50c264014143806f00e6077428d85270a4a3fd42558e9ea00b184412d86c691d723ac28fc6c10b6a171428f80df01b208f2800c4ff1265147e28d851f1e7704f40d84ea3850e083c347451f9d463cec28f8cb5016e057c753cd21032a36f2751cf3b196a184c751868f0c2e400410782868a3f3a9c291851f1d493ae62738eb89d4f3a7c28e8ea09d473a8c2918ea6a00716d42e183fca003390c2918e40999b17c46664ffd80e206c27afc7550e253cee28d8df98c263d7a0eec6130a3637e47af8df903ba09c413786c10b8a16d465a8f3b0a0608f4053816b124e3a8435b84db12793cee0ee827104de1b042e285b5196a105c20e8f3b124d3fde01985970b223df26fccdf903ba069c7714df983ba09d413886130a3610ec1ee81a71bf2110c06b80dd19f2329403c809b0df61c1c2818fd09bf30efc1e384891463193c34341dd996a184c28d81dd1fea3fdc72183c70886038447541dd996a184c28d81a71ffa077405d8423050e28c46ff41dd996a069c7fe85030c26146c0ee841d1bf237fa0eeccb50c263ff470881a70d8217142da86c503ba40046ff851f1c09400665a851b1bf3037c1438a3180de06c20eec61303ba037c0b58421850e082c11f41dd8c2637fc29184211c02077414381f1041e082c1038de11c0e370c6e281b3008628c40918d3302da08fa518c0330dde015c38f8ca50392029c2c88a3083bb11cc06d80d5194a33e4017809f007e1bfc37d87670e0e3f440ca819b1b4635ec0b184851a6637e416882d9072a37846e281dd02461bca7ffc1c90b2207927fec1a70d8217142da8e411baa147c7228ffb82d608f2790c5d71e413fe61d786f29fef146c2928f5f1ba93fd607184431fe701cc1434ff18bae199418b834c9fdf0a4416d460f8c1e07b42c44fed8b76173c11c4feb8bde3fa633a86b89fcf17c41ff4fe581f619727f1c1bd03b13f8629984aa9fbf041c00280989fbb19bc2b94fdb859a197216bc2d70cb91c9639287029fb31c8437f80989faf24dc28c89629fab1c2c0844fd38e4a) (ReplayFast.packedGroup 6 0x3c92047c25501aa023a759c4dd1d6543061e683e8a17f3c7c30e50bd84e2186a85dc64f0d150e7e1df839e84d709ac544850f15b909ae28a850b1525098e13585c504c542e62fd8250a1672c943078966a15f19b435a50ad839e06fa854c7e11f1615ba852c0d3197d428e1108094800f30b42018006a143159c5555091832a340a7f2c7530b3503f607e8fe4a11f0f94845c079017a026a841c5eb0ae541fe1e08074a0f71a0c77d50799e9a1e2424d507387ba026a82fc613087509061ee8380846f08dc2de82408e2f044c38b83929fab12647ea8786966b009c1ce438f966a07621acc02706b2045c239838ea0bb0d7c1de8380a0930f142554c158192305281fc07b0135001e3bc87770ece205400383ab071d3fe609e80d303613f7e2f0862e9f633ffc08b4f9d85aa1972756c0ed022d3216164865c800f001c04d4c33808a3fe2616c3ab08061092614c8151fbd0aee1e3903e856f0ad40ec408982220adc15d865c810f021c04485d08deb00c437a4c1587c6026a608c1331f1d295601b80d900e911161e3853f088928e6188831d0b2513361b1838684bf097c2668a5509b2136c51c425f9822133212ac25504be1742392c0e908ce0de204ec09d0e4a3eca609c0e90556041a378c043075e16043788bfb8e4e07925f2c029004a0e14038811096f701b4035838516ef00a40ec4a9f81d2049423188518212321424b482f80da3ab2414c443087a17941ff474596ee16045c2473b9dda1e8416e471d8e3a30541a58c288e3b0d1c1a48c1285d3022c79241cb8b921cea0d5c2ef2089047608e85ef0c9a1acc36586d50dae172436186b90cb2156c2af84ef070e06ac0e5823f212e082c7b6816305720434174884d0e2301240258fcc85d30354143825b04b20b6a0e5c55b0abe0e1c0d585c90d86195c32c864d02ca0294050816d04623b04162871d05d21c4479280e501fe072c34282d1034e25cc4db832110a11c462ad855f070e017c40f8829105e208c40b8f9d20bd072e38881210ab6157c1c380491e4a0394083870f0e4600540e58347215e3ecc5f341cb83962f92174c6590ab6157c1c385c90d86195c0258f2501ca03fc16982e90e2342b45be42e98242041c38787110e461d141748be7068e2f92174c1cb03f60ba20e5cc33209a07f40e5471d8462172436186570cb21f3c38e804b05a6422a3e7d09117ca30a41568b7a8e3b2fec118909120fe00543e78b8d17022ddc5bd8b750ace010c0d9820f0d0a072414390a70e3a1c7c12187190dde078c0668b8520922e1a3e7c7cf1f3a0f1c61682ad176630dc54f8c40985b2fac5d68bf1153f149483747cfa122068485482ad175a2f9407486851f6106ae2e486c30cae19642ad85610c9a08f411c8165014205b4851907f035641140ec87490d1a30345fd807300de3c947ce84ab01ca03fc24290731f9e41ec82e87cf211e0aa454f8c3e8f9f30340d08c13186630bc61686170a4e1f3a82ec121020e1c3c83c8f4d117b02fc5b141ab8cb2193415182c105c61a148508c0d214e2fec85281ab18322edc60180cb01d2010c45e4bfb874e3e7484341aba14e41fc85281ab177a2ebc5d884650086032c84141ab81d20d245fd8c1f008641bc0d588bc823b17bc32686b90b9204740b5823d023a037c2f7864d0d721acc36b905d0cb205a4859505d8b9205ac39dc23f212e08f2381c61717a90c665b9812517ad04765e685ef0c9a1acc36a86d70b921b0c35c855b0aba15842af86a309de0e1c5e8803521721c0c40a873b20ba058c0b68bab047e08f4598820b212e0a8c15c810d06322f2c17c8bcf0f422f1c02181f717b60ed485d86ef023a2e54024907d109942ee05d80bd050e096c5a950b58c9a1a3282ed0b90dfe1c342ad855f070e172432c864d16e642d40b2823f047a425c15182c10d0a2f5c82e8125021542e62ad855f070e2f4485e90b502ca42ea85acb730ab6157c1c38bd1179a19643268bab02de03a405090b9178a0b1415690bf17961a145ed905d216942fe5e682ad024607ec08387110e8a0ba285ccbcd0462428c5e48bc7008607d485c9045068a2f2a85ccb73175603a42ad855f070e2f4432c864d05460b043428bdb17ae0ed409288bd019e42e285ec16d21772cc485b90b988762f5285bc3e30192027a85ac567133542ce76e82c0a1630aa40918106a15f0d1c5fe50ad868e2dea845c0ff1e49421e8438c61076231d200ad08b002a2fd2855c2ad1f6542a683f8c4517ce2df461b8bfd187e422c84381210ace010c0d980cd1ef9429e0948121171142961a48b78a147172436186570cb2156c326804b058e3c9416082d301fd428683f8c45182a30a45d98b7d186e08040659045024203a41da82a3020e1c3c7a6804300822ff41698b9ca13f1c3c084509d81a23ed284dc0c5213301ec04c50978ab615847e35095819e03045b15093855a266a848d09116fa0a9c5ba509185520aac5f3508f97fa0aa45bb4f9d8a723e72846cc3f0a5e3102845c1fd03f22f82844c03500662faa843c3b9076a316a7bdc1b31ef5420e84186eea10b03140668b429fbf1c2c7ef50838e16042a840c3f5070d41fe0188035170141f606a825b050d2a7e2ae8c45182a30ec30b8a9ea0f3033409080310e1e3d341dc9078917b00c445e506585724112824c04d0b9215742af8539077e)) (q (ReplayFast.packedGroup 6 0x29c42ec844b1e6a2c7c1bb86671eda387c08081c108de305e654856e8f37199c2ec879b0fa90fae36b83ea8c2b0ddc3338553079e13442ec8f8b0ee21e643ea861507d10fae3688a711aea45ac89b8b05182e3cd458f8909120a0fac13c827b05de4432719c69f0ce2114c63787d70916054c88384890b8e0a5c64743eb86ee199c1f54c178da235d48b5901114e244dc5828671121224144b3831d182e0b8c80591051a7b0f6c1ec82970056073415f4c179e6a29c458f8377182e0bbc70f81d3050e01b419b83891ca1305e34f8337182e34f270fc6711e6134f669e8e331c3e04342668088a02335d4368916b202213942768b0514e244de2ec867105de0a4415f8147226d404636b86d104e245b41378d7522d629c42ec821b20222c7c333837722de2c141f5d1710436176411e8239012e0704553856f08260f343d5877307d545c648489050b760bbc882516f828e392489b8793046e1dc404b8f9aa2db1b5c4b3516b8dae289a8b4c10108d9459e1a08dd0a2cb0c741098300a03340647cd516388a619728b0c78f08823b627cdc4d11f35457e14e802aa2bb05f41a951598bf245628adc38507f107b60f682de860b0c741824deb868a0d2c6f5515988261862871d0e31c9140de18e8e289e2719f456d464589d6029c8a89036860b112c2fd82130d3217647248f130c7e191418251578c1a16223cbc0ef02210c1634c87910f2e2b6c7a985af060945561e283809c93134472451538be213ac0538f0f0d8605d40bb81d7039a15140868af307f20f4c794805f070945460d6810f2279453e1e884b49e2713441e78f12a06f17c42e29003206e1b0c8a740938be2005c0488093206e453e0e98432a29b16ec2e7823ea29700ec01b8236a29305640778178a28f184419a86c8a28b10b41c24a698bb217545344efd8cee3bf2592c60f16493b962f28ee4a03b134480e4f139e2639228a1c161047d366e6cd81911ad944d60e6823e9aeb1b4489a4cf59aea066c67a4d6f99da066c6b74d7799ee066c6bb5141868e44fe0c3818919b1335e0c3818919ad44f627580a702f13d162fc8f449aff061c6bf4f2b84563cac186513b8982130c32d85cf06193b0e33b8ec2a27344c430e4105820a41e289bc4d10382075c89b51358dae44d289bd01d163d44d6484890521fe2c14899c50f154d40763338377203a392622583cf096937667248e1f0692376287ccf1521f11e6e3cd861aa03b40742b7513188262a9a897c5b50b860fda896c3c507093b0e2f58ecf1d8615ca0e8c1d100550d861b083809c6f01543b584249a7b38e469e8e1f08c61a1471b4fe587723f92895c4ed0d7144a609c8110a24f01341cd802aa24b08240f751238266045a049c093010a0ff2890c44b0969447e1b4845c84cb0994651826ca23b07a4133426383d2098a88dc3f907fa00f4794400787ca001a761c1d11d8544662f386328aff181c318857f0429445e0ed824e9cbf087472f5115844607a40df51138d4e1f642208eb50cc2176c69d83010c8616b478c456d8bb619842b6511187aa130a887c4e522154436338879d0d193f2e2fd8fcaa217441c81d84c10986116c884c3db0055441e22c83d9097d3f9e1ea80a71fcd3c761ea8f1c9db7087c1498f0f039a087c34d8f0f0be2082c143803b00b219cc12a443388663b6a882d1050cb612fa882c4c3097e193c22c82bf039a40ea881c5e7043e08e2874c7d90b5a43a2776c21f0bce3bb2880c21b0bce17422ffc5ff0b223f2a87fc4e51d7543f622987e8a1f7055414c830c9f8f17c481b8fc7047943e66e18287022206bc0bc50f78d1e43d62a086349c13382478c4af1886e2bc2879d0091ea23d3a869c2991d813be63508ef8800f03240034fd5824a3f5204ec1f301391bc60fc86f0811304dc044422f8ab608ba7e0c1291f8122ae35088aa86cf01341b350178622405a85ec3ad21a53ace3318eb29f97175c85e45a98b523f2a877c60d0b0d43461dd90d09f0f01247c34c138246304a855c0c7013540060f990aa83c707e40f141fb83f640021aec55706b906de2ac81b68def156437b42b7841a0ada096c12d1d590aee2a082ba9f6707cc7d950418b6e41023dec5b70f79072e2db81ca8eab04dc3aa4fef85de3fba7e8c0bd1fa11e8610387a0904f00fc413503d877a40f2865c3c520b515d633b85748b830efc1b245b98b721702645c3bd19153d761888271202d2b0618b82710ad23fc214bc297219519ce7948f5d029a0c322e9c5d321de2b142ea85d90bae2b0451d8ac709de19ca428c12510a13d86053855b07aa1f341ff85d1029e054c1be8f60a02f0c7480b8a389e5b09f479650f1850a1d7a877d0e121862b22876d0e1159143ae7a987e50b6543a622082fca07319dc0eb8f0f2072088410e802b052e043416250e787aa139c26150e5a0ba161a36ac6d51da1438e7ad83028b4316842d38fc8a1c3146453b4f71841e3dc2841c38121060e1286fc041023e1bca86ec1f90ace07260d981c8a1b7012c0f5802aa1b3035c65f50d78942123a7dcc0e9024a3ee286ac5e70c61434e23a852309354346095849ca19f00741c040b181ae02c2866c09301221742865c2950055432606e8178a18f17942e8415782ae00aa862c5df079e13541f44f87825e3e1a861c6cf19293a5e3508e9684ab3b047758151029a) (ReplayFast.packedGroup 6 0x1f843c68f050ee23e2c76d81a52022232c46789af221a0a2c7cf85cb05fa05040a28143042216b42d882170c1e2bfc13c82e50346297c27582731c710b96331834d0fbe1cfc3f08f8b09ba445c52f4279919a2344137827904f60d3c30d879d05c616447a341a59db6041433185d703760c4c1a687e50eba1f6422087df0e7e1f843c687711f160bdc36883372022232c46789af05163e7c17e8141028a050c10885ad0b62085c64381a314be13ac053886104e60d3c1a9861d05ca0b9c0d081a502f610540b88057060e3262139c4eb04de445413541a383460d3c1a9861d0b560b94173841b06dd068e139827507da106c30b87d503460b9c1b7c6f30dc61bfc36f809906de0fba0d1c351055e068c7be43ed87d23fbc1f64c87820a06ec18986630bae0d343ec84410da23b6c17b8337202226bc14582fd0b5a08447cf8141119e1f943ae87df0e7e1f843c68f8b0992137452f80a710c2445c137825b069e0d4c30e82e505ce06840d2817b02fa10540b88057060e321a88bc0a70be2132411d81c1055e0acc171810108ce05c42b785431e8f3d1c57d5011820a198c2eb81bb0626404288ac0a70be2128411d81c1055e0acc171810102e215141fc860f1e4e322c2444fef86de026436f86fa9db7041433185d703760c4c1a687e11e0a1f6417b86d11db60cdc2e58fef042609c42fd91169db7041436886630bae06ec189834d0fc23e2c3ec8ed911a20a4403f80931db6297a835c1c11dfd218676c8a928b973b644ad425189423efa0ddd1530da241ac1288323124a172c430885d0636139488784c300420a6c88a81e90376170c1325153a0d61b44128831b0b960c8c492886110ba053c0a98f25221e1a7c14d81e90f760b6c22990328b9741ac3688a0d0da2172c835d06b04a1453e33882ef0d19388e7818e22a243134c890506b86363da27a3c66f0d193c9e327868c964b0ee437942518da209447938a0d229e1b441288f27141a218442e81050cc6175c59286a50fc21e347c584e522160a6c7a391150382073c77f8a1a9e8f24941388f4513c93c9e3f481050da23c9c128866314be13ac8a9915c9e4f094408286630bae2c9435287e10f1a1b442eb87e91f26256c13885fb0c3a104c5494edb85de387c67881c11dfe2bea128c6d104a2172e28789e484a3094408286630bae2c9435287d90f1e1b442e54eb1a0d631422e5c2991d823ac40a0832f1e4e24fa1aac1891a1909460828b250da2146c33185d70d4a1f8478282710bf61e3430e8fcb0fbe1dfc22587e50eba1f643c78edb04a2172c0c0835284a30ee42258741096a16c4128824f018607e48b3818906aa04ac091846c9db7198c2eb86a50fc23c1413885fb0fbe1dfc22587e50eba1f643c78e491db6172e33183170b9625dc33882ef1eda3d1c34645cb82820a6418682110b95459e22584b51e4e16c421282510ef200fc3794edb9db60d4a7a3c49322d12c9608286d10cc6132426e84d322a64574592914f065e3d1a8aeca0d1f26256a8a9d1530bf609c412185d70a36283452f88cb119e45741a687e10fca1e343ae8fcb0c3a0d3c1a983b90406103c066812703421bcc2a487790942109428a8adca2bb234418b8d75135d2c964928b251261454e3cd914f93aa217443086e4a2770c4c33184d3226344c42d951378c0a1e62898c7d91db311043c783131db1443613885fb22ca45747db50b3a2c21f62808c34d0fb211043c78ed989a63b62793c44b229d3c4e0aa8fac9e07459c71c485390a6109276dc1811c9139460dc82de9be306e40f74d758c8a3b6a592c1552059240e272815518dd16ae20f80c50c3a16ac1f647e989ca1e6e0aa913a8eb70cfc1a58df08e8703a40834741806200d4237473d86462b022e5c19504a10c16209896a820b1b6c36886d71212241418281050b962c14372c3d509d617c47f38e0f085a1fa48859107070a193c0e785728b971b4436b91328ab3051c18f8f9e86f710b488383848127029c8a8867109d6086c8a98f3f1e1e024c13c827b039a10cc03a8e0f07f20dec2e585c71e4e0a5c32e43eb8aaa3c4a182c6d7164d041636b83eb1aea1b448b589c506220a2c3358a710bb2240c4838e510a6a13945828105060a45b42ac8b1f216615542fa85ed0cde0c44145866b0ae61a340e082e3055e1cfc808875b069d156659287d50f361e8c2d6855788823c0a182c3cf0cd6176434c831d042617ec7ae8a39060a0b943a6814902963c143cc824f0aaa155c2ac81e50e4e1b92082c6d109ca2c141e7844b0a6a13246ba916b06220a2c48189070d32146c139827504e245b48868b1f216617b42aa866f0cd617642b9868d1d9e0704171836d055e1d0439e87430ee21be43c183e90cfa11a4237841b020944361e7844b0cd6176448189070aa60ddc59287d50f461eac37c87730f060fa4234846f083611dc0824e518da22714538910d160a35d4368916b1ca244c458f85ed0cde44da898c66b164a1f543d1876308821f0c18f9130a2730a6c88a513186220a2c2ec82fd0b5a44c430c5137921224142b981cf221544363688d7522d629c47ad89c4a0230f3c34c87410e7a1e643c782fb1c913d6e18f81471c923d6c7cf4f31881e0fa2592c591164939462ec896704e217ec51c874d0f1a44e2654c41321810fae36883eb099213942768b050da2)))) (q (q (ReplayFast.packedGroup 6 0x14544ef51899242273c87e8a1ca30f14644ef4a1da30e281a4f7c3c1074124864f78ee70fc21e344ef85190a06284451089ef012645ac65a8a1d124209c42ec4fdf8bc23f7c3f385710c5a3d5e7ab86889f03179c7c04f1f9e3e0c028c3c50f13bd461636d87e6a2bf09c41a94f7b8da212848af41f383e63dea8c1c3c5007a011c06a8f70a3031f541bb9018a2d3124c2329168a2ff04440b751738a9e05a42a34ff78026426a772c78d0e991bd607386f48f330f3c3cc45778d3e3b92008c0110aed3e8e3338fa29dcf198c77347d58cce1f52534c5d714d1138e36684e2856f06f415b47a589d20554186865122e61e9271cc0431fed1ac62ee841089c7138c8be8e390d6145f62da86c0a2f7134c26e8a5a851b09f4146517989ca170c25f5177878e10f2814c431200640a22d1c5a3201145d6225844915b9430636085c30fb910461bb84109aa711846a94411882243028b9c5bb0d7145c626b8a70a2df140c54e516d814e08da8b5c6d3192945a61f49167881e153a7a2c21305f917662ec8f44a2bf153c3d4c48f077e1ea28aec4ed0d6d454e13e90d486bf0d7c1c14f958bce3e528a2c5530bba1ad289bc36d0add44c62e183fe8d6b1a6430182130f3119d633a86b492f310744bc51178c16099a88ac41314f9442610d8266846716ec2e1862e845b08b411985d08b17181c2c543998c0e0e642c3467781460f5c1fe41d18cee0742880c5a11c1140b610990f88d6340b4358506b803241aa87cc2fd21d73d4435645778bca15da872c5d70d4941ae02d8110a05b193c25f4605842618127e4c32b0c06084c7e44eb79bc61d3e0c48d088c0b18141e687b68b4b051c2698eb70e9e3d4c3ca87e50b4940ae1e891368b4b1ab42d29120a047171411e501189ce40aa7f9c65b1db60f642634fefa20e442425f4fe782a60f6c263426583d209927bec5e704791f5e1ea87d69e8f139c7f34965862a25927a1c38707913c4619490f29313034c05949819312260277fc1551d811f1e26e87c69dcf137461e4edb8536457a767cfcf04cd3ab63eb8e398b861b02719c0d71a6936be2748fea931326cc20989889aeb146451741d185ca07426acc453098d326630390e51d9d321e7ad89b6919f233c4b9831714291a566ac8ea508ca3a522d4c6950b512c8e3018f1895e73ccc56f4a8382aa0892324c517150516be34f860b1dcd16a62d4864915b63d4c3f690228b5316bc2d44a8b89a61a92536ca6d0a3214445454a6d95f2143c54d4965a1d6164a467c313062226d2465cd11031237b244cc60b220121860ca8d1090531a743088f428f7f0f5427387d68e5f01b47f946e58d3a184477345cb9a22066c6c645ab815a34422bbc067007a00dc03088291f5d15ce31583fa88af09f420dc21b1e7d1056149821f04aa3c3c0e68672881b1e3c19743ed81fa43340ac42ed84363c3a087c291021e0bb4160436f878a0e221a7c37708d102ae18e87c10f7e1f2475e80ab0eba4432180c27106010cbe0a38e48860317ec30e42e5807a00ec2bb41d183a215ca049c6db01250a3e21881ba851b086c78882651f9e06e411d4273826e04420ddc3d515e5069608a845701fd068e0cb8e48820b13742698a5e8127024c368810514de09cc0d1410581261b440dd8a25020a137418f80930da204140d181bb144a06944e18663062616cc3ef87d9088228e44b2828b1f3e05042728c6f15de183c0a18b22834b041404986d10376068c13981a484f30ff48a283fe84e723fc48086e4834b2894189866314de13742d987e11f16177c33181a48423171c32e41bb83461b4404981ba83db0eec83c41bb91fe240487f41a38126041436886631606134c0dd89c3062e16cc3ec81a31db228920d1c6d1012606ec0d18a6f053213ac10f8f690d363b04787832f0416053487c41bb81261b440828b0309a6198c0dd8a25062644c20ddc6d10126068c53789011f2635d20d1c1050da2024c0d18b02834b0a441778cf11c3e41ac58e41a38cc6134c2ef86a50fb21e3c72481411db2434c512414586ee11a4249914e812706ec18f80928287198c34981ec8127069408286630bae06ec189834d0fca1d743ec84410fc23c143ef86d1221a050c0d1814101261394637821105160514307902d0cc61a4c5298a6d03db11241f54145901e0512049c3130bae0d343ec84410fca1d743f08f05221a3e2c14880928347175c189834d0fb211043f08f8b1a763e7c1448211012701fc0d182ef028a3db470f8cf1021e3ab40e082df03da012c0498a6b14da16442b641a389ca128487e88791c65051640886e51261050e0dd81050626198c2eb834d0fb211043f2875d0fc206943ef873f0f1a1cbc3b88f8b0da21374139814502860a3c0d1828b051a264c1e6827883470bf42d685b1042e09e417281a3006200cc15942e58b6216b4022803f1132104c2064279906a09e2147c1a509ca06ec082831304e6050463784dd1eda043c75681911b1509ce08284dd0cc6175c0dd8313069a1f6422087df0efe1f843c687711f161b4469d83011f3e191c144828d051e16c410c874104e609e641c899308263d1413a83ec84e71394338807f0d3e3cd470f8c431b5e07040e6865d1dfe1164479903a842320dc41d86e5130506960dd831f020a1b4433185d703760c4c1a687e50eba1f6422087df0e7e) (q (ReplayFast.packedGroup 6 0xe9c25183c50782186c3d081b10ca6190c8264653920219643269097025a0b02321c2032112160c09386430086194c5f78bed019a16043a946538ace06cc62d8c59019a1bc2321cbe10ace300a30dc5bf0b6e053c31886590aba158430d462f89b2136c522461b85b6167e13e81ee86af053c016864d06ae1a22016c02d234116562db85858b9208e21abc55b0db645bc58541c98786416a016c26f05c60d9c0a786130b8e156c2db855d05de16140e4803d005a1fcc41b800311de23e418b86db0d0a18ac2ca86a711c23ebc3f087e5116221dc3b8875d09b20ddc358835718ba3f0462d45858cb2156c41d88f30e8e0c5c18d85698ad21a9a0e4c1ab029e083c309855b0b0a1b6c30d806d074e09f45c180150c5e167c3d8871f23523b745e281c9178d18be0a7836705de161436d82e30b7e171c32c85b70bb6198412a814f04fa09bc31789b7142e405c4b1462f84de190c4bb83170c5d190e13783130c5f0d343f2875d034e0d5a30dd0f1029d16162df85b70c5a2f7c071875e86cf053c2df85b70c9a242448283670c5a18bc3a8868917be038c7bf4367829e1b6c1b389c5121224142b54583a0d22f122b5d14f05de193432c82c1057e04e42b5820b12020a1403a84a3025915ae32c864d058223fc7fc900b02ce056c4264367829e1b6c2e485b7054615ac82282f30d0a08e458b814f0c563d641b38a27062242345e6456b8546053c36d864d0d1a15ac84b87cf02722c5c7ac8367144e0c440d38bcc8ad7053c2df85b70c62403c47f4367920a242458e42b18b8e16dc8c342759622133c57f41a98ac2157c8d5414f9f9a0bcc0d582ef05e206a428d82e3029e19341b386530d0e1b5c04985d50b7e17242db855d20a22b5445888b5134222cc56788af17ea31ec18b86611fe217d40e287e10fbe3e2c3d6878d0e7e15ac2ff86190c360db41d9894b081e09bc13a823b056216142c181db0716099c1e480d100e90ac6321867d0562049478046538d0a46c464143678cb2194c2ad855d0c9a2c6c5658093100a129c250836715d231b41c68a9c91e30a2c18a82ae835346bc0d4459796f2119460c446d8b6e19340b586b88353053c2ad855d03522c2c82b8b1083533f346418805029e15742ad91b11636165c17789bd11e623bc0d58bf703fa124c08e8b1f1fe219943ef877f03521d7c2518ae920a211240a184d9054a11b20d4c55b11e202ec82087bd17ba31dc0d4841d00ae02945a551b183562fdc2b390cb18c546be08e86dca35b024c56a51aba0762e3a8d4c1a71615467e30b8c249f9b171c32b864d023a1a243468fcd0dba14d425f8093156629fc2838abe9f9b193461ac6890d1a128436e49018b9219642db855d0ac23f3247fc71d179a2f2c1a28bc88e072f6c3818bc8829f23fc0a78a2512022c762df85c70cb216dc12a414f829e30d408e8b1c9f9b1cec7e64c358c9a1a2258ec6dd05f7024c569414f829e0bbc4e1414fa33e047459382a30396411448088ff0cae172432c85610abe3c3c0508a6f0056053c264816517662c740b680ff05f60b4461a4b1d8ab62c742ed919f063e43e20a7cc4309aa2c0c0a78b8ea34f2fcc2b38c5ea34b171c2ad85b70abe0f0c8d1c3fd070d3fde5e88b3f176e03140908ff6a3430bbc8d0519f8626467a8d0c5c90b6e411411c519f823a2c9a174c0f505d1467604986dca3370f1c2214f9989423e628ccc5bd0b8a18ba7b9c3c71ee53f762f68fdca32f0c4c35551959db619728c9c6d10d813a6e690840b1d35464622991929ab3017c02d84aa9097212c26c884693c316441bd48d993c223648c889031ab1464e024804d0921223e448888f005535666ac85050a322a5a8c8c8d913c235648c7c5170a322a126acc15511fe240479549e191b2289428c89e091b70a6c32e48d991b2236c4feca130a06278246dc8d90d76278428a89fd231e430246cd1910a0605548c98d590b861b0436888d911b63caa8c9d1910a2a140c57086d10d82170c0aa8d590986139457051919122223c0aa8f2aa31f024c4f8507f809a41fa8c6c4d70d61462e6ac85c30d9139a67348d4908ca39f2399c6030e6530f626a8c3ca3130efc1d050f98516199487c42118d3e084426345a9889219ec2d441d188b2116c2dd81d0a30f028c1ff4ebf9dce3e247d147338e66461c31e8ebea30f3c6431c8732a2c7175c1a650e9810a00aa7a8c69f22c5191e32386410c760c4c2d0c3210b424404874834c97ff13cc5ff41d187b60742733cf511e89351e6a384671ccd07ce02181f29e5b179c79646058d3218128bcc50f16092a4e2818a92a28b024c360511589a63982704c31306423822889c50113b540ae28885171551290e88a8a42879b0f348a250298bb6401a80cc21320553ef60368ffc9f53112c1bb84d108dd3c8e07381191f513c7e1bb90191f453c261909112943b175426e8377143a3b9a654cf1f187928863978a1f81c610fa50ecf23195128461898fbc882b17c420a4a079c923c2477344158c8a10524fdc4eb014e40a24efc64f22f21b024e7c7e10f1a3f2a490c6bb01251efe33786091fbd1d4e3a9859c89c313b4857437b86f6287c2709187144113862708a1109c62872270c50313bd0dee1bd89fb2312284449089cf0f7e281c27a89de86f7462427f8a10837713840dd8f4720720dea8c4d18913f6) (ReplayFast.packedGroup 6 0x157c1c34b3f8bb619841ba4ad79906467c63b49098ab640f2479c46320d923be5fc8ad68e531ca423a847917411ca6634847f17490d9e0978f8e81eb012407a83a0812f10242058c66810b025c5e888f3012e2f440428b8101de06245af40978e52317c04b80851702171c32b85c90cb216dc0b3815b098e0ffc5db8c3711de0c344848367167e12c418989ca967f29740a389d29213242404b4afd8cae2b36024804d09192b0e5618b0f159a132c57e4b1f808e3b4a475c62b11d52a760768f24812f04742e385b70e52025c1ff8c5f0cae12fc12f40978e52317c04b8bb70962171c32b84bf010a2e042e486590b6e19340b38bd1186e0c3435c852114060c4c57b4097810a2e0404b8161167d025e2e386570e5212fc62f85b70c9a025c1ff86b904bd03be02380ee93df15742af91888e5302145c08729010a2e040b188f383022eda394c16917a11c5640a9098874315842af803721d109a6103825984b22e0a042c08518561c545e888f30e2a2f441348bb701d2021461581230742041c387872302020b045f5855d0ac20d0462687a11f66300a38ac08518562a7460c808518560d1461b43a1810a30ac1548c3684d3021408086590c9a09a41d082c303950e861348085020217242db82c1047909a6134815d17a109a60428c2b068e30da042c08504d22f441d08c1884d3021460c87290e2a09a440a815d167e031c04c807921b22d7a484c54518c5021639482690e16242459f8037010a08c45f58c37055a05745e88121020e03940738f2500922e7a484c90913de1c541348b1f17a204846144b1f8c9a04ec7ac85411637151434349098e2a038c39480bd197e2d7a395c25b1a691ca64f7872b17a209a440a8bb70e522cfc58d8c19027603a438a870b020e04944848c5c9637031c84c49ef854641145f582ad186d24262a08f588e572edc3948b3f04d2205484d4729976e1ca43958c3701d209a4385810705460ab48228bea8e5704ec38a80dd006e09a438f8125023231745cf83c71dd23e1c601820d13dd1ca65e88bb71f9e2f0a38ac2690e3e00c438a8c0300862c6c58f8c1903ea24245e881210e52090c1238b5f213a1cac484871518062c7c60c81f50086421c0188ff68e572c7c60c8715180600c402182690e3e2c6c0fa890917a20484394824716be090c67d472998b61ca4843872a978705f45af490984d21c7c38a8c0316361c2c40a85c70b6e2f0c59f815d176e11b40b58c5f07ee2e3c7dc890904bd2f0e04b9099013e2edc1b3815f18bd2c7e134871f0e2a300c58d881517862d7c58f8b3f17c301e404c4b1f84622c7a5efc2ad020d2f0e38a8c0304d21c7c58d89ef008e09a440a803b208a08c41518b3f1852426408c8bb705d22e7a58fc2690e3e1c544f78c029637316c06780c918322cfc11889ef986e40045f5471584122e0c1678c4d05a62e7c38a8c1904b22c6a38ac2cf189a0cec61b42698b7e172438a820905a60b3c58f8b83173e31341348185031e2f448528bb68e53185c630471598061ca438a82d118c207e44f781e1036606ac5f549ef989a16fc364832500591c5638a8b9f0232039c08984730aba157c23c847f18ba27bc62c4b9384b61f4258fc20f059e2e0c1698259189a2e7c58dc19916bd2ba602181f90ddd2a766318ae905c6193454e868c95d30b8c326813d0d192a762a18f588583196432682c1212d242662e854318c523e612d8fb491e70d2c60c48ef8b6e1934895483b817e032c5ac42758b9216dc13a47ad8f5a05ec0be8b4e8fe7011c025826c8f7b1934865868c8f5b2e540c68b5281df00e42b0855f011603bc01547538c9a432c34347458e8a2e323a3c6e918cd1ac63588bd28e3b1c741dd83b918e11c767dd8c7a8de3172478743f18ab6157c1f846e998ea160460346b1978e16045ed465387ba0e1a2cbc5971905190e038905a8c37176c33090a91cc1167e62c856717d9165e607858118d916166418c630ace2fda2c1c58317b515ae2e485b7047d14c62cb8c1e805b047401643a1869230da1b3cb3f07ca316a016c02d06cd09561888a26829f0c5c1898976805b0e8401b814f005a311418b831305de16fc2e386590b6e25dc41d8254874f2ea40bd8bc2874317240a785b7035608fa11dc5c90b6e08ea16dcb9316a2060c5d54275814208fa0a7c14f0aba158413a859f0e2216fc2e385c90cb216dc16d83a1066e1b0c12a43a1829e09f413ac5b70b0a09d401d8711029e16fc2db864d0d1218c436d856b212d09d685a827506af15048074275829e00b45ed864d0d1218ac827402d829e171c32b855d0c9a0d9c016868d0d12124c36d8357074e103c315861b0c860e84588900f17962f241a286a70fc61ba429884c9097e09d21d0c14f0c9a1a3434486db0c8600ec388856b078e19642ad856103b20b1c3de806f05be0e840d890588c8719340a786890c561c7230dc14f0c9a00b434483a70db61a34807814f0c9a00b434483a70c560d5c34690cb209a160c1a58be30ace30621d3c357029e193401686890db61a3438885bf0b6e18c44808133074e0e8432190cb0c35190e01d820b1eed186e2df85b7029e18c4309855d0ac2186c2cfc2070b3d186e82690871eb2190a1d0c55d0abe12141d043a7805a193434685bf0b6e053c318890102660d5c34486db0c2615742b0806d00e6))) (q (q (ReplayFast.packedGroup 6 0x20e06280bf01064214594808b165a43640bd8b2e81170314041808b210a2d2405f8b2904d22cdc0548b410b02080402382e9012d0806000855b0aba00ec47285671665025e0628083165e020c062808b017e2ca4842809702fe2cf204bc25b11b9020e06680830116025c61f80bb11f20cf462740838ac2022c05f855d010608043d08b5d049603d40bf8b5084972d740c28b4e840302fc04180a916c200040458b6b04622d542b3805300a22d5c2c0859b0f621c7c86e41e380963dc448040838106328c04540a98aba157c1cf408b90763f3c0f14085875e3d3202acc2f068e30fa000c0852196000200acc0d04620052000c00100aa07e485a808b0152000402a81fd216a0b4c167808b03562fa40c28b96815302a46068b9902f62ebc0c1818516ae01dc60040a985a62ff419e82d11801015685a808b0b9216dc6228055047a0cf462982d117520e9c0c18b6b00ef03543954055811642d40008055188a08c41a48c2280ab022c00a82cf05a6314c0c28ba8800342d404280a9011600f4000805520ca058c5de817b174a09d40e440558002092c634808b010a02a41f88c71019a31ec2ad855f214e2e240188c330dfe0e1c1ee83f5084e2d12000c001010a02a41f8907501150006042855b0abe194c04280a907e2022c2ad855f058602a404283f10e3a42d403b824b0002047c045812905c6190c1558201093a1bbc02a88150ed640fc12c8b8502c62ee212cc3f10d22419482d825902c601b4039842b080a2eb45a886130c2e2ec41348287175e090c2cc4691970e2dc421584050c2e2d346618b78893b047c045812905c6080402a876b09390aae15580848c8702a404283f10e3a42d4125811f011604a42ad855f00621bbc02a88150ed6109c840849d810a0fc45a18c2d1681109e783808a8003047c045812905c602141f8803d0ab6157c82d838700be0fd484282010dde015440a876b084a319c5a1903f1776026c845800116c611ec1748ba2840300c4019802f04022caa08fc11f05a6419a161d081210901de042855b207a022c04280a907e231d406681290e3a156c2af8c6b008a0b0c5a4802f0dde205482d838700da0f7404d908b00ee02cc5b542c3810a02a4155c55b0abe420212ccb8702c62eea125c909010908ee2df85c90aba158410481ef1dd20b3c0718d5084032ccc8328b3a8393012454e40a9810a072405441e38196031459c411f808a010c60240a9884e021204bc0cd1179022e04280970116416c7e791a48117022c125853d010a02a404bc08b0496025c042811f0a7a2eda08fcb67023e2d3432b81e30a8a150c5b1890916ca12244798b6083c7190c0d8855b0abe01b4161411f83920802045c097010a2d4c0e48bdb04b22f140fe803317aa0ee404590cb17ae047c5e487030d22033c0f1872121be2e541698bc71f660a8c18341e3819e03bc5d586ff0ef208ec0f18bd88477156c2af9081070e2cc41ee807b2155078e8658bd70ab6157c29486530855047e5ea811f01922cc40418ca2823f09645e28269178e06cc06a808b21962f5c0778bdb17aa0ee40fe8033008e00f42b0855f03c62cc4041802b01da2e5408f8e3883c72f1c0218bab17b62f541dc8bc503fa00cc2ad855f00f6078c377881520e60e1a0f1cbab00f62f1c8658bd7023e2e545af83dd060e0a8c04e408b97b62f541dc8b7303c62cc4064823b0116048c0928bcb23062f5a045c259178a09a45e381b300862f6c0fe80330ab6157c377881501162eac329903e811709a45e380d5011638e211dc1e304b208ea0f1cb7303c6049437441e3808e157c2b0803d010600ac0728b7317aa2f6c12c8bc50ab612740678bc904d22f1c0d9909d04861bcc08387090e32078c15546f396e62f141568bcc81a32f141348bc70366039404180d116e61d845e6870917bd12762af855b070e2f6c12c8bc503fa00cc5ea83b90de63d343c483f521962f645b983b917ae14a4231849c8de7156c02282aa8dd3432c5eb46918c9a124c34642598f7a2f6c0e48bd50ab6157c106904520ca0a8c5b990cb17ae0494213908100620ee42e485b7166208f40648c2915d209645e344278b8e2e0a161c3830b8e16dc070903084971d4c04240a981a63ff482d4097810a15740548c8b20b60f0c04b40a9810a156c054824b055740f45e9424b810a07245d08084815f1c0404c40a9810a02bc21381c9015208060b38169170102a60e48c75075e0e2c2df80a90b9215741008c4f05560b0c3a38c0704da092c49c42c385a606645d142ab989e30bc155833f18390aae6178b87007a19642ae864d05822fbc16182ab131a206c37482070d1a0f143484201970e19642ae85610c9a08043d087470de630bc1608bef05860aac4c646f38aba223406f8b87007a156c2af85cd078a31c41c38a7908c631cc2758edc840300c463a803f0152307484a82010f7a432c63881250de61bfc5cf86f505a22e8a5cfc55b0abe118c1c38c7307ba0fd48458b428deb046437a46fb825e06c2213c1c917a902be04283ab173e2f0c5ec840f0186156c2af905b070e0f741fa8b3100f2026c37d87050e0e1dac05784270486184c3978702978702142078ba18ab6157c5d08387170213ac5dbcfbd20b52e862e3816b17052e7e2e3840f010a13245c1ce0f16bd2e062e3855b0b6e157c8d14b5f8ab6) (ReplayFast.packedGroup 6 0xc944004011807a00442ed8c391149004640e80370076199423683f10fd61b9c35284c9229a0042236c2c30cf2200443d88a721e614342ae8607108a3c7444f442b8c0e161a213c5e7000500e6161803b007a0fd42f3872d084e1fec43783250e6a00e4189883c884f00ec01e85e70d4600dc8a5914d0ae6000a202c2130e650fd60fd88a887e30b0c5918f190c021ff20fdc1fb05d201fc1c587d90d460b0c1d385e700061b6c3fe850110050e9e16186ed0d46180c1d3821306261af21d3c8410bce140400186db10910e2e01e8c390d46179c00186db07160c5c3538fc511a50e2e4129029104107ee161880903f61f64220807f105a0af446c8511118d0af61958f4e83f73b9c0fd8871222a0af4463437980c201941afc28722950ba610f85e70d850af601e8f4683f723a40fd8870807300e401d914b057a09bc171856885cb076c10a404180821bd2152c2a508dd0b160c88cd48587018c030806500ce0342158c667195907ee2f5866f05c903460fd80d100ea451c15882c305d243f416288630a3221da174c2e90a32145446042e9912e145c43f42c585860b1428c87dd120613942dd85c7108231bc17c832d0282206417488930dae1ada174c28b0cd613742ef82e8858b0b0c8a3802d05f220dc33587dd120613942dd885d18de0a2c0a0835f120a13742ef82c486bf024c35b42f98ce20a447a842c3a28e0b0a174c31521d60bfa162c3150d5a1f64220831f05fd0b0e16185190a0a2222161c8970a062382158c0d100ea451c458851910f50aae2eb8f3684b30c8412c4275865a0a2c18a910084db1b5c7cc425989a60c4c78c87371e7907ee0688075228e07ec2888519110507ee466850f112d03468a381fb1136451c0fd80d08497012c02385cf0b8609b20fdc1fb0403145c28c888083f70134024849108a6078e2888519110d034602680490a1e14544688f0d118502a61de835e812f07ec7e98c1281170c9c18f892480a7177480d404f8106000432b86590ab61934045804f172a05ac0b3815d174e2dbc07f8b9d08ce09645a780c117362ea41188b971dbe159c849404f8116020c05d800106da171c32b85c90cb216dc326804f02ce05840b68bab17b21ae42628bcd061a014c04b8bd507ee030c1f08b5304b2043405489d305f223e45e740a9979a0c5c4bf84d312f5025e041808b009e059c029816117561eb42ad823100020db40b385830cb205842e4830d179a16dc326816d0d721574134825901521ac4086837b13720c5458c40538116013c0418167179203045a98259021a17242db82390cb2156c8328051858e0b7a027c08b01060004027815d02ca2dcc5ec846700a22f240608fcf16a501460418bcd16e6022c000836d0cb2156c3268231178a0b14068404f8116020c32b865901fe096412586570cb203fc028808b006e013c05d85c70c9a05ac23684c500a6030c06082ab0a820f1c04b823103c63b7c100818d177d0806000836d0aba2b0c12f83dd05623c940268745009a0004073846706f2207c61d82ad17d9025e0c68bb080a709640c88b5080a3022c01b80010cae19642b0855f0c9a014c1188051040203fc13a8edf012e2d945a68b5b16aa1194156881f014200aa04bc6590116014c028820104ea05ac326855b04623b7c00080c30556025c63d8b8917e2310463c8567055a4182155c18d1775025e045855b0462000406389ef012e2e2c5ba9071171a1184850409780020db42ad8465012e31ac61d8bed0b3e424a04bc0e7012d09d6041824b8f5a2eaa100c55b046200041b6864d010619640ae8bd716e62f145e682c508ca034615685831335014604582310106013c02886570cb2096407f815d01a1014e041805317922f5c5b980cf01ce2f540548bd3012f11ec10040538116171c32b865902d6057423684c501fe0964029809716ca11ec125409788e6030c0608c1d183e27bc23d8c1a80a7014c13a824b0186030460e80c7012d092e5ac8b610496425213ac65700a60e2c246809701822d34073820116c9096601b85610abe2c7a100c053000211947ea409780020db460f8b790a62308407388511562133c554408b8b9216dc11e820104b2025c05e80830176022c1348edd16a5022e10082750116031c4f782590106013c0298051017600041558edd17ae2f1c3588bd306b611ec1c987170ed200245fd42ab8402096404180bb1dba2e52100c08b2169031e32b82010919022e06380970192020c5ea813d04b2022a063c0bb04b23cec1e38259012e031c04180bb1792110c3158bdc84b3025c06380bd0192020c000836d0b8e16dc2ae825905860aac2a089ef0a662e545a98bc917a62f64134847f07ce1ac41ff8a4c8557032404182aa85870aac32b80a909210aae5ea854318ed096632b848b012e031c05e80830002096413a82e9074e0b0c5ca853b0e520aac5d343a7800215745eb8b65183e14ec134872918f230241f38a4c85d300041b685c70b6e0ffc29d853917b90b0e28d80c7017a020c02780530002156c2ae82c316a62f245e9826906b611ec3588393149a2b9c3b283770f0a125a161c0010a8a14ec39482ab190109d604b80bd01922e8c13a8b6285570f9c2308a3684eb02ec0c88cbf177509662ae855f0749092e4f78201877e418a04bcb2d017606440cd8b2f197e2ca2045c0bb0361)) (q (ReplayFast.packedGroup 6 0x389a20cc423083e106451740cd819a24dc06480c3191124de65080bd19e5033606280cd017e3242497ce21068238d2493cda319f206346bd49099b9e374c6b683b90081241669081831b2523d60d681af00e923ce6d481911b01202e137880b06920d146f048938c26249c449892e82271a747d840e781ce044a478cd990306349a042c045010923be1a28de491d734c40208d7891d317b47c648e5827a4122470c4f915251c961f0872491b70474278451f860e19c428f41f59c2a07d471348d384062c923a2c2990e89147e2418f9c858b0604005c00b032a0b12005cce303363572002c37308ca0014005851e919323244698cc707c232f2469c3e307ca3a52466cd051b5206346c048c99d2233041f38ea0918f33141f18e92918310242018d1c901f19bc40747bf8d9e1efa45ec6710aba404a458c55b196122ae2e286c09043011c41048a99ffe409a453c47b01ce3f522b4c28b062219942b44593863a0c442c948a59b6a36dc1f18c9a9143120c16f489f8bf617e42fa8938912f199c33589bc9127257c2098936911b22247b38a1291130e9c4e68417138d220e6d48dbd0c2e370243fc19d1ad51fce29385251d3d1ebe2de85b50fe51ac628184ff15111926282864883c7078c13544f389e623bc3588af887170ddc3d58783071516a685991968b3b19c4177868885fb0a2c18882fc8723112c1e783771f460e443d585230ee60fa21c8c37719563e8a0f2c66b051616a2006c5810b3a1ebc3b28719072200340f2487b8bfa1f12262c21d215903ce26280f3022121de05e90988ae70c542b9451f982a0f8c28f4873809606e43da48718ab619bc32e486f85220afa433c1392091218e10582be86bf0f1c1af485d815213341b7848890af0f3c61e84d5204918f631e9162909b0c4c4264205840a37c22c9c3531f22164a428cfad043e0a4c77e85ed03ae450a426c5d70d5616863f087d90fca3c14220875d0b4121262f086308f331a5c3cc437f81c60dfc221484589424612420c0dd087d1f1618983211e321fac75e86e70b6618f43e2483d88261ba2412c5db104a1bd22b8c5711c3520ee21c82850c6920de3688cb490633bec894482d85c61a3a412cf89006600d4330856e8e470c5c18989688477400415687230e1e041a001c0030475072600181c89043000c7b9481d80062c720d4c0030351206e001907e9033000c8ca481380063aea3dfc0030f7d203e0018fde8377000c0dd441580061052404c0031e55200e0018eda9003000c7f747fd80063fca3fdc00321fd1fde001910e8fa7000c69e47cd8006449a3dec0031d8510ce00184328f6b000c88547b180062bc23cec00322091e160018f868ce7000c3394779800640e23b4c00321b50a5e00182968ec3000c7b0475f80063aba115c00304551d6e001903a8ea7000c77c4747800621ca3a2c00311551cde001884c8e6b000c3af473380061e722e6c0030b991cb600187cc8e57000c794471f80063c9238bc0030f691c0e0018ee88057000c0154075800601d237ac6610fa51bce36d85468c1b116422983a483df184430681ee8ddb000c1e38f548dd3177c654428d8bce0a3201cc28b00711b0e09a8f588d730c5487c41f3806607ca358c51b17fd1a9635d914482af1a5c80c40918122055a348c66511e119de2b088da8ca7199c7d4464b8bba4602321c5dd1e3d18ee2ee901c820f0464083429d81d242c20d2c29d0349043e338810e8c2b19c474b46018ce2402a2f5c67120291696325864d0c9e02222d0c32922190a36305828c8b3f198c2d2459b8cca25922ccc5e11931161e34b86148b071d6c781457f8db643da083c0e7020d15ce3738ebd051640242d382fc8ad319ec2d045318cda3cba267cd97031a349224ec49d099e132c456449d9142136446444718cda1ae2236c5050a32222a235c05b00b206c2114c8d109ea226a0d9c4cb1169055e001822902ad025e0d98096884f034c76e408d900e02dc0598443087a023430590c6880b00bc05e86e287eb0f1c47543f187620ee474742bf8ce20afa1d3c41d082627721c5c4710c7611aa1bcc0030866383a161c00305850d7e0018f5685873dc4344407f85ba1e8416f4067800601247c240658cc6134c675912080c7008c1eb867720a60ffa030c5b50b8a08fa001c07f000500f64e78ff08073199418a902c806f19948724003800600e2008c5d71e21000e0088003074e20da001c35f0022000c1bc8904800700f41af8011058600dc1d3802d101e22c403088770bca000c44b86db071623843ec84f50882233451c83d510ba3bac30f83fa80c30c5c008806500c60184033803d18723dd42ed866506be137435685e70fc2000c3b886db11c2463444b43a786be0de6367842686bf0b0c030806522961b54143401185860184032801106bd0ba633686d7199507ee1458fc88023004436a914b0bce000c361862b03f6087c42b41fb8daa00440fd807f106107ee0fd82130656180c008828b062228e47e4874d0cf23c142bf88f480230044309803883f70b0c28c87fc80770cac202403985860de2008c3f500fe00442ef81fb007200ec1f88a110bce0ba4361821f062e204a174c1fb07e200ec00885df069a1f6417483a687e3199440e403b83f60b0c40040398642179c1618325192e1fda008c1fb00720fd443380110586) (ReplayFast.packedGroup 6 0x184c04d842101b63712478c189030e3382466c4a9196a036c143820f11e1108604d8421078e184c06e80a7087d1086028809b1f9e1084062476b87e61daa210c09b01b2014430988cd0842083c65a82868843014404d80d91e7615040ae8fcf084223cc30b8d2703363662466c61300a204f404d80d91e7623c446648c191823a6a478ccb5094e23c44c68a118ca20b7a466c09b01b23cec2a0815d00a232d47d584210b9623341a286171cb925b61e385411c0d25a606180cf1a09242641780dd0a9923be6bd819b19f12396682819f1c751c161e38a1e81373db404d44219b26066c69043e39cd60f8c65b409b87e2014430986c101361c141e28421196a370c89e84aa90cf175c85f91628e0b170c2da897f07f614cc41844218b8616d4210882f11ca2a22210c5370a82400a04dc0510d8a026c1f88613084232d436085b50b8a16fc34e872f1b8612ac272823f04161c144338a111f1a0762433c0511da91eb61e78064884301441f886c10b8a16d465a86130f5a037c21047ad8e5e370c50f854d09551dae299843a8e0b0f141b7866f12d21a221f8c051163e1b0204dc09b02dd0f5e441818107ad0aee309843b10cd026e02886c10b860fc4327866f06de131c65a86130136037c030c287041601820c2c40b1a3d026e0288cb51f560aec70883a312da0614441851b0a6e01ec2c1809b084b065469043f180a21b042df86c507e210940898b9302f910961f881710e0a14cc02884248e0b014465a86131ab220bc382872f05851c16028861308760fc4212c6c512120f5c1688a2e87e3014436085bf1c220e8c65a86c50d3a184c15d8fab15ce146c2538537035e044c47889090b060614441807b12d223bc04dc1850f5a0f9404d87050ed60fc4460842492d3386c642490980a21a22482c1871ad523c625389088207040c7db445d852e3b82062c3d711e225a430b845c817f02fc0628c92906320bc8cd47ad8192033c0618c8c88bb24146ff42f58d0641ec044883108ba0bd400e873285b71eb416d49d38be208f24dec6171d1926e6053817092ff16d4898496d80a23e5c433c4f110cd24be6818da7031a35f2493c3471cb52426161805d050d23be6908dbd031a364a405cd871a1606346d644cf899e36fa211c80b084505fe0bf8da31af6063c6f94185995e332430b8cc082ff05fc6dd81851ad505fe0bf8d3891d734fc6ad86171aa9219e12f85839d42391430b8ea8830734fc2338e3c82fb249c0be8ce9030635aa222c271217105f60be817b19c1106606a82c287db34cc1a58d4287af3b8c6ea438f9b62065468743618fea131a19fc5b70b8e0fda176c33f1b9101562db85c707fd014602880a700a903fe32c865701fd08be189896c80ab0144342805502c2059c7e7812d1585015602886d1105e0d840b286850d96184c222867f05da1a7435f822f15ce32947e78055071e23bc20c897f11d50d8602886d10d0a184c33f8ae7194a3f3c1b0838fa28e3c521b0c8ff02262b0a176cd59194a184c36485c30c223c54573892f0b06224c176816502aa1e744468ae912f10bb6309830b098e223432d8ae91de225e202ac133022e044c0128601071e0152117c36f06c208ba028c6d10d3a19fc028813910ce12ac02f83c705da17c41fd85c7229a0f5c1e988311df6073401542ed8c2620bc6528b2b105e014409c84ab078e017c365867f0d0a1a745928b23022620c40d882ed02c61e7412f89b911de26f430b8d7e85db23bc51789d31b35014641786132336184c4178ca50cfe1a140288ae702de0fb41438f4105da0b0453c43ed8c2620bc652890900a22b9c0b78eb90be219fc34e8b250d360fb2028cb290d0a2b9c0b78c11105e329430980511657451c143405191d2014411b4b298d0a1b2c573816f02f213c460884bb02aa184c4178ca512121a74865836f1fba3cd44588cbf045a086c477888d12f2224c7ae91410b252b0e4bf800a84af095c14349098c220a1c58f48eb921226e447584671bee373430b8df486c30f141b04a798c221a742f886e507d9160e12f84f10b0626e20f7c1b903dd28be53c8ac30c2e061c5174ae7905e3cea544d19b07f5160e2c18ae71cb126e65448dfa91df26e447740519eda3f8c02849bd937a39341a48e24964b16dc2e4823c964716ec7624b1f8b6a408a1d1c3c10745044e0998112963b17c41fe4b19a122369a578cda5032a34022c9c2710b252ba61388311206d2b9e5738e22925f37bc574892e95cf185c5734ae986960d0c72943058e460c4c18249e192ea0c4c4f040558f9e25e402a8bd4955319948b14a1180422aa24c0c38f1fc628424bcc6131302105c4bc4ae786860d2c72a4ac38302061c6b443f187560fc2554c02502b103fe07f871e953b451c84e4a79830229e2544cdd10c2e380a475c8eb1211274e30b8deb13a5273e0c48cd29373273c72583491c4123ae6fe8ef311d626e2477cdcf11de376a53cc1871ac924264848d2c945f06046af4a118ac21972484cd290c2e34c2475c40f11d6185c48449d39b8e185c6ef49cf868e0d2c71549bd9bd60d1c717470782a200aa202c4050e0e3f424dccdfd008235ca4c6c04b040e01d2009c03f002525fe8a08cd692f7034c37d49699baa34140c18d8092cb032405e8d20927333045f08d20926f42dc04c80791a31108e6ea8e31068e))))) (q (q (q (ReplayFast.packedGroup 6 0x15aa16dc1f702da05842a886db04d30bbc83283070b9216dc1788af705b609a411c4af78b9216dc57b823883ef07dc594c1ab0ad52c96000836d1d6240aa0fbc1f702ca15221b9c37317150106027800106da31145be8be7173a0e240fe804083ef201436d80010a362c640d5859503ee2f5c5b9906f175507de592833d03ed2c96107907d05a2002a58cc00118822df48378bb295ef1964170907d05b50c668538318800b000463c8c73171600145a343b187620012578c00118fa0ecc0008c7d18ee2e440028b4a94fb143c53e41f7800231445bf906f176905ee0bd8ba683eb07dc0fa4ae987e6411a0c6cd091b0606346d5408583f202120efc5bd03bd026e574812701352ba66ee81231a5d2b0e327848a8307060c20184091a352a261188207037d129625284a300e929e61be840094870edc24d4a2f945e28ac20e8a84945f105c7d34a1f88ea11fc6c44a118cde23a41e2868c93f327e42868509150927e6547851315b127b60498abe90af050442b49e18126252a4e7c093148926f60498a7e8db31b6417d49b99dca0c02222c213063a11124cdc7330d0d263673784791b09055e2a9815692db198c33089ec92130f6c1ec824b00551066331841891ab182c13e9118880b235401c403f807e1012482c5bb0b8618b21f1c3e31cf123c6327868887470e8c71d48ef8a42367c0ce8d5c83ff430c65a8ea283ef07dc0ff8e12801b07e4006488380e201a422147f391de1fcc44148ef8fe63802040c07b0102324a434c0e11db9135e43488ad10d2135c43a486989b2136c43448eb84920cda473c62b1b85238623886dc91ab175c76b48cd963e435244fc5bd0b8a18c2441c5231bfd14860c881971ae10bb62908de305da375a078c68102623ec2044c08901e240ca041c08301de410c5b38be1168d0e261c48e688c931924572851515350e266a3846108c635121c3c389070e01cc5bb481388ce355a0ecc8e903b11d861ea843a86ff0dfc21d472d8ce2404a317c29b05bd08d611a872c8a5f18bc8b88ad48a53198c33086651335149602a825e8a3b14a4297428d9d920a3215dc51d11050a3627988130a4a0a3436e82bb113e3a0a15dc7610dba227c15d864915c90aee73f82bb014e05e409684791b190aee28b82ba913f3ce4467476195c6145c58b4525851a1b7444f8524851b13cc40986b1051a27e428b8a16851b1ac4279828d0d620c4c3b0428d8f6a0084466828d0172235450b88dd8a32277246ac31f1d6d233610e83370c1609f47968fcf223914be73e8de90a5e39da295c435085e01d2294c5290a5614b473a48a3843a00aa290c52106760ce46e345219bb20d146e5451d8a3a14846f345299bce14a46f2489f8a3a148470045259c0a149475248839cfa14946f448318c3e20c243dc5bb0b8618ca436cb9311ba18ca1f0c00107ce0f845a1405580020db40538054811b035c046484194260c8458a48318c4a17423fec3c70c610ed600083b5075231aa2cdc3290b351f4e45188d506ee21b2140c67910f509fe13f828100e91ee6141828500e91bd627c8503151d0cd619a8ef68b2f16ec2e18630883319944cc43fd863a3d120abc6f50bb6055c3f043d795a628945818a6f1eb6270a1e9c59711cd094e12983fc858b011c20c4185830a2bda129c3d322b50926129825d0ba109161eb8d768333065467741938f7209141248cfe831f0b140cc818f032633820cccce9033235aa162cd171b1e06346dd400b858a002c0c389ce8ed73f9c3fe47619532146458b40a381463202382c8f111dd028e0d4825e80c7028c031428d80420a3212bd13f1add081e1038256858b050416246b18a0a1ac235bc3131e11039e08c80e68ce712847b143f58a7e0fd22f6c12f1eb1160e2319168893b17b43b042758cca09d2248c6710fa510962e78672884338ec0cb8da887e338140c08dbe87af061c0c48cde874726f4744438f84be320217ac1810312339a15dca6509ba2b220f7ca6d0a0a23820c2c50f1531022e191808a8227127445188df09a62312062ce1b20ba124204dc1211a81025e04b8da3032235ea04bc181120901460288613012e04e4096809b022603120c1c1851d31044e65a88cd0e5e12aa062c0510136025c09686c10b7e1a742e285b5047e031483d8754818b1b0410581ef14221a2204dc09707e205b434e809700a21b042df83f102ce3f3c2e1861302c2242404d84c310620bd4211409b812e04b402880c4812f060c04d84210266014415d86c5022e03dc07c8c11196a4274309876b1c220e8c264869d0d8221c42df81130cbe19c433686831daa0b641eb826f0462227c4608097060a2784790430593c60c444c842bb813605ac0c1c2bb0136060c210813300a2384434e86130d8a1b047e7811718220e8c38285b50b8a170c2df80f71ffe130c35b830d05b208c433886831182025c753838f062e0c121c7ca4313c62a445198f5b1321025e7058e191c9e353404b8db28307060c15dc4210266026c028869d0c261b0408b8c11004e03e407b8871225a44bc4b689b883071084099809b00a2384434e86130d823f3c08b8c11074616d42e185bf01f203dc35b84c31ffe21c4338868306de0aec2538841110623ac2c188c1084a060c7238e5d068a0e3a0c1c61716322bc40c182a91309108602884210c26026c4668051196a) (q (ReplayFast.packedGroup 6 0x148652285df0a4101960a3866305160c5435680650fb216c42ab452d944a14960a3831300c914860b689f48a3f144427584ed09920fd47c9851f14e229bc49886630bae43943f0878d22ce0c0228fc3f509da44cc14c8f6f140d132e2878a3484d31d1c134449d905a2b021fac50f14fd0fce338829304d21d4c223885683cb0c8418881e487c3287c4c643d381c607fa1dac95904e22c0216bcaa304e224f2108c21f042103fe28c80fe8003000416b43b180023e721d6c00111d503c600080f087430004418439380021cb21c8c00120650226000808884930004124438f80023ec21bcc0010a3d0dce00088a8845b0004116408d800202321afc0011fb50be600082f8811f0004047435b8002206219fc0011ea10c6600085ae85b7000486642c5800220a2161c0010dc90b060008576854f000444c426980021852043c001010d03f600080fc846b00046424211800218a20fbc001191d078e0008ccc839700042f541c980021ce20d5c0011df506a60008eee834b00042e84199800219720bfc35b072505ee8b089f4806f439401b8663132d05b618985a88273182c8a94023804600a41ec8716823f1dac108411d80020be44c840ff8a2e2a0207ac9cb109a24b2077c9db109a24d2072ccf50312061c66e40d58b860f6c3b48588819b024c55940c782fa2e4c0bf404f809e23bc0c38d628147062c477409b8136065c0c5819f19c5026e04d81991b3d026e0c0818919c9020e1d88d4e80cf196c3b5404189960102016c69f0059015636686d8809f060429040138bf6004a020c667072100d62758378805b139c24e4015875a229a009c31d1e1500361d7800c800b04bc8064003947a2cfc51f4001800600040028543005900160168005002600042df85c70cae128425f86c103c500160008659000600140b581690a6e00d47e180028003004c001846b100a004c57e804d0092000c000836d0a7a151419f8014805b004c2358002802b1ca416d4013802a000c1ab8012802b42d400a800310d2004a00ac0130006193458d4013800600b40208013002a1b0c1604015805a004c00a81a900020db419f85b708e2207412f8659057e00041b6855b188630c463f8bf3234e0a9c4ba89ba808300b400a85b708e2004c0d4800106da0cfc0204013805a00540d480130d0a00041b6833f0b6e11c41c7402d8b7e16dc00180130a86129c0d7864d058618cc360802d094200540d48ad713f100560018013027a14dc00a4013802642d2020c25f188630c41a28c20806b3bc40e54013800604ec8d08f59002600d4368802d0082453c0e54041800606a40b3815d01421c7c07f81a505a22caa01ac00106da004c19f85b708e2028c2a38013800604ec009853d002b3d640024013800604ec0028f590006146c0b4816b15e100162db80030b923fea001c0030e22001400180c7000200d41b685c70cb216dc02a804f0272026c2388015057e08c410583ff0dda421c0d4817504be03bc5ec8c7f18622d9c04180cd024e080c0094015800a010406385c9212e019c04d85b708e206a402a800300020db419f8014813700140278003018e19640b1816d01360afc300820b0e6e0354252812d018e000c480409b809e05b40e5404f800a010400180c70b920b0402780679e1e0fd2027c003018e0b043e7865900aa00041b685c90b6e15742b0908700ce11c40d4817302f2149407a873b17e6026c605804f03e5019e0338003018e0b043784067823a015427886590c9a195c2b0855f0eb6084202ac0050082000c06384a10a6a0154096890080ab05cc0bc80f51201010632686890007031c002864d0d0a04fc107806720ca01041e380e300060d7c40d800106da156c2ae858507a5010602a80050d0a010407280050d0a16dc32686b30b7e010402a800106da0cfc0339065018e171c2b58161046a0e3a072cbdd0b7e16dc3168c8318ee3204296904a80ab0154033c2ef00cd01060028685018e1934253804080cf031c84b80050d0a083c09f856b01b603941e3882100ce1c12072c0c7212e15ac00286850b7e16dc31680c7212e083c78a8f930b6e1934359800106da156c6248b9117ee16144ba82ad1375031e00280c70d0a23fa063c0e517b901061628bdd03122db2002c0052169005612f8bd918620d1c6214005800a419402080c702ea031c00280150b6e11c45c7852517b22efc05081c902f5031e002805582da2bda002c1ab002a001406388050b2a18ac02a843a818f031c0b28b2881cb039461240c7818e05ca072c3491891031e0b7811d000a0fcc00a86590cae193410884f0800b0054000836d0e3a047c19f9055018e039400283e1147611842338b8881cb00042ad87d3035216dc1d0847101ca097c1b98c78823f41dc063801500020db42e3855b0b6e15842af816507f61f4c3ad88da818f41dc8d080150b9219641868b1902de08c4770811d119d005685a8269002a4194020c1610ad5005628d8319100a1b6c0fb91a1117609a436b86d1005a083c071828702f2171c32b84bf000200d42ae856101ea08c402780c71f2627bc08f83b50e5201045758327164a1e8400a907918112cae1938b24917707dc3268b2a85b700042ad886b113a0ddc45d4269a16a201436d826905b52cae29c868685b720140fb853902e507de85a81f720ca0b6c2b54af7a0ca) (ReplayFast.packedGroup 6 0x156a001c4a10db634dc3278acd0d1e16fc17384a10db634dc3278acd0d1e083c00181310aad000e36d8d370c9e1284566868f00060e642de86db057d000e36d8d370c9e1284246825105ce19c432f826d108a16bc2dc8003061e1704108430f8db634dc32784a1159a15742a842e789421b6c69b864f159a1a3c13688450b5e172406f86710276083c32f87b100ea24141cc87dd0006087c3288ac30a8e0b440af830e8007000c2888a5c80071c8c00182e714b2147c1ef4003864e000a173c4d305ce16ca2e4c4a10db61a3c31a85c7886e10e41fe873482af45ac2d786db10f2128434785c713aa16fc136916b0b5e29c436d8d370ce2260c43c8317148a211453584a10d1e173421b89051f2a1f744988a3514be04140ab45c7a2d616bc48184cb14bd16fe31a84370b7b10e439a45298bbe14a435645b789420ff22d7c6db13f516a623184968b430e4c14888a08a4f39ec2938dec8b330f0c7a3843a8b2b128402845918eea0e3a209c3130b42458a1fec0490fb5031682e80c50946123a081c31d02060ff2198c41313d63da48708ac908260cc44f5453191c242ba209d0ed228e14c456284131332072c14882ef229e014424084831c3e0b7c2b8d0ef040914c68708ac90d9e104c2ce8998882743b42988ac50622104c1458f97158e3fc43ec844107fa32d44a145318daa2b1c2e990090fb20a2c188844107fa250c2098cb521d9104e8708ac90d9e174c2c88ac71e22250c8708ac90ae20b0c51d8ac514ee104c29845919d9a15c655a81470ba60c7c2888f9f15923d4c3f290090d962b1a298ca770bf20c44151841910ce09c48a38942849f1e9427485bd0a6100460088a51049e1b5c0088a5109c2093a008c24f0b0a294c2b886a3106e00422b8ca2b049e21ac3fd85708b0b146451543d78db630e443887e706c645521a9c0370a91093e127835314a63e0c8a3801086a7141452442e589923b22127c3d7149100464e4892b063a2944189824f1496176c17286a700761f94529875d00220d4c0d38a4885cb24ac2ed831d04e2293c17290f312f90b962ed83130076294c367859c849f29444e48313125621ac337824f04e2293c79a87bf12fa294c0fd86790b322932127c313063a093c17182ef202e25f215ecebd0dce18f41fe424f8cde084c346858514a600ec2eb8f35149e093c15e897c849f180c3a68f531e0a1fbc799824f05ca29322c2c86b0f7e014452740118da232d4495858522d6138c5278ed514a201444e480111e7225f22c2ca2b0ae3143c52343d78cda0f5c7638a4687af13d45154269839a09a207ac29501e90d3e31081a48327064c71d42218442228a04bc55d006e12a4250853509ca025c1a78ed501fe0f5c18b89a70a1626ba1ebcded0302061c6d98f8f1b1903fe28880fe869f0a647b681631d81025e2ae80370ae214d425084eb09ca167404b8051069d025e19b83d7012e053c0458e64812f132428b8511012e27da2b8c55d006e14d425084e50ae1160e6c68577830e37b22b8ccb504d50f5e4fc83d6869f0d3c56c850f15090d3e285834e8ad7177c2ed8a668ac319c41c78ef68abb1574051c4a109ca1582027c0a3009d1586861826b84d603fc2afc51104d5157636d855b8a9e10e421b87350d1d08be18b822e8aaf1ec42a7451f8bbe176c52b441f854e201c64e42bf8bce18da155c947121a0c5c1ef40f5839a0afa077c57110e1025e04b867b0555025e2fb87c480730cac35a863f1e3500de27284eb09da00dc04b803916022af452e89211daa32d45058a9112b202b41da84450dd61f242ec4039812e00dc35d84e501de2aec04984eb09ca296c2ef84c91daa32d45048957065200e479c89aa81df1aec27284c901de451c7c180930a3d03be65a8ed509ca13ac26480ef01ea107c28fc9e9093b21344a0441f8cc620f450e87e712a90d3e28a8a8e812f00dc04b849d0d76024c276834f083d12762768a7c883f142c2878a86812f00dc3688097006d0fb62878a7a812f13ac76a8097069f38443628f7b05a21a3a173c7d90a1e3b644e34097812e0b9c50381470a16143c4ec42e78a1e142c51540978a16143c539403789da139404b8037160a07b628c8a90806f025c27283ed0a4a0fb404b84e509d6146c2648037064e14640f6860f01dd0aae426894c83db17dc28f851905562a3201bc4c9064e07b43f586e721ca398401b8663093907b628b8f9309923c6c79985190c8218e487287e10fbe1e343bf8a750e8228b444289350dd23f2c20f914f130e2b0410182e703da0d3c7f2452d829a1c1a292c519151d148628c8a748a3f18e433187c513d112764288ab687db025c27289ed09ca025c1f68b0309ca1324506884d12b60c7c55f84eb14be3b9c3ec84410fc21e343b885df1e7226bc17e85ad0b62183c57f854f081e18641f4859106da23a457d43ed812e13944f684e5012e2c0c7c98f3912b626bc191849c812f144404b84ed235a0fb404b84eb0992024c29043ed812e13b48d68097012613ac4e782fb09923e4c4a583ed0cca19844d0885115950fb641e89bc812f144428f84eb09da132404b8ad514e2289c7ad8f391389025e04b8a6f13aa175c0b640978a42177c1e7852d1e72177c1e785250bbe0f3c4bb83171fe2281c3f087e5028206040cb87710eba025c70083531be60b44183858307d9))) (q (q (ReplayFast.packedGroup 6 0x324c08387090e1e1c4c3b287010ef6068c0428d2308f6119424c40858a82013468e83a9009633fc6ac8d2708e616040bf40578092338408d8085013e33f43a480cb192602fc474804d1a3a012c67f88271a4e07e41d7805707ba0452065c09f19fa08c41a48008813f027c668808520d5027e0258cff009208ec6704085809633fc0248ce1013e334404280bf01960024118823b19f90216151804919c2027c66881070e1e00c408d804d1a3a012c67f80851a4d027e151804919c2046c0738d07009a34740258cff003a017c15c8cfd024e04846498fb303e61c841d486ff1a32090404f41218092068409041278342012405f812182c205f2073c04919c20484094812701ce3342093c127009233840ad819119d1049e0938cf8825304a466882a91a2104a6151906a824f0d1c6884121809a3474024847f19c1042e143800881cf3c8c0734009824e375400488f301db049c6ea80090492360205dc0d91e7502d609683070087120c1c9402f85a2108a004c02f1a7e00c4097800912f6209c68280430df6403405d80d905a239046578e27024603b46d4815f1c8a423c05a86fe81db00244bd86fb1a0a036465780ed0dfe21da076c02f1a7e010c00482d11c4e048c37d812f201a390405d897b104e00c405ac8d31c8d010e004897b11c900be0858e27184e03b4090902702ce0de40b482d9195e390c7228e1303ea04ac021802f025e002437d900d0176034c7208d05016a423a090ce3b0216389c19c8e308217056c09440098352360400481211c8604ac713810b02530b4421041218216108400481a91b02128409682d11a7e048c713410b801206a46c0810b1baa056c69f81231c4e0b4485288e482170484004c1290012390c2a08e410352360408584851c7e100c1d5804504a2391428d81e11b52056c69f8031214a25a447282d105b207d41088e3683c306a46c080091c86042c2428e3f08e6150472082511c8a146c0ca8d05000e3f3c657410b835236041b38da9204e007c0ca89891a0900260d48d81001234fc0968251001234fc0948493041611cc28d810b092e0ecc0f6410b84a2056c1058e451b5212c428d87870e36137c0b38caf07ce07b2004c129021609447228463092606a46c0851b0a8e391c1dd825d08e62a7c2d48da90f161e1c16887270e160b4c71d8e1303f2042400481e1200a090c7198d0484bb391c1dd82511c8a06a46c0851b06ce36a454f84751c7e0efc59a90268217094472284631c4e097408582a91c6108461f2821084bb389c1288e4508c6146c389877b21a2391a128c1a91b0213ac0938dd50a7614dc0af816b02d239047218da9195e34fc718807b024a1084128870f0e261c043bd8c151c7a417485e8e3e84a30a741688e26835304a40d48249a14a066c682421182ba32ba105ce451c8611840f6ce3d184e049c6ea815b03da3604183839308aa45cc21083c30f0a0b440eac38503aa21ba0f6c1271baa056c0d4c1911b5104a66ea8127824e061c6c04127824e0684211412783160b4471d4121984e04a4093811b0242390c7138d811a7e03b409682cd0b4a120c0cc41a392ca24e44b2893682af1d7c01a8f8303dd00d601a8021043e3d7c0a685f102ae06a434d829f1e1e06e40e7875f014e13ac0d1913d060e04445f2912907f210c40f685890b8107b66e18333091e09aa0d1c5af035e087c787869b04163e4c1434157843e3c3c01a81cf0052029c2f885c302ae13ac13c41578b8600d47af869b053e087c78781cf0052082c3af80a702ae383c200815f16f644b40d1825d0c120a1a0d1c25d050e18843f98a6c82af1a6c12e821f1e1e082c0718623050d00d601a814d854205347604035a1a6029c10f8fc7006a109478b8f0f0d36082c2f886a102a2055c015845704920df469583fb0ca20dfa01ac4251e2e087c787869b0416029c01a84eb035a25fc0ba837d0a59055e0a6815102ae00ac3118a7882af10946e182870222037c81a816f06fa1c1a0a1c4dd0d5d045602f90ce815330e433785af0db61f9c8aa8751003a20ec3994083a186020c001855e8107430c3318693000616bc36d85b915ba04148ba8a5f135e177c18b86ad0fc21f7c3ec8f8b0efe11040418a0d01522bfc1f5828907ae2bec1bb82a51f4502a6331810514be177c35687df0efe2344303842b042a203c05482c715f60ddc759846f092604042f382990f960e22041c28b1472050c4ad87f115fd000e2d786db094245ac422826d1a6e1a3c32886710006055c0418ac310ba0844482854709920b443ee816b02be0c2408a814f0a5232cc3ec817b03460c7c50641a38fb21e3c0d1417b82f62afa08acb05138a2b547ad8a2681071b6c10888d50db634dc32884a11586193c56681570ce21a3c108863505a2151c0af830902d624143ee85cd073213242d7884510ba000c0f685df0cbe45ac7d58083022a177c04582ab114a0ddc0ca8d12822b24444a2895500ca247a041c4a10db61a3c10886351a6e193c56681570bce151c0b584890b9a0e5c5618671022a088411f81c10ca20b440af830909920c1c2d7884510ba07b4001851b01060c944ba8e6481070c9474488c71976020c30d41ed8db609b4108851103d9084625086db0b8e1a3a0f6c9050fba07b20abc4a10db634dc3278acd0ab5000e25086db1a6e193c566800302ae) (ReplayFast.packedGroup 6 0x24600b809083a3005c0e84201802e0d6a0ddc017037507e600b841483e7005c40441ed802e200a0f0c017100106ce00b87448353005c3fb41a3802e12420d0c0170f7905fe00b84328227005c32240e5802e1ed2068c0170f61020600b879c80eb005c3bc402d802e00b202fc01714a9017600b822a80b7005c3ad4059802e1d1a02bc0170e69013600b87328097005c2e64049802e1caa023c0170e2d00ae00b802a803b005c03a401b8bca0b0488f81a48033061c67740178102005c00d8019008e012402d804d113a22fc025801d0a76133c02e84dd21ce0342026c0470032005c00d804d0092123c2a0800a8097011c02485450015007602380490015006e02d805701ca006c0aa81128037006c07280571096216200dc0e50282006c00c805900be0c8400e81a11f3e3d4c3f78f3302fe012c22141a180361414411417f8036141446b405b85ca015a00ec01d01ca006402d804700920c4c8068256803b039402b84c91fd6237c00e805f09ae044c7a38f350709039600c8047009203941fe8541021714fc38240e58402006a068c01b0b6e1612040c01b08e6080202ec8b703da22fa02bc0470092017412280570092006c02680d1091e145c04040d18092011c122801b003214cc28885051189020600d8511116d017600d8019009a01241ab848f0401015e00c805900be1394273843c8037015c00d808100ba238c00c805b008e01240d988d12322230c6ac88b5092a403407240818032017404088e300b2017c44d843d04524644273817e81030164026805f11f610ac221405d802e1b4402bc0d100ae430c040805900ba042c143801900be1a6c21f410b8666068a040c4e1218632d4040810b06260682085c8fd02162032040c0470092172a02bc057008e020202bc0d1003215041fe88c3009a012402b847508f23642025c04d0096162a02bc04700ae034400c80490a82066c6ca417f916a238c02688c31ab20e3424a8e9c81a3006402c805f01a2325422140d191c608a400c805900be110c21e889b008e015c05683191021006600c817f0352042c0f0805b00b2017402f80d10ffd06a60d4889083c300640d4c04d008e23020d1c24b0f5e0b120d0c7f9021621520bfc019009a011c46090c311360684861889b000608020acc4dd0661006e368817e8033006c3688017808e01240d1888b08d6002c00b884302aa13e444340178092011c005888b0032005c17b8159232213fc44041a38a1e140c46291910a2a22e200dc1a90346078400d81f309ea238a0f9c1e10346143400d41ed89a622720f0c1a3003607840f6850111a107b68c8850109f6230a0f0c1a3003606a447188c52322144c45c41a98346006c28c817e8037006400b801b003a226c44a81a91116078444381ed0db6223a0f6c87d03da220433d86630bee175c70487e9108507b6272804700920ff487e854310ca21f426e824483c3013444d80490a12435c44041a9913613f427b88812322221a0d1c6d7034606a4365889a83531b2c28188e283471b5c23641a1911606844458d59232213dc44341a1809a012424784fd110105fe04988b48217184c02c805d048609c4085417d88a61a7c4384001890600020a7c51922f104ae33882970331045620e89b9147103b627286d11c22441c75683a52326170c30884c319f6182408a8a2313c6248c02882711182152c07680e11d45045609386d12326170c2618141097e1b1418d811508821d5c3a586990c2233ec2238e11220e3ab41d2812b0516053c0288ad1164219ac1f58aec829f152c85d81a11f4904ae70889c1132226fc48a89a500a223041c6827107a638fa08acf9f22ca0452055c0ab0601049e094812b0622049c4d285150609049e0958311029e233c09481270d7613947568093133d053e0948503060904ae09489e3025604a409386bb029e024c4f9414f93c61394756851513fd049e093812982520c4c18b86bb12d6053c28188cf09ca3ab4049822e829f0c5c189896f0a2a25aa095c503119d04a60938317062625ac0938519029d049e0938991024e146408c41278622289c28c830482430cdc34f83d50be20eb420d411b829e095208cc14f1389045665a891481cf065c0c88d82819703640d840bf859a122a04fce67069902760b58b22810b177c3d6405780ae3442040c0490e09015e04e8313013a021402b8cf90102059c668815d009633fc0248ce1047633f40eb8fad014e213c41f8ebf108d027602b8cf90102059c668804919c202140b58675009633fc00e805f047633f40eb80a711da0e0c43a8d1906ee22b2042c05719f202040ae816719a205ac0738d07009633fc0248ce1047633f43a490af010a02743d38858813b0c2c1648ec0810b015c67c808102d6349485780a7062e20cc40b84dd103d0206042906b1926015c67c808502d2349404f8d1907ce056c674808101ce341c0258cff05460ae404e8cfc813f015c67c808502b633a40408c9301ce341c0258cff003a017c04f82a3057233f41c083dd0139027e8358085809a34740258cff00923384668823b19fa021404f87490bd2349c2c0858d10560c5c47b409f803a017c1c28cd1009233840258cff047633f40738d07056a3bf2042c05719f2027c1518084813f0124670804b19fe08ec67e88e90e9102160268d1d1a320ea40248ce10232)) (q (ReplayFast.packedGroup 6 0x3c0fc84cb09a2112c02a82991d8205047248033154d003e265805503f2003c513805310b6217c03d403386ee19a42b187930f221e547c5877f0fc63e8c23782ad0a51003e02980550cd212b4007856500821f640198a4503f229c408283150d5900ce02087d90efa1db4029800f0ace01540e2856500660a2c3348563079e05ec0db844b09a23e6c32981c708d20fa406482ad0776019437788152132026403e90e280cb07e4483404180ca22cc02a8053001e0104220856703861594019828b0cd2158c2a9869701d2021437c844f08a212cc25781b7079e0a2c18a817b06061f8410c87710dc20fa41f786ff01920262042c8b3079e1e3c32081b709aa05ec25a87e10292052c3b883e907de0ee40648085213103a603288b300aa014c0078041079e1e3c2b381c30aca00cc14586690ac6154c34b844d036e1be426a817b08fa12d43f0835d0292052c3b886e107d20fbc37f80af81924262042c6ff0ece1b841ae84030afa0e52032c05500a6003c206804183f229142b281b4801f015425680850b4e003c52281f900ca29c2007c0af0f1e021410b82190b62169c02a828b0cd2158c02088b3115e06dc26a831502f61f843ef8f8b0e7e15bc15982af06e2048c00780eb01d212d2007c00f213d01062a9869708960ddc26880410c763e8c32186f9050e1eac23b87730f060fa40e380c90542290a042c0550ac60214225826902121f640ed4109810a112c13485dd079e22bc4598451089e015414580530cd2154c34b84410f6e06dc26a83150d721ab418187df02961cfc34882b30406048c08487090e321b7c37b857b049a079a042c055051619a42a98697015e021437c40af80aa158c3d187d9015e3e8c0edc1b702f7135418a8528815f2914057828b062a1aa2042c055010a1e3c02985530d2e0f3c2ee87b70af205ec19781b783f22b520bdc5dd0d2e154c1e787b70be601543c7828b0cd2158c26a83150a5212d441287e10fbe05240a58f8b0e7e3e8c2b782b3055e22cc5678371024604242c4870903b606dc36f4085895a29140fc8a710bb60196082806480f713441bb85dd079e19a418b86ad010a1f843ef8f8b0ee21dfc7d183ef218a071c0e2807b07720324632405380a629140bd85d500aa19a40fe87d903f22a2c53841fd80a601540bd81fd07a228d20feca4503fa275411f8a7105d20a2211fc78f2242050486941fd948a17540fc81b594e2134c032405380a605ec02a81f915aa175433484d521ca1f843c6915914fd05ee02a8669036a09a42ee81f915aa135418b86ad0fc23e2c2b681c104d2135418b86ad0fb22b4c2f3826909aa12b40bd821f220608fc13e87d121a605940ae83551bd106d60da805314de12b40fe808314e107f636a8a6e836b014c14440af83f229c2029c44b079e192c02a866909a2014c3ea87a30f560ac41db85230f061e3c724807b015e1e240e381b4815f032405740558ac6260c4d083cf09a2225c02a864b0faa014c06487a30f561e3c3c18e490ca6071c03d8fa10e8501564c1828d0a3626842258563112e13441bb80550f021e4c3298469038e39241dd87430e261dec0dac50b093501564d085dd09a20ddc1e78f8b0ee23e8c1f48f9b03fa03241dc805500fa3f640da405593420ddc2ee87711f360f3c26883e90192103c28d8563112e20d441c85530f32161c2f98407138610a47bc80550eee271440a81c70efa1e3c84c9120838f112c26883770ca60494234405580aa178c31641b5836a071a146c28d136d0ae68618a22856b13e428189da8557114c7f3801685530aa44928519122d0aa648b82a90a1e246a154c2a91232145448b42a9922e140c48e82a58da243020fcc1f90bde3fa42768f971b5e07ba14fc21d22690a2627c8a64850f199c60b8468849f0b3c43741f99f2e07e412782e903dd05d68a4817483f33e5c17481f9053e0a24309828709d22a4c57c41f9853e0a9427c8f970bde07e41748a64854b0a7c15284f90bde3e5c4fa8a1701264572152c29f1da21b5c7cb84f9190e0cc214fcecd053d0a8638a8786853f3b4436b86bb03dd0a2617482890daa19b47cb8ec7162a144457a429d8ce20e3a144c6d505110a5e17581d310dd0a3627a899285133e5c28d828709d213e42828b02850f17bc298427f89420d4a134c26903ff07fc13f8a3683ff0a1c198826d0c261b442508cb5125209c40048a2103fe037c1a942878a0628a213fc515145109a61348a4484db290413490c3148909a628c8a2884bb14440094255834e0c7c1a885730eb1004e13680131d922af2009c0130bce0974009825504d227a418986090da61b1c65a886d128216ac53a401384ba2aec13f8013128109fe41b82548027175c13489e9063a09cc87987310f82265c00981db1e6a455c55b85ff157109ce18982bc84db0974136825584aa0cc2136c26d0da2132413489e9218632d424e8aba84db13b455e42699f0609762908abe84ab140c53a41f989de11c201ac1f90069078e29c853d0a6a0d4a0d5c04903c504ae0d58272802f005c0954035802e00d20abc01702ad094600b83f28443005c110424b802e09a204bc017012d047e00b811e8047005c0114249802e1292121c0171335090600b828c8477005c295422f802e09fa115c0170f71019e00b80668453005c88d4211802e1172105c01711e9) (ReplayFast.packedGroup 6 0x3df203fc2ef00fe3d2a04cc36908b6071a03fc2ef1c3e043c0e681d30bce0a448a7882f0956206c215812d05ba0b7c03f820504c21ff204ac29b1ca101863688ed480531b4465a84a11f561b048b582a505420184397802902ba2c7a014c72f0052059c58f40618da232d470884a10a8e1ea416880e11f561b042e185c50b6a45ac34e843f00c20aac04a8455013101860ae8060812b0aac0b38307012a068413c42ab814e05da014c1f90da2151c1e1842d0e5e00a4004826900260a7426a850f05ad0a8636886c122d605ac030cb1f01be018214ecdbf032a3492146c28b0d261fb43f58adb0dce168a143c6210c4e0b6a13fc1e90c5d046e19b860f227207a416f8057039e046a123c12704ad00e628c800303f21a7c22990fd05f2240c2728c6f01f6049c3ee83cb028208fc32f803903520094883832710e202ec1a683750fb2110413f82470d6e262a13fc0d506f500e60fc832713c62644123874d1ea61fbc0018871154629a401c8f33127a183c55041fd82a23b020fac2ed03ea07f41a0834b1c5108f61a7823c84cb1ac432441998b9e170c1ed83d904ca07b4484845b033109568a38912849f136c26c826c849b1a7c33882f90b223bda123c28b065a0bfa014c0290d2a204c749423f98de03ec19f423385a2164437e83b083c3143c28889bc829f053c5488511154d007e012801f01fa011a07dc65b053603ec0f040618c220182115c0d3214a0d82114c6d105f505b626a816c8433451c1544217852e080e8a885f1014e05fc14f822883fb0b8c1a382ec83eb0bb46ec833d068638720f8c09304d106460c8819519bd068630081a083cf184c39741db85f20a720eaca0d09ea27920e3c3db005507161188178818303045f041c38d420e4c149830d18aa093c0df815100b106d61078862804f1b6c013868e82f7184c441405580aa06740cf819719a5052e673819b1acd02fe32d80be801f27b48ce800e8293150c79d413789a613541344129945e2b82092c15503e5048e0f186dc8233137426a8012821304dc3cb41058bca0fea014c1090d29009e861810502761b6c17880d1057e1b6c082813b035e0bc406887e700ae16bc001811b0052009c46a9124804f0bc436d87e7000616bc082813b035e015c068811b004e409c36d810502760bc406889050c6a1a1c328854702be3b0408c411b874a3d0a08cc5b902321a1c32882e0802b352473e8d8b1ce20e2400a41058db6153c21c843700ad012e02586db023643d402584c90db6041208dc04b0952129c11541198bce0eb2084c4631aa5012e36d84c90a961b6c3478109218610dc36d8a310992000c0258233097e09aa084c4c90de504162a684a70952000c21c80d1218608ac13584a90db6466411980a3094e12fc32d88f1041a1c0c0df81a881f323c426340f789ba004a076c671046a3d2a075c45906d503a61c58fa281cf0c4412a40cf8d3e0aaa064c4e301d9030e001827e817b1a8c09440bb8bae15aa057c0db151101ee2f283f680ef2844163406b8ca21a2202fcd8f032236ea022c0e71b5606746b0403f833a067c66c402f89ee444a002c02f000a36342e58191214a36ca018c0051b1a15dc0028ff90b9500be0028582800f1a0c1af4005800a37b4465818b030239946d98077005d00160038e7f01d2001473d85230062056c01f8403081239cc688848701a63eac3fa84c7196a45cc536403f8062056c6d980071cfe001473d83b70a4605a40b38e8319720f940648853207d00c60038e7f1a9a04940028e7b076e148c074847309361e1c40a80311b660574852815f197234448478e82806339fc6a6812508e639ec1db852309361e1c40a8141006205ac0578cb8806335346d98e7f007e3a0a002c00501d211cc0038e7f025e14ec74180451b66056c6a6815d006204942318cb900be09a41f38e6d0786407a02fc51b02fe07c485288271a2202f478083bb1d09011629d80e9028231bc74184b1000e39fc01f8d4d008a004c29d8e83000e39fc62584611cda0f0c70d8098808b001c73f80e90a763a0c01f8d4d028231bc258812f189605fc21683070026118404c8e6d06c60bac0ea403f828231bc231807a800f00fc29b8e83000e0d9c6d984b1204e04b401380f701f235342608c4b0026119c73688712259001e01f85411cf614dc28d812f08e6127c2428e730756100c022804b0012033c00380d90e06386474286170b0210a47068394808b00fc28d85370a8239ec23984851ce6001c0228e6502ba065c6d940459c9e1214739803f093e11cc29b8e830a8239ec28d812f189602d46a68123000e057402f80451b65001e7418007197101160f8806b189602d46a6803108061c940038e6d1972011406780c31c6223e46884045875601143718e370eca0f741ac9154807f02ec01f8db3032a3fe4688403f807e057c741403f997203ac264817701d6353407484851ce64294688840b033e399416882d90bda393c70c800903ea048c123803f075e3a12075cc4b016903a6097811706ce36cc00f898910c102661c98306806f00dc2a540858096057411b407d878e3f8203dc4b1002501966c1819b1a11015602a81950322336a02acce50336358a007c00f1595014e22d802a8083046c08c403389f2285a007c1b7001e27d44d083150bb60a2c33481471d0d003e0ab83f50a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x451c2858a0d0d3e182c153821b04fa23541ec83db100e099c0f480168107184c0c38517010d00464e380110a322752008c08300222732041c6d1038e45ac4e84011810613fc00840838106272c28789c68107430c4e880830fba04144e641c78c2607744e68595196a00dc15482710012037c751419b8d1a0034343408387aa020c0cd89dd0662086406689cd0cc6137441e419b81060f54082c613111a140c09489c713ae086426d86630dd1020e2e191928093004c04189af008e066c0e386db15f206fc50683131f8a1f841778f8b1c3e18040e08083135e043c0238663038e075c14b81cd15f6176c75f856f14be0db4053823b009204120dfc1bf038f004c0c6819a837f020c4d781bd8bce0a4c0fe814d043e3eb435086711eda072470f81610496167488f823c8107011c0418317000a27b40a940838026011c151808303dd06e618f82fc834301fc0a9419b800a011c18b859d135d05ae0b58a6502b20372029ca970a2a2b8200cc19b0031005e34f8053002d0036177800c829f07e40a7412383f2048a007c1f9001d06660fc8c34830b07e40c2418d83f246720c3c1f9057101060fc8040824f07e4093418183f20ed20bfc1f90f3d04760fc811c82e707e48d6416b83f214ba0b3c1f9119d05960fc8a6882bb07e412f415383f21b7209dc1f9161104ae0fc8958825307e44f1412183f22a1a08dc1f9132104460fc8b12821307e44ff40f183f2282a073c1f9136903860fc8b0e81bb07e458b40cd83f22852052c1f915c5026e0fc8a62813307e454c409183f22582047c1f9127902260fc8966810f07e4513408583f22bb2039c1f9154501c60fc8aa680db07e4593405d83f22a42023c1f9160901160fc8b00805707e44d6402383f213c200fc1f9146500760fc8a5c802b170c884400d802a0074368800d02763d640658236801b07e400f91070d021a7c095801d0da200540928127001a1a1415d83310712420c1de91471ec607e434282e301e20f844a78ae313461cf4570401f83f2007409281270d3e1a048a3801f06be047c0af8cfb04ad007e00e82f3002a007c0b586d11eb208da00fc4b908a60074340869f025605bc54e80f1001500760fc86810d3e04ac00681230dba00540928685003a31bc0bb817301b215141b980230982130c88881a90cb616ec2e781bf023608e410481991e2900760fc800d02461b7400a8125024e1a7c340801d00da08fc07881a922720cdc0458d3500c9007600a808503f20424006812302f207e400686dd0d0a0d4c06e8056802b07e40068015024600740de80e4803b07e400f800d002a048c34f8681024a0e4419f845910e61eec19b860f074a07e4342800d041a005436e8123003e1a7c1c8868101fa1d54092833f08b221cc179801d0f76016c0158545079213140908386805707e4342800d041a005436e8123003e1a7c34080fd0eaa049419f887305e600743dd83370c1e0d4c0bf83c311d2011200ec01d041643241a940158d3e1a0400f8125002a12e41af914703f2049c0a9815f0172095a00ac69f0d02007c07e875503f21a04342801f0da20494093869f220e039443981bd07220cfc25e80f1098a00ac434813b1dba032c58e806d16f60e741c4801507c207fc19884db156100ae0bc80a5197e095a00fc01f18de130426191110cb6116c04c85c30eaa06e42c48c470056073c022c1f9001a1b7409281270d3e1a141c38389008a03c4170404583f20c6c16883e1019a2ac45558b3f155900ae0fc801f098631bc2e184c1013206e42c48c4708b61d5432d9111024a049c34282e30da23d9416883e1098a0e1c1c48ab1132a0cc407389e6803f003409286810d0a01140fc812702460b4435f804703c6083434f802b084e41f4591801f0eaa05ba015c1f905a23efc01181270d3e017400f84c7045a428c110802b13a622c40dc843b099a455c30683e100220f8c497880b0c2e04a202ec69f096e08d2023c16b1f9e095a022c1f9001a048c09281270d3e462c0788044801b07e400686270c421b6c36786810d0a3f0c023805d024e057436786db0c42189c7e1869f050e01c416681ed00e60f6404740739f86095a038c69f0d021a141c8833f0972090202ec2990392408418484590121011e7e1869f059208d419f8241096e12e40d2805d075900360fc800d0d9e1a7c44f859721f6049c0238071054e0cda038c6810d9e1b6c87d8071084e0572038c69f01363dac045818d06e60b3419f404783f21b6c006889f21f6049c1798153008e032c46640478d3e1a0407e86db0d9e1a1402382410a3a3d8c22986770f9a322c04483890661011e34086cf113e43ec34f84b906be0e4411a82cb1e92022c6f181871b050036006862b0d3e1a0434282f100ae0374023833f1ec6114c1658215191630e44c08236808f07e4006805701c2035c06e82f30db61b3c34f86810d0a090402381c906be091a023c45b097245fa006c6db0d9e1a141df8f6303f21a1434080710dba10bc34f83c318720efc039861f0c56184c02382b7058e07644c08eff004a0874088812707423df425b8ecf07124274198826d03f2003429784db0f6500367388e811c2e3434205800c808f1a7c312861f0c56011c3158236808f021c11c821d1fda03940b2804682bb05740c581971b3905766f181811b5504d609a81671eb2) (ReplayFast.packedGroup 6 0x24c042902f0a2214644818934810b3e0c049808512b6240c4b18503127d02167c184f912c602147c180610111024e7c1809312a2145449f40938a2e1464499408b9e2606f2043c6650519021636889e0810700bc1ef4079805e0dd200cc19d003101ce368817280db00bc59f405981f6019a029c6d113bd01161ec80ea8037195400d403180620fb4018805300b20114569851914f5011601882f9133a451c4a480451f0627c2022c6bb0062011403682290b360cc426487d7049d01b60228ead0992166a02cc0310025014e0c3803180621bd4018804509b200bc039800500b2140c33185b30fb2110402988d9001a0394036831f01ea05047cf916504a901ce01886f500620164281805311b2139c03980310a062a12039c04500621364331802f0b661f64220831f008a00bc8a382f900e605047cf9165122501ce17c8067008a05f44c7893b01763c42036cc6f1509016601885030a0a2a92029c4ff006300c402986d100c20112018c03100a60164022802f0126001202cc0530a2200e4292405380da284c039895f00f201641948053008a0be422989b32022101203ccaf500da284c039895f04260114194802f0b3d01ce8a3806d142601640228b15108200bc01b8f3d12be1f6475a8f330c1e2c32036cf8305ee01b446c8af480db144458a4059899201142698af509ba29843eb8052808b01640e3804480b3016403688d905ee021417c80c90222140c0394059810a141401c8110801300246f1819f19d900260c5874e80030bc400480008063463c02c4009894e082a000d00f15ce04f47ac8685010e19c41518083011604f47ac80091ff2032c018833b0012315c7468cbb1a2e01e406082770dfe064c3868001031e363c0ad81071a9d022e00483a3067600c2043c13d01961a147ac80830d06022c0438b1f0d8d022e0d99020810f00c4020850502cd020e34280831e76037c004408384de109c79d80d90d060b2416780831daa2b9c19f81ee81072c7c88486c1066d020622487c680eb1b6c0258e5b00120d2c2bf8e0480c300bc00240178446089c00b405995de14545524033843e1a841c981c3039a0162017c03300c200bc0f74063850a3e02017cf83005d01860178061005e01d414981fd0066018c70f4075806600bc18b8075037e143c4c9407580660c5c2888519130d01ae36d854a80c7092c1354033824a00be0318081010e0c4c019802f140614344ee403380c60204043831300660122017c02f03a9018e03182ef0179018e0318097017a05a47a540638116020405e8313010601ac03180e9124e3812031c0750be2029c03181748107020c0408087062600241a28e571cb60cdc20d80e880d70c4c043808b017a020c040867100d603a4745833704b63d2c0ad814a80d71804101806b0369022e36d808a81d3004409b80f68117078c05e86010102021c18982911c3e085c67881c10022022c0498ebf0a222812045c25d13e9020e04380bd0ce20c6c19e833b0672022c7b682ef1dee04b404180030331020e1778f6d0436020c09a81530b39020e6e38de104fa054a040c0bd01020c6c34f82f9021e1582040c087017a0c4c04080e902023cd450d80fd142e0a3c17c80930106280207ec313017a021c04080e902023cd450d85db09b2401c3f0877101fa004420889e4820303a433180810d3e02f4338831301fa00442ef84dd1e6e0dec215819b0782327c45e40fd8bce029c273829f01c903a604380bd062627d417c851713cd025634f810f03b5020605e859d010e02f4091800d0c02068c0404087a186021c04a831313f9025618980fd00221b4408280870d3a02f4338829105de3ce47b68e1f046633c404a8493218604040e089f1143206a48bd80e881fb1b4405e81130d81021e04380bd062603f4008810d03560cc420b89d68357044c8c9410d817a0c4c07e8011021a0c4c07e8011010e103c0d58eb9056906ae75c81779406143c4ee40fd810e02f418983a70da21672043c0bd0626021c008807512da0c4c0438011017a175c0e780fd055209c418087c30f821d8c373900721ca13240bb80a70be201d4004916d16461b440e083ff226e283a0bbc5f1014e01d4309872f04a63fd4086c1130d4903f62f880a7053e1a74338841b0c2206ac13d810d03a6439426480fd02ed074e13785d70c261f843c6861d0bea0dec8ab82070d91073e18980870022175c0e787e10f1a0c04154841b04de275c2fc861c839f02f41898087002217c4053829f21ca132407280130a1e275a043c0bd0bae184c189821906021f043b786e71dce073c00981d3194e0cc408281a90da222ac8be8295010e397a0e9cf3512d9073e8628c3d06da15d44b640bd86260c5c4b5850f0179072619182a883230554011418385a209120a5c1830296064467381971a2906460cf81951b71060e5e0819516d1052e0a582d905a20a4411281c906e60be42d081f70b1e07bc0c885470306078402e8a8d137a0a044ed4191839207bc2a2829c829706440a541c985ea36840ca8cf6806f0c4c30181c90f8a1f6431c85b280531b4408284a1005200da0e4c2130656180c35e41c78a1e01ca0c3caaf0a2a29ea082c6d10d890216042851500e502f605e8970810f02bc14f40838106021c19b824c810f19840089147010e1b6c50b8ca70fbe1dfc66789f4810f)) (q (ReplayFast.packedGroup 6 0x464716811103ce1e5c80f83888067003c00f803f0d7600bc00a87e91f5a054401980fe807f00fc007801f0bae144402080830a322a344ed84130c1e24d2020c00f003e198c12e403f803e003c35d802f001a005200fc00f0a32141400f800d0131007e35d814e803b039c17e80cc801f00ac00e802f002a00740078061031a007c0dd8a7f0a1e012200fc00f003a01840c6803f036a175c008816d003d00fe3f4803510a201240088acb0a1619841288ab2803b003c0db818d0b39003e015800f0082007401f89e48083011c00e8041134244ec00f4041863e011c2eb800f008219941458d3b028e0124006801c808f0074038803f8a1e007e0068048803b007c007cf83003a00bc00a801d005e175c7c186a102ae087c3f4801100c2012426a83cf0d561f643c78299061a050425a844710e2003a00ecf8305323bfc00e403d80560076023801c803f03ec0208004803b00ac06e800d029d0046008801d0136140c00f401d803a004601e803f024a004201ec051007a07c40304051805600f452f802b007a0a2201fc02b007a00fc52f800d14ca140c51a403fa27609a201ec03d001a144428c8a2c807b14146ba401d801a0074287801e807319fc0444029833a03e2012c3dd066213740b580218a32026200ac0fb00090036006811300521b4402880530d0d003600a81a9004a00842729107035e1a7c3f4800d204e0254033845321fa000c1008c6f02fa1284339815b024e197c0a0885d02ca05a41c48547007206d44d08073063e352a006c1a90fd20054006812709ca00fc01e80f4807f1fa400a800d024e15142a08f38801b1fa400a81a90042262401f833704fe00340024015802a06a401284e5220e1f74061867301aa0e7a00ac01500aa06a4010805d01620064005815509ca01a42a586d1066d01a602a81a900420174058801502150176272854d0da201540d48021002a02e400581bf0031015600a81a909ca015401080b301ae1534006827e80ab015400a800b02aa067a02ac2ef002a09fc0d4401580aa13940d480252246152c36880150fd20cda00ac1a90446009402a8021022e01a405984e52246152c096854905b20b541688179002a02bc0604015802a3c9c25f4055825a13940d48021004a045c8918069026215242a580b300aa44e40e2826280ab239c0fa403d801a00042a3402b807a017402a802b005e044c2eb8f83011e2aa43f2875d013a0c8c879915f034e05da04ecf830432023c0178aa90fb211042ac809d228e140c49a409da28e254a047cf83013a0c8c13880ab04e6084c20987311d96198c4c2403d80ba015401581131f0600f404780ab92e6140c4b5408f811e00bc2eb80ab013b451c48785031215023e2078eb912f100f6089802b00aa01740178aa90fb211043f0878d1f06175c01e809d081e3ae44448f11011d02767c183010c3a08642d681b8807b00f43328f830bae09c430b8219063e352c0a09147013a417c0cc81bd02f637e40ba84e701e605c204ecf8304e2086418f85d70cca352c0178aa90fbe1cfc056805108a60272056c19b0c9e02760a0826f1fce130426380b91fda0704348834b013a0654679403d807a00bc55487d908821f843c68f830bae086418f82fd0b5a18642078eb9011f451c449405d8056044c34e914f00a2010c030868503960a4416f8e1f066a12042b8405580561b44030402b82263e0c01580550da203242ca8f3880ab3e0c02e802b0226023c8a38091038611143988ebd14720154073408f822600ac047866f1f0602b4028819a80cf01640af8066815b19bc34e8453228e0be40be811f024e016467d815f00120ec412b408f822600ac056816501e2451c281801f023a045404740f18a0613fc09040ad8586140c0d3808f0b26015408d405d819a140c094402b822605242ca80290da23e0c79c80ad005601742858120815b04240788507025100ae65a85f90a1e04ac0c0802b015a0a2c18881028293061428184f900b9034e18f81c880ab0be4028914e809f013c02a405f89b60562027c04f01a6017c76e81491e4e08ac24584f280bf017c0cb887f1b7500660c5801919b606246b840f781ee03ac0aa81ee838702440568098837f055419b419f824e095a032c127000900fe01f806480630cdc16c8030831700640c5819f19a9011e27c8046836b06344fa40938d3e03a406f81b5012500c688b803080eb01d4018406b80d600c203dc07b0061018e0318030815302a4018408b811600c2014c613005101fe03f8030827304e4018404b809600c2091c6130245009e01380308147028c018400f8c26003a0c6c6130319006e00d8030837b184c2cc4003800600c20dac41f0061060630981808367212401841ab83be00c2057c613015d068e7be8030833b241401841998c261d820c9c87b0061063e1d08030830f08bc01841758c26381a0b9c42b006105a63098ef482a73e54018414b8b5e00c209ec319006104de7768030826b0a9c01840d181a200c2089d0c3006104463098dc2821f1fc4018410d987200c2083c45f0061041610a8030820316e401840fd993a00c207dc61302a503de367803081d71b6c01840e98c1600c2072c6070061037e2f3803081b3178401840cb84fa00c2060c62b006102f621a803081770a0c01840a7885e00c2049c6310061022631a8030810b) (ReplayFast.packedGroup 5 0x74087801700220c9c03685191529004601580170bb600740078005005e1a7c198813d026a00440b583cb02860ddc3f087711e6204e200bc02b001e001400b82f908a60074087869f019604f409a809300220f6c1ec831b0bbe080420c805f0cde2c2c79b8b06802f00ac0128017136e007400780051506285c145831f0cca2b940878b110cfa00bc19880810059005e0158025005e003c002869f003a03a41c9844708b6116419880170cc6006c008816b02861f7c3bf8033028a2c2a019c69f01b207440d24025801e01fc007801d000a00d43f586e70066043c5418973004a0cc201ac327001e0074087851715e500ce332802f069a177c01640258cc6007400783210c8e00942fe867900f23ccc12c85df010e004409e89a8805b04f4008402595be15a44d8401d807e009400e8005001e00cc016812506f500b60158b11005e1a7c01d80370bbe176c2648011160e01641ea8e0f005a00d42e2818e806700ac01f8323003a00bc0028041024a285c022800f006600ac58585db1e2226da022c02b001e039479a802d136e0044332828b0bbe027a020c00f0082049446e404181ca00bc01d85df00223d1c016903d02e500fe0158fd6804b0014012803f024a0aa201fc02b004a00744b1832700da257433c85fd04ea3cd44874025800a0494002801d00720c8c0128eab00220cc401585df0aaa00bc331814300f21f6450b8605153500960158337000a0074017832319f600242299011005600440128e628013057c00440398056099201ac66f0fce05f40008688803b001400e812501990076048800500560cc410982f701ba0c94007803302ce0074073874d03ca07ec052867901c205cc082839b03d6026402d8eab00560374008905d021a0f3409d403385f201fa002c02b03dd00063428001027e003c002803301121a0c080838f018d00ce0078005027e00041e3807d0956012c1f84005801e04fc00283c709560bc406840058066003c015800501460992019c00f027e0f14255814b01520dba002c00f0112083c0ce8683027e01ec00888c901b6028411881610486206c019800509e60114108812680671e6c00ac21f001e018c0a6808b05323e4c0ab8ec1016e03dc019815d032200543478f3b006a09242518751017610f401c4035a246091200ac00f0066087c03182991d823e4c05b808b02ae3da4179801480670a6476080f7043e018c00f80570d1e087c031801f00ae000c14c814d009a448c09b82de803f129c013401582ba06440d88182802703bc086400f801e1aec00f802f007e018400a8123006a1fa4008851100660a647c98ec101fe021425082710026))) (q (q (ReplayFast.packedGroup 4 0x12200ec02b127d006601589e4802700ac19b400b805601c2004c02b1325001e0158a7e800b00ac010800502be001c02781ef0056003c0f98153066d001601580070012003c0028019009e330c65f81ab00c50016010800509ce001c004800f02020044009800b0a4e058c0c884b901da049a009c009001e2e4c04440078056008401780090042003c003815f0bda04bc0c98023003a131a003c0210046002401080110fe6003c0808133003a001c0148c11005a149a004c02b0042003c0808039004a0f1c1ab8ae9011a00cc05a8483090a010c0b7803522ee008c0c8801301c612ec093836f06d6002402d8337044600c201ac02b005e0082019c02b001e040401283c7011a008401c83570016095c016802f89ce07ba016c0230322114c1c98126804b009401c8021005e193c24483bf087a038c016402f8d1602fc19f8022805b003c3278671091200b42dd810706c900b60108023098e06440324025801e02f405380570d1d0086015802103dd004e08080d9021a19bc00980c5059a1a22010c02b220e099463780cf02aa019200ec69f0c9e114c1c7401b801e032c10d8f3f0546086c00780cb0346003c06580e904363f3c76780fd059e003c06f80cb01d2086c11c82c7036601dc8234017824a0052008c02b0022008406e4011801e) (ReplayFast.packedGroup 2 0x1400f820b012d00160088505000a0024011800700210026008802100220be4003c0070a060022003c0070016005c00885030031002e005801109b2166c00d85030039001e0088503000d004e06980131d1500a600780ea804313e4010400b801600f4006850300210096015817e804700ac0d040218056)) (q (ReplayFast.packedGroup 1 0xa4025801f0012005400080a300ea061c0094009801e009c0024007800a12a40078005035a01bc0018009001a001c0124009800a003c0354007801e) (ReplayFast.packedGroup 0 0x14006800f000a000c002800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25244 : (runProg 6 (evenMask 217) (s25244,get4 s25244 0) p25244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h91 h94 h96 h103 h106 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4214 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z5558,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6414,Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R Z7482 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4520 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1218,(R Z5717 u103 103),Z1218,Z1218⟩,⟨Z2217,(R Z6698 u64 64),Z2217,Z2217⟩,⟨(R u124 Z3091 124),(R (R Z7764 u94 94) u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z440,Z4720,Z440,Z440⟩,⟨Z1471,Z5833,Z1471,Z1471⟩,⟨(R u47 Z2409 47),Z6971,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3376⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5356,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R Z1760 u106 106),Z6138,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R Z7237 u64 64),Z2623,Z2623⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4286,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5580,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2047,Z6478,Z2047,Z2047⟩,⟨Z2894,Z7637,Z2894,Z2894⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4560 u106 106),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1280 121),(R Z5745 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2274 124),Z6787,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7839 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z5230,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1557 32),Z5864,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2458 47),(R Z7026 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3491⟩,⟨⟨Z758,(R Z5381 u106 106),Z758,Z758⟩,⟨Z1815,Z6206,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7303,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4378 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5668 u106 106),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2080 u103 103),(R Z6550 u94 94),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7677 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4618,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u94 94),(R Z5768 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2344 u111 111),(R Z6873 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨Z599,(R Z5269 u106 106),Z599,Z599⟩,⟨(R u32 Z1612 32),Z6002,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2498,Z7124,Z2498,Z2498⟩,Z3568⟩,⟨⟨Z864,Z5413,Z864,Z864⟩,⟨(R u68 Z1853 68),Z6280,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R (R Z7397 u64 64) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4420,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1173,Z5689,Z1173,Z1173⟩,⟨Z2147,(R Z6622 u116 116),Z2147,Z2147⟩,⟨(R u57 Z2951 57),(R Z7735 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4670,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5798,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2376,(R Z6916 u64 64),Z2376,Z2376⟩,Z3321⟩,⟨⟨(R u78 Z683 78),Z5296,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),Z6074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7178 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3621⟩,⟨⟨(R Z938 u27 27),(R Z5538 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1935,Z6350,Z1935,Z1935⟩,⟨(R u117 Z2780 117),(R Z7443 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4238,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z5562,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1986 47),Z6430,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2834 117),(R Z7520 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4526 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R Z5724 u103 103),Z1235,Z1235⟩,⟨(R (R Z2236 u111 111) u123 123),Z6716,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R Z7786 u64 64),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4732,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1496 u94 94),Z5841,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u47 Z2413 47),(R Z6992 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3412⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5366 u103 103),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1764 u106 106),Z6150,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7252 u94 94),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5653 u103 103) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2055,(R Z6494 u94 94),Z2055,Z2055⟩,⟨Z2901,(R Z7643 u94 94),Z2901,Z2901⟩⟩,⟨⟨Z281,(R Z4574 u106 106),Z281,Z281⟩,⟨Z1300,(R Z5753 u106 106),Z1300,Z1300⟩,⟨(R u124 Z2287 124),Z6798,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3181 u64 64),(R (R Z7851 u64 64) u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5248 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1567 15),Z5954,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2465,Z7070,Z2465,Z2465⟩,Z3500⟩,⟨⟨(R u32 Z777 32),Z5390,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1822 4),(R Z6226 u116 116),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z7342 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4394,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,Z5673,Z1137,Z1137⟩,⟨(R u57 Z2086 57),(R (R Z6566 u64 64) u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R Z7688 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4644,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1368 91),(R Z5773 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2348,(R (R Z6883 u64 64) u116 116),Z2348,Z2348⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z618,(R Z5273 u106 106),Z618,Z618⟩,⟨(R u32 Z1620 32),(R Z6022 u116 116),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2502 u111 111),(R Z7133 u94 94),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3591⟩,⟨⟨(R Z887 u22 22),Z5523,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1865 u116 116),Z6302,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2748 117),(R Z7424 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4476 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,Z5696,Z1179,Z1179⟩,⟨Z2157,Z6634,Z2157,Z2157⟩,⟨(R u57 Z2955 57),(R Z7744 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4678,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5806,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u78 Z2384 78),(R Z6931 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3337⟩,⟨⟨(R u78 Z691 78),Z5328,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1703 65),Z6088,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z7186 u116 116),Z2579,Z2579⟩,Z3649⟩,⟨⟨(R u91 Z954 91),(R Z5543 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1945,Z6366,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z7449 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5567,Z1023,Z1023⟩,⟨Z2032,(R Z6448 u64 64),Z2032,Z2032⟩,⟨(R u117 Z2847 117),(R Z7559 u116 116),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4540 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5730 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6725,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3105,(R Z7807 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z490 u106 106),Z5202,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1501 32),Z5846,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z7000 u64 64) u94 94),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3418⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5371 u103 103),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1788,(R Z6166 u64 64),Z1788,Z1788⟩,⟨Z2667,(R Z7277 u64 64),Z2667,Z2667⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4306,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5658 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2070,Z6518,Z2070,Z2070⟩,⟨(R Z2908 u116 116),(R (R Z7651 u64 64) u94 94),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4586 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,(R Z5759 u106 106),Z1311,Z1311⟩,⟨(R u47 Z2299 47),(R Z6837 u116 116),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3205⟩,⟨⟨(R u68 Z580 68),Z5257,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1592 91),Z5970,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2480 u64 64),(R Z7080 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3538⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5398,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R (R Z7360 u94 94) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4402,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5678,Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6582,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),Z7697,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4648,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1373 91),(R Z5784 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2353,(R Z6900 u64 64),Z2353,Z2353⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z633 78),Z5284,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6038,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2506,(R Z7150 u116 116),Z2506,Z2506⟩,Z3596⟩,⟨⟨Z899,Z5528,Z899,Z899⟩,⟨(R u53 Z1885 53),Z6318,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7430,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4498,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),Z5707,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7750 u94 94),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4691,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5816,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R Z2395 u106 106),Z6938,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3352⟩,⟨⟨(R u78 Z700 78),Z5332,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1718,Z6106,Z1718,Z1718⟩,⟨(R Z2607 u116 116),Z7193,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3675⟩,⟨⟨Z970,(R Z5547 u106 106),Z970,Z970⟩,⟨Z1961,Z6382,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7457,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4270 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5573,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2040,Z6462,Z2040,Z2040⟩,⟨(R Z2880 u64 64),(R (R Z7596 u64 64) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4551 u103 103),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5736 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2266 u60 60),Z6760,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7819,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z5226,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5855,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z7015 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3477⟩,⟨⟨(R u15 Z722 15),(R Z5375 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨Z2678,(R (R Z7292 u64 64) u116 116),Z2678,Z2678⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4311,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5664 u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2076,(R Z6539 u94 94),Z2076,Z2076⟩,⟨(R u57 Z2914 57),Z7656,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4596,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1328,(R Z5763 u106 106),Z1328,Z1328⟩,⟨Z2328,(R (R Z6847 u64 64) u94 94),Z2328,Z2328⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z587 68),(R Z5263 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1607 32),Z5982,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2494,(R Z7093 u116 116),Z2494,Z2494⟩,Z3546⟩,⟨⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6266,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7366,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4416,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,Z5682,Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7719,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4658,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1384 91),Z5792,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2360,(R Z6907 u94 94),Z2360,Z2360⟩,Z3304⟩,⟨⟨(R Z651 u79 79),Z5290,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1659,Z6054,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7169 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3615⟩,⟨⟨Z914,(R Z5533 u103 103),Z914,Z914⟩,⟨(R u117 Z1914 117),Z6334,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z7435,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4512,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1209 86),(R (R Z5712 u103 103) u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u47 Z2196 47),Z6674,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3010 57),(R (R Z7757 u94 94) u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4706,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,Z5822,Z1450,Z1450⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6945 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3359⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5352 u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1734,Z6122,Z1734,Z1734⟩,⟨Z2618,(R Z7200 u116 116),Z2618,Z2618⟩,Z3691⟩,⟨⟨(R u4 Z980 4),Z5552,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z6400 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2809 53),(R Z7473 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4226,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z5559,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1982 47),Z6418,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2821 53),(R Z7484 u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4522 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),(R Z5718 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2219,(R (R Z6710 u64 64) u116 116),Z2219,Z2219⟩,⟨(R u124 Z3094 124),(R (R Z7765 u64 64) u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z450,Z4729,Z450,Z450⟩,⟨Z1472,Z5834,Z1472,Z1472⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6972 u94 94),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3378⟩,⟨⟨(R u15 Z710 15),Z5362,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1761,Z6139,Z1761,Z1761⟩,⟨Z2634,(R Z7248 u94 94),Z2634,Z2634⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4288,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z5582,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2050,(R Z6486 u116 116),Z2050,Z2050⟩,⟨Z2895,Z7639,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z263 78),(R Z4564 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1288,(R Z5748 u103 103),Z1288,Z1288⟩,⟨(R u124 Z2276 124),(R Z6791 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3158,(R (R Z7842 u64 64) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z5233,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5865,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 Z2459 47),(R Z7030 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3493⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5383,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1816 u103 103),Z6210,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),(R Z7306 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4380 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R Z5670 u106 106),Z1129,Z1129⟩,⟨(R Z2081 u103 103),(R Z6554 u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7681 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4620,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z5769 u106 106),Z1338,Z1338⟩,⟨(R Z2345 u111 111),(R Z6876 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u15 Z611 15),(R Z5270 u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1614 32),Z6006,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2499,(R Z7127 u64 64),Z2499,Z2499⟩,Z3569⟩,⟨⟨Z873,Z5414,Z873,Z873⟩,⟨(R u68 Z1857 68),(R Z6286 u116 116),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R Z7410 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4470 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,Z5691,Z1176,Z1176⟩,⟨Z2149,(R Z6626 u64 64),Z2149,Z2149⟩,⟨(R u57 Z2952 57),(R Z7737 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4672,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5800,Z1394,Z1394⟩,⟨Z2377,Z6917,Z2377,Z2377⟩,Z3323⟩,⟨⟨(R u78 Z685 78),Z5297,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),Z6078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,Z3641⟩,⟨⟨Z940,(R Z5540 u103 103),Z940,Z940⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u117 Z2781 117),(R Z7444 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z5564,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u47 Z1995 47),Z6434,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2836 117),(R (R Z7530 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4528 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5725 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6717,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7793 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z466 u14 14),(R Z5197 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1497 u94 94),Z5842,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6995 u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3413⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5367 u103 103),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z7253 u94 94),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4296,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5654 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z6502,Z2056,Z2056⟩,⟨Z2905,(R Z7646 u94 94),Z2905,Z2905⟩⟩,⟨⟨Z297,(R Z4582 u106 106),Z297,Z297⟩,⟨Z1302,(R Z5755 u106 106),Z1302,Z1302⟩,⟨(R Z2290 u106 106),(R Z6804 u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z566 4),Z5249,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,Z5958,Z1568,Z1568⟩,⟨Z2467,Z7074,Z2467,Z2467⟩,Z3501⟩,⟨⟨(R u32 Z778 32),Z5393,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1825 4),Z6234,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z7353 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4396,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,Z5674,Z1146,Z1146⟩,⟨(R u57 Z2089 57),(R (R Z6568 u64 64) u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z7691 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4645,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1369 91),(R Z5778 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2349,Z6887,Z2349,Z2349⟩,(R u124 Z3291 124)⟩,⟨⟨Z619,(R Z5276 u106 106),Z619,Z619⟩,⟨(R u32 Z1623 32),(R Z6026 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2503 u111 111),(R (R Z7135 u94 94) u116 116),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3593⟩,⟨⟨(R Z890 u22 22),Z5524,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1871,Z6306,Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z7425,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4480,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,Z5697,Z1180,Z1180⟩,⟨Z2158,(R Z6646 u116 116),Z2158,Z2158⟩,⟨(R u57 Z2956 57),(R (R Z7746 u94 94) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4686,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1422 91),Z5809,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u78 Z2389 78),Z6932,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3339⟩,⟨⟨(R u78 Z693 78),(R Z5329 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z6094 u116 116),Z1706,Z1706⟩,⟨Z2581,(R Z7187 u64 64),Z2581,Z2581⟩,Z3651⟩,⟨⟨(R u91 Z958 91),(R Z5544 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1947,Z6370,Z1947,Z1947⟩,⟨(R u117 Z2785 117),(R (R Z7451 u94 94) u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5568,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,Z6450,Z2033,Z2033⟩,⟨Z2859,(R Z7577 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),(R Z4546 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R Z5731 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7811 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),Z5204,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1504 32),Z5848,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2418 47),Z7001,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3420⟩,⟨⟨(R u15 Z719 15),(R Z5372 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1789,Z6170,Z1789,Z1789⟩,⟨Z2669,(R Z7282 u64 64),Z2669,Z2669⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4308,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1115 86),(R Z5661 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2071,(R Z6526 u116 116),Z2071,Z2071⟩,⟨Z2909,Z7652,Z2909,Z2909⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4587 u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1313,(R Z5760 u106 106),Z1313,Z1313⟩,⟨(R u47 Z2308 47),(R Z6839 u94 94),(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u68 Z581 68),(R Z5259 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,Z5974,Z1594,Z1594⟩,⟨Z2491,(R Z7081 u64 64),Z2491,Z2491⟩,Z3539⟩,⟨⟨(R u1 Z814 1),Z5399,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z6254 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4404,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1157,Z5679,Z1157,Z1157⟩,⟨(R u121 Z2121 121),(R Z6594 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z7699,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4650,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R Z5785 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2354,Z6901,Z2354,Z2354⟩,Z3298⟩,⟨⟨(R u78 Z634 78),Z5285,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6042,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3603⟩,⟨⟨(R u86 Z901 86),Z5530,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1903 117),Z6322,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z7432 u116 116),Z2753,Z2753⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4506,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1200 32),(R (R Z5708 u103 103) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R (R Z7753 u64 64) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5818,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u47 Z2402 47),Z6940,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3353⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5333,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1720,Z6110,Z1720,Z1720⟩,⟨(R Z2608 u116 116),Z7196,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3677⟩,⟨⟨(R u4 Z973 4),(R Z5549 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,Z6386,Z1965,Z1965⟩,⟨Z2806,(R Z7460 u64 64),Z2806,Z2806⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4272 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5576,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2042,Z6466,Z2042,Z2042⟩,⟨(R Z2881 u64 64),(R Z7604 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4552 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5737 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2267 u60 60),Z6770,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7822 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z5227,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,Z5856,Z1553,Z1553⟩,⟨Z2454,Z7018,Z2454,Z2454⟩,Z3483⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5376 u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1805,Z6186,Z1805,Z1805⟩,⟨(R Z2690 u60 60),Z7295,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4312,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5665 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2077 u103 103),(R Z6542 u94 94),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2917 57),(R Z7659 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,Z4600,Z334,Z334⟩,⟨Z1330,(R Z5764 u106 106),Z1330,Z1330⟩,⟨Z2330,(R Z6855 u64 64),Z2330,Z2330⟩,Z3211⟩,⟨⟨(R u68 Z589 68),(R Z5264 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1608 32),Z5986,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2495,(R Z7094 u64 64),Z2495,Z2495⟩,Z3550⟩,⟨⟨(R u65 Z843 65),Z5406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z6270,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z7369 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4417,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,Z5683,Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z6606,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z7729 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4660,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5794,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2362,Z6908,Z2362,Z2362⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z679 78),Z5291,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),(R Z6062 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7172 u64 64) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩,⟨⟨Z917,(R Z5534 u103 103),Z917,Z917⟩,⟨(R u117 Z1917 117),(R Z6342 u116 116),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z7438,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4514 u103 103) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1211 86),(R (R Z5713 u103 103) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2198,(R Z6682 u116 116),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z7758 u64 64) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4708,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5827,Z1461,Z1461⟩,⟨(R u47 Z2406 47),Z6951,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3372⟩,⟨⟨(R u15 Z706 15),(R Z5353 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1739,Z6126,Z1739,Z1739⟩,⟨Z2620,(R Z7201 u64 64),Z2620,Z2620⟩,Z3696⟩,⟨⟨(R u4 Z984 4),Z5554,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨(R u53 Z2810 53),Z7475,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4230,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z5560,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z6422,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z7485 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4523 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1224 86),(R Z5721 u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2224,(R (R Z6712 u64 64) u116 116),Z2224,Z2224⟩,⟨(R u124 Z3097 124),(R (R (R Z7768 u64 64) u94 94) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z456,Z4730,Z456,Z456⟩,⟨Z1473,Z5837,Z1473,Z1473⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6981 u64 64),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3380⟩,⟨⟨(R u15 Z711 15),(R (R Z5363 u103 103) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),Z6142,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R Z7250 u94 94),Z2635,Z2635⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z5583,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2052,(R Z6490 u64 64),Z2052,Z2052⟩,⟨Z2899,(R Z7641 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4566 u106 106),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1296,(R Z5749 u103 103),Z1296,Z1296⟩,⟨(R u124 Z2278 124),(R Z6792 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3179 u64 64),(R Z7845 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5234,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),Z5868,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2461 47),(R Z7033 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3495⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5388,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1817 u103 103),Z6214,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),Z7332,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R Z5671 u106 106),Z1134,Z1134⟩,⟨Z2082,(R (R Z6562 u94 94) u116 116),Z2082,Z2082⟩,⟨(R u57 Z2927 57),(R Z7684 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4624,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1339 u94 94),(R Z5770 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,(R Z6877 u64 64),Z2346,Z2346⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u15 Z613 15),(R Z5271 u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u32 Z1617 32),Z6010,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2500,(R Z7129 u94 94),Z2500,Z2500⟩,Z3586⟩,⟨⟨Z879,Z5417,Z879,Z879⟩,⟨(R u68 Z1859 68),Z6294,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z7422 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4472 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,Z5692,Z1177,Z1177⟩,⟨Z2151,(R Z6628 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R (R Z7740 u64 64) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4674,Z387,Z387⟩,⟨(R u32 Z1405 32),Z5801,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u78 Z2378 78),Z6923,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3325⟩,⟨⟨(R u78 Z687 78),Z5309,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1698 65),Z6082,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z7182,Z2573,Z2573⟩,Z3642⟩,⟨⟨(R Z941 u27 27),(R Z5541 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1939,Z6358,Z1939,Z1939⟩,⟨(R u117 Z2782 117),(R Z7447 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),Z5565,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2000,(R Z6442 u116 116),Z2000,Z2000⟩,⟨(R u117 Z2843 117),(R Z7544 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4536 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1253 57),(R Z5727 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2239 u123 123),Z6719,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R (R Z7796 u64 64) u116 116),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5198 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1498 u94 94),Z5843,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u47 Z2415 47),(R Z6997 u94 94),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3415⟩,⟨⟨(R u15 Z716 15),(R Z5368 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1782,(R Z6162 u116 116),Z1782,Z1782⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7256 u64 64) u94 94),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3732⟩⟩,⟨⟨⟨Z35,Z4298,Z35,Z35⟩,⟨(R u86 Z1103 86),(R Z5655 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2067,Z6506,Z2067,Z2067⟩,⟨(R Z2906 u116 116),(R Z7648 u94 94),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4584 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1305,(R Z5756 u106 106),Z1305,Z1305⟩,⟨Z2295,(R Z6805 u64 64),Z2295,Z2295⟩,Z3183⟩,⟨⟨(R u68 Z574 68),Z5250,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1569 15),Z5962,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2469,Z7076,Z2469,Z2469⟩,Z3505⟩,⟨⟨(R u78 Z797 78),Z5395,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1827 4),Z6238,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z7356 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4398,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1147,Z5675,Z1147,Z1147⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R (R Z7695 u94 94) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4646,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),(R Z5781 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2350,Z6893,Z2350,Z2350⟩,Z3293⟩,⟨⟨(R u78 Z631 78),Z5277,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1627 32),Z6030,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2504 u111 111),(R (R Z7136 u64 64) u94 94),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3594⟩,⟨⟨(R u86 Z895 86),Z5525,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1874 53),(R Z6310 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z7426,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4488,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,Z5701,Z1181,Z1181⟩,⟨Z2159,(R Z6650 u64 64),Z2159,Z2159⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7747 u64 64) u94 94),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4688,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1423 91),Z5812,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2390 78),(R Z6936 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3341⟩,⟨⟨(R u78 Z696 78),(R Z5330 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨Z2582,Z7190,Z2582,Z2582⟩,Z3671⟩,⟨⟨(R u91 Z961 91),(R Z5545 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1948,Z6374,Z1948,Z1948⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7452 u64 64) u94 94),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4260,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),Z5570,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2036,(R Z6454 u94 94),Z2036,Z2036⟩,⟨Z2865,(R Z7587 u64 64),Z2865,Z2865⟩⟩,⟨⟨Z225,(R Z4548 u103 103),Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z5733 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6740,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7814 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z5206,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1507,Z5849,Z1507,Z1507⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7005,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3424⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5373 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1790,Z6174,Z1790,Z1790⟩,⟨Z2670,(R Z7286 u64 64),Z2670,Z2670⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4309,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1118 86),(R Z5662 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2072,(R Z6534 u94 94),Z2072,Z2072⟩,⟨(R Z2910 u116 116),Z7654,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4588 u106 106),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1316,(R Z5761 u106 106),Z1316,Z1316⟩,⟨Z2320,(R Z6840 u94 94),Z2320,Z2320⟩,(R Z3207 u94 94)⟩,⟨⟨(R u68 Z583 68),(R Z5260 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1597 91),Z5975,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2492,Z7082,Z2492,Z2492⟩,Z3540⟩,⟨⟨(R u1 Z817 1),Z5401,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),Z6258,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7362,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4408,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,Z5680,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6598 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z7703 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4652,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1379 91),(R Z5788 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,Z6902,Z2356,Z2356⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z635 78),Z5286,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6046,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨Z905,Z5531,Z905,Z905⟩,⟨(R u117 Z1905 117),Z6326,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z7433 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4508,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1202 32),(R (R Z5709 u103 103) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u47 Z2194 47),(R Z6666 u116 116),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2979 121),(R Z7754 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1435 124),Z5819,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u47 Z2403 47),Z6941,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3355⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5334,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,⟨(R Z2610 u116 116),Z7197,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3684⟩,⟨⟨(R u4 Z976 4),(R Z5550 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z6394 u116 116),Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z7462,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4274 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5577,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2044,Z6470,Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R Z7633 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4556 u106 106),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5742 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2268 u60 60),Z6779,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7823,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z5228,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1555 32),Z5859,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2455 47),(R Z7021 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3488⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5378 u106 106),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R Z1813 u103 103),(R Z6194 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2691 u60 60),(R Z7297 u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4374,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5666 u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2078 u103 103),(R Z6544 u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7666 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4614,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u94 94),(R Z5766 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2339,(R Z6862 u64 64),Z2339,Z2339⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z5266 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1609 32),Z5994,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2496,Z7109,Z2496,Z2496⟩,Z3563⟩,⟨⟨(R u65 Z845 65),Z5407,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z6274,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z7387 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4418,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,Z5685,Z1164,Z1164⟩,⟨(R Z2131 u106 106),Z6610,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7732 u64 64) u116 116),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z373 68),Z4666,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5795,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2365,Z6912,Z2365,Z2365⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z680 78),Z5292,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1680,Z6066,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7173,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩,⟨⟨Z924,(R Z5535 u103 103),Z924,Z924⟩,⟨Z1924,(R Z6346 u64 64),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z7440,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4516 u103 103) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1212 86),(R (R Z5715 u103 103) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u47 Z2206 47),(R Z6686 u64 64),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 Z3013 57),(R Z7759 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4716,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,Z5830,Z1469,Z1469⟩,⟨(R u47 Z2407 47),(R Z6958 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3373⟩,⟨⟨(R u15 Z707 15),Z5354,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1744,(R Z6130 u94 94),Z1744,Z1744⟩,⟨Z2621,(R Z7228 u94 94),Z2621,Z2621⟩,Z3707⟩,⟨⟨(R u4 Z986 4),Z5555,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R Z6410 u94 94),Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R Z7477 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4210 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4234,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z5561,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1985 47),Z6426,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2833 117),(R (R Z7488 u64 64) u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4524 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1233 u96 96),(R Z5723 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2230,Z6714,Z2230,Z2230⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R Z7775 u64 64),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4731,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1495 u94 94),Z5838,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u47 Z2412 47),(R Z6991 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3382⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5365 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1763 u106 106),Z6146,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7251 u94 94),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z5586,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2053,(R Z6492 u64 64),Z2053,Z2053⟩,⟨Z2900,(R Z7642 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4570 u106 106),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1299,(R Z5752 u103 103),Z1299,Z1299⟩,⟨(R u124 Z2285 124),Z6793,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3180 u64 64),(R (R Z7848 u64 64) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5247 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5871,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 Z2463 47),(R (R Z7036 u64 64) u116 116),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3498⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5389,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z7333 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z5672,Z1135,Z1135⟩,⟨Z2083,(R (R Z6564 u94 94) u116 116),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z7687 u64 64) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4634,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1340 u94 94),(R Z5772 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2347 u111 111),(R Z6880 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u15 Z615 15),(R Z5272 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1618 32),Z6014,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2501 u111 111),(R Z7132 u94 94),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3589⟩,⟨⟨(R Z885 u22 22),(R Z5521 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1862 68),Z6298,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z7423,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4474 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,Z5694,Z1178,Z1178⟩,⟨Z2154,Z6630,Z2154,Z2154⟩,⟨(R u57 Z2954 57),(R Z7743 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4676,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1406 32),Z5802,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u78 Z2383 78),Z6928,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3331⟩,⟨⟨(R u78 Z689 78),Z5312,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z6086,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7184,Z2576,Z2576⟩,Z3645⟩,⟨⟨(R Z942 u27 27),(R Z5542 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1942,(R Z6362 u94 94),Z1942,Z1942⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7448 u94 94),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4250,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z5566,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z6446 u64 64),Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R Z7545 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4538 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),(R Z5728 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6723,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z7801 u116 116),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z5201,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1499,Z5845,Z1499,Z1499⟩,⟨(R u47 (R u15 Z2416 15) 47),(R (R Z6999 u94 94) u116 116),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3417⟩,⟨⟨(R u15 Z717 15),(R Z5369 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1787,(R Z6163 u116 116),Z1787,Z1787⟩,⟨(R Z2665 u123 123),(R Z7264 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4300,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5656 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2068,Z6510,Z2068,Z2068⟩,⟨(R Z2907 u116 116),(R (R Z7650 u94 94) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z304,(R Z4585 u106 106),Z304,Z304⟩,⟨Z1310,(R Z5757 u106 106),Z1310,Z1310⟩,⟨(R u47 Z2296 47),(R Z6828 u64 64),(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u68 Z577 68),Z5251,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1590 91),Z5966,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2472,Z7078,Z2472,Z2472⟩,Z3536⟩,⟨⟨(R u78 Z799 78),Z5396,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1828 4),Z6242,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z7358 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4400,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5676,Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6578,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),(R (R Z7696 u64 64) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4647,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1372 91),(R Z5782 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2351,(R Z6899 u116 116),Z2351,Z2351⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z632 78),Z5278,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6034,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2505 u111 111),(R Z7144 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3595⟩,⟨⟨(R u86 Z897 86),Z5527,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1879 53),Z6314,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4490,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,Z5704,Z1182,Z1182⟩,⟨Z2161,(R Z6652 u64 64),Z2161,Z2161⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7749 u94 94),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4690,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5813,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u78 Z2394 78),Z6937,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3351⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5331,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1717,Z6102,Z1717,Z1717⟩,⟨Z2585,(R Z7192 u94 94),Z2585,Z2585⟩,Z3672⟩,⟨⟨Z966,(R Z5546 u106 106),Z966,Z966⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7455,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4268,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5571,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2038,Z6458,Z2038,Z2038⟩,⟨Z2878,(R Z7593 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z228,(R Z4550 u103 103),Z228,Z228⟩,⟨(R u121 Z1271 121),(R Z5734 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,(R Z6746 u116 116),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7817 u64 64) u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5224 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1513 32),Z5852,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7008 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3430⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5374 u106 106),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1793,Z6178,Z1793,Z1793⟩,⟨Z2672,(R Z7289 u64 64),Z2672,Z2672⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4310,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5663 u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2073,(R Z6538 u94 94),Z2073,Z2073⟩,⟨(R Z2911 u116 116),Z7655,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4592,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1317,(R Z5762 u106 106),Z1317,Z1317⟩,⟨Z2326,(R (R Z6846 u94 94) u116 116),Z2326,Z2326⟩,(R Z3208 u94 94)⟩,⟨⟨(R u68 Z586 68),(R Z5261 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5978,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2493,Z7088,Z2493,Z2493⟩,Z3543⟩,⟨⟨Z833,Z5402,Z833,Z833⟩,⟨(R u4 Z1836 4),Z6262,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7364,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4414,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1160,Z5681,Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R Z6600 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7704 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4656,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1381 91),Z5789,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,Z6906,Z2359,Z2359⟩,(R u124 Z3302 124)⟩,⟨⟨Z644,Z5288,Z644,Z644⟩,⟨(R (R u32 Z1632 32) u64 64),Z6050,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3614⟩,⟨⟨(R u86 Z908 86),(R (R Z5532 u103 103) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1907 117),Z6330,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R Z7434 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3868⟩⟩,⟨⟨⟨Z175,Z4510,Z175,Z175⟩,⟨(R Z1205 u22 22),(R (R Z5710 u103 103) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u47 Z2195 47),(R Z6670 u64 64),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2981 121),(R Z7755 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4704,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5821,Z1447,Z1447⟩,⟨(R u47 Z2404 47),Z6942,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3357⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5339,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨Z2611,Z7198,Z2611,Z2611⟩,Z3690⟩,⟨⟨(R u4 Z978 4),Z5551,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,(R Z6398 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z7466 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5579,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2046,Z6474,Z2046,Z2046⟩,⟨Z2893,Z7634,Z2893,Z2893⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4558 u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1279 121),(R Z5743 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,Z6785,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7836 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z5229,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5862,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 Z2456 47),Z7023,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3489⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5380 u106 106),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R Z1814 u103 103),Z6202,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2692 u60 60),Z7298,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4376,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5667 u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2079 u103 103),(R Z6546 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2920 57),(R Z7672 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u94 94),(R Z5767 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2342 u111 111),(R Z6872 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3246⟩,⟨⟨(R u68 Z592 68),(R Z5267 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1611 32),Z5998,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2497,(R Z7117 u64 64),Z2497,Z2497⟩,Z3566⟩,⟨⟨Z859,Z5410,Z859,Z859⟩,⟨(R u68 Z1851 68),Z6278,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R Z7394 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4419,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z5686,Z1165,Z1165⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨Z2946,(R Z7733 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),Z4668,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5797,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2370 u14 14),Z6913,(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3317⟩,⟨⟨(R u78 Z682 78),Z5294,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7176,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨Z930,(R Z5537 u103 103),Z930,Z930⟩,⟨Z1929,(R Z6348 u64 64),Z1929,Z1929⟩,⟨(R u53 Z2761 53),(R Z7442 u116 116),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4518 u103 103),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1215,(R (R Z5716 u103 103) u106 106),Z1215,Z1215⟩,⟨(R u47 Z2207 47),(R Z6694 u116 116),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u124 Z3090 124),(R (R Z7762 u64 64) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z436,Z4718,Z436,Z436⟩,⟨Z1470,Z5831,Z1470,Z1470⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6970 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3375⟩,⟨⟨(R u15 Z708 15),Z5355,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2622,Z7234,Z2622,Z2622⟩,Z3710⟩,⟨⟨(R u4 Z987 4),Z5557,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,(R Z6412 u94 94),Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z7478 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4212 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25244 ok25244)
