import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s34819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 140751448440880) (lf 90117)) (node (lf 7046766631) (lf 8486313017503677579310) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022435873004388378) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 140752387686414) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253509) (lf 1026915281966759980) (lf 140752388079678) (lf 1253509)) (node (lf 61027123585039) (lf 9150566944242804670516) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443449541) (lf 1022425979412856888) (lf 16443449541) (lf 16443449541)) (node (lf 2007157) (lf 8117288050842128351254) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1144016568860000314) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 1117019159478976590) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245001371) (lf 936826797213990924) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 140751448260634) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120956615032972) (lf 1144046255204073479) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094074925) (lf 124808529543180) (lf 4094074925) (lf 4094074925)) (node (lf 57731273498697) (lf 6051252710184853962766) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506479) (lf 7010555471708161441828) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204359) (lf 3506539) (lf 1044949475108126776) (lf 1204359)) (node (lf 15637881001) (lf 1116988373153202222) (lf 15637881001) (lf 15637881001)) (node (lf 745547) (lf 124808529707040) (lf 745547) (lf 745547)) (node (lf 202317723713584) (lf 1153009475469443092) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11476770955) (lf 963865986829303854) (lf 122060556337244) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 9372062981116543303732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 120952923586620) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 828744798835245078) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1035945570965700694) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 9372026971011221946454) (lf 12416508055) (lf 12416508055)) (node (lf 17047478490) (lf 7231862344203410636812) (lf 17047478490) (lf 17047478490)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 6509830161) (lf 8043591158634331406380) (lf 6509830161) (lf 6509830161)) (node (lf 140200551866543) (lf 124804099702798) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835916005) (lf 6494001589552452780046) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473723) (lf 140748494700580) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3473785) (lf 122059078811708) (lf 1220741)) (node (lf 1417261) (lf 9150611976940543574062) (lf 1417261) (lf 1417261)) (node (lf 1504262753983479878) (lf 114360215953444) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 9445818464107210014928) (lf 1153022669609173012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3154255887) (lf 98964972617780) (lf 3154255887) (lf 3154255887)) (node (lf 11879702697) (lf 981886979791339578) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 1022425980218163268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 999906879482658838) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 125353251864672) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119913) (lf 1080989262411497568) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731139018789) (lf 1153025967607234572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 122056528592928) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 981879282807193644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153025970560958624) (lf 81370504724500) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 8855486620552901755048) (lf 936849887092736014) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 8560081975002093977638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598023) (lf 3539327) (lf 8560172060188781084734) (lf 598023)) (node (lf 130303739076749) (lf 981883680853704756) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 140752723427366) (lf 1728707) (lf 1728707)) (node (lf 13651122103079349665842) (lf 1153040261795479572) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456911) (lf 1116991671687872519) (lf 11879456911) (lf 11879456911)) (node (lf 1532083) (lf 9150620990736868098106) (lf 1532083) (lf 1532083)) (node (lf 16711885015) (lf 16846143696) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 999887088541499418) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 9372026979807314968678) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 6493929531958414721038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 990906277968969760) (lf 3178789) (lf 3178789))) (node (node (lf 10847144904496058220550) (lf 1144008871808598060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 1022425977131155478) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 999906878945787918) (lf 2056431) (lf 2056431)) (node (lf 3211609) (lf 8560118009296671146032) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 140752387964976) (lf 548871)) (node (lf 3825606697) (lf 837765193437495342) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1044959918455324698) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 936831195797438484) (lf 8523735087) (lf 8523735087))) (node (node (lf 1384593) (lf 1035922479140667399) (lf 122059750932548) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1080962874132398132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 124809469427768) (lf 14832672917) (lf 14832672917)) (node (lf 958565) (lf 738672806287671318) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 9060483150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 8412697199984778100822) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224362949183415074970) (lf 666609714691473420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 1153049058291286042) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4228128795) (lf 1144050653250650119) (lf 4228128795) (lf 4228128795)) (node (lf 69823216705583) (lf 1044959917515800588) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 7010483402019495477262) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 828752495416639524) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1153042463234687032) (lf 1335435)) (node (lf 3959791659) (lf 9371909855430677545006) (lf 3959791659) (lf 3959791659)) (node (lf 119860392116362) (lf 138003608764448) (lf 119860392116362) (lf 119860392116362)) (node (lf 141303419363537) (lf 8117306064141126238228) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 140753059315816) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1026922976333381690) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 16846143548) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1153022669743390742) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1144031962022789206) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 1080983764853325914) (lf 12013854871) (lf 12013854871)) (node (lf 1585320401323098144) (lf 1153012773467504652) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3383707) (lf 999895885037305888) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 17248542905) (lf 114358739558414) (lf 17248542905) (lf 17248542905)) (node (lf 132506789404873) (lf 999890386271125518) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162431) (lf 999903581887250468) (lf 3162431) (lf 3162431)))) (node (node (node (lf 122887) (lf 3391869) (lf 14899871804) (lf 122887)) (node (lf 33538393350181) (lf 9371981913024715604014) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920480632667160590) (lf 124809469263908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818464106941382832) (lf 122055723286548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 79174434898054) (lf 981883683739484212) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 124809469526084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 990906277297881110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416393365) (lf 126452763508832) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 1117019159478976608) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132901) (lf 1153040261258608652) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 8117423164328507850784) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 963864884700430380) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 124808529608724) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 855761998687207438) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 140748628918310) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 972891881472720958) (lf 335889)) (node (lf 1062946280693907596) (lf 1116991671688085556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 124806381404208) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 9372062984415078187066) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 1022438076188426328) (lf 16711885001) (lf 16711885001)) (node (lf 25502318684) (lf 936845489851465754) (lf 25502318684) (lf 25502318684))) (node (node (lf 14832378011) (lf 1117018060839911524) (lf 14832378011) (lf 14832378011)) (node (lf 11584834534455803985946) (lf 1022395190134030348) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 131407277777063) (lf 7305586271203111387150) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 8117540257918819696672) (lf 3309861) (lf 3309861))) (node (node (lf 11745435815) (lf 9371972904725949218860) (lf 11745435815) (lf 11745435815)) (node (lf 118210990497987) (lf 124809469149206) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859755) (lf 1153030365788028942) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 122057602334768) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 990893079265771576) (lf 548883)) (node (lf 11879653543) (lf 8412553062806469427246) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022408385615937568) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 1153006176934510612) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646761) (lf 1116987274514333740) (lf 140752388128836) (lf 1646761)) (node (lf 97318524477583) (lf 8855464075059188760628) (lf 97318524477583) (lf 97318524477583)) (node (lf 990910679371776148) (lf 104460248924220) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2040053) (lf 1153011674626949142) (lf 2040053) (lf 2040053))) (node (node (lf 1243022086067363844) (lf 131950321729614) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098977826827436180) (lf 9371927891819419615318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321755) (lf 999881590043754508) (lf 6510321755) (lf 6510321755)) (node (lf 17249067257) (lf 738678303845810208) (lf 17249067257) (lf 17249067257))) (node (node (lf 1812127759) (lf 783720899605282860) (lf 1812127759) (lf 1812127759)) (node (lf 1564859) (lf 1022399588314824718) (lf 1564859) (lf 1564859)) (node (lf 62129454227497) (lf 1153009475066789902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178809) (lf 8560118002699601379364) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3506545) (lf 990896377800671292) (lf 1597603)) (node (lf 12550774955) (lf 8855419035764380090414) (lf 12550774955) (lf 12550774955)) (node (lf 6241689613) (lf 1022408385884373028) (lf 6241689613) (lf 6241689613)) (node (lf 132507057856721) (lf 6789194534027151147028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155085) (lf 1080959577006932014) (lf 140753059430504) (lf 1155085)) (node (lf 62125695688721) (lf 1144016568389845050) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415255) (lf 17181728828) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 140747555176470) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 16577257623) (lf 9371972930014716657754) (lf 16577257623) (lf 16577257623)) (node (lf 843875) (lf 1153018271025725452) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 7969822190140798730272) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 7896044227642150830124) (lf 11476983971) (lf 11476983971)) (node (lf 12416589985) (lf 138003608616974) (lf 12416589985) (lf 12416589985)) (node (lf 132506789388489) (lf 7305703364793423233038) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 1044949473765949476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 3506557) (lf 140751984590908) (lf 1171591)) (node (lf 11068316686594672508964) (lf 837768491972378676) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16107839632) (lf 1022413883576811558) (lf 16107839632) (lf 16107839632)) (node (lf 958547) (lf 999903580813508628) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 98965106982964) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 1080966172667281466) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 1022435875957178438) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 1153040261929697302) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139161) (lf 131948912312327) (lf 14564139161) (lf 14564139161)) (node (lf 1515689) (lf 1144050653250650208) (lf 1515689) (lf 1515689)) (node (lf 134705543946405) (lf 7010429358823966933006) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227927) (lf 936856485370560544) (lf 3227927) (lf 3227927))) (node (node (lf 8412490009117514285188) (lf 8412697176895033917484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 140752723279892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 122055320633358) (lf 614443) (lf 614443)) (node (lf 3440975) (lf 122059750686758) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598057) (lf 837764092583575559) (lf 140751448555582) (lf 598057)) (node (lf 34637904994347) (lf 8412679166894570913844) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352197) (lf 1022438073504071728) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 999883789738131478) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 102263641866298) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834773) (lf 1080983764853276750) (lf 33538661834773) (lf 33538661834773)) (node (lf 1558296054712647754) (lf 122060555444316) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 208914994659388) (lf 855768595756974106) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10805747853) (lf 1080990363332509798) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998078634) (lf 1022407284762116108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394310) (lf 999881590177972238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 1153042461624074272) (lf 3227943) (lf 3227943))) (node (node (lf 127005338427555) (lf 9150666019036560490540) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035937878814244998) (lf 1022405086678351898) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 1044949472289554446) (lf 16175177901) (lf 16175177901)) (node (lf 3490139) (lf 8117423173124600873008) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1153025970560024632) (lf 1204357)) (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 124805307662368) (lf 15638143177) (lf 15638143177)) (node (lf 1144046262788341934) (lf 936836693355659284) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812045835) (lf 837765197128482862) (lf 990910679236706392) (lf 1812045835)) (node (lf 105015105904807) (lf 9150620987438333214772) (lf 105015105904807) (lf 105015105904807)) (node (lf 1098999269854576788) (lf 13959454780) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007221) (lf 7010555464011580047382) (lf 2007221) (lf 2007221))) (node (node (lf 12147957909) (lf 981902375437156438) (lf 12147957909) (lf 12147957909)) (node (lf 12416606359) (lf 9371972927815693402198) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612375) (lf 999887087601975308) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 8560027928508030550048) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580436119574) (lf 9371729710346070769708) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 2089151) (lf 1022408384407977998) (lf 2089151) (lf 2089151)) (node (lf 108807456308923179341512744) (lf 8117306060842591354894) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309881) (lf 114360215633956) (lf 3309881) (lf 3309881)))) (node (node (node (lf 172037) (lf 3375481) (lf 114362363183164) (lf 172037)) (node (lf 11745452171) (lf 1035923578652721198) (lf 11745452171) (lf 11745452171)) (node (lf 1495245658788495372) (lf 124805576097828) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 141303419314385) (lf 828743699323617300) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11610988683) (lf 1116988374160179246) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914795094032) (lf 8486466146488078221370) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 124809469476926) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023639) (lf 999903580947726358) (lf 2023639) (lf 2023639))) (node (node (lf 3825475609) (lf 1117012563415990362) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 9150666044325327929434) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1892579) (lf 114358605021196) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 855771894291857440) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 8486340038001930223660) (lf 1351717) (lf 1351717)) (node (lf 104465954111648) (lf 1022405086275698708) (lf 104465954111648) (lf 104465954111648)) (node (lf 136905372803273) (lf 999895883829346318) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 140752387866660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 57349) (lf 3408255) (lf 17181687868) (lf 57349)) (node (lf 95119232770189) (lf 8486340042399976734772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1153030366190682132) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 8855464078357723643962) (lf 1482931) (lf 1482931)) (node (lf 12691792317210438467608) (lf 140754334302278) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445854497302812360888) (lf 1153049058022850582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 139646903238752) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 9150666049822886068324) (lf 12416622761) (lf 12416622761)) (node (lf 9003056068993060733092) (lf 1153002877996924942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 936857584882204704) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 1026915279752134700) (lf 1368103) (lf 1368103)) (node (lf 13490495683) (lf 1022407285433204758) (lf 13490495683) (lf 13490495683)) (node (lf 2056429) (lf 8117423154432903200782) (lf 2056429) (lf 2056429)) (node (lf 3359063) (lf 140752387883046) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253511) (lf 94564442800133) (lf 1153040264614051902) (lf 1253511)) (node (lf 34637904994319) (lf 981883681256456244) (lf 34637904994319) (lf 34637904994319)) (node (lf 14161584277) (lf 140754334122032) (lf 14161584277) (lf 14161584277)) (node (lf 1859795) (lf 720658407778156566) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1080966172666970117) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 139646433230926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558295504352788506) (lf 127558584352872) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 210015244697662) (lf 936853186432974874) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 87971266199692) (lf 1117024657909678192) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227823600260169882) (lf 124803965485068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 7010456380421731205134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 936839992964333604) (lf 3522861) (lf 3522861))) (node (node (lf 1384489) (lf 810743595673223214) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 124804905009178) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 999920073085517838) (lf 7584211047) (lf 7584211047)) (node (lf 3408225) (lf 1153029268558086192) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 1153040263674527792) (lf 90119)) (node (lf 3288670245) (lf 8855247898978539700270) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022438072027676698) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 1153049057485979662) (lf 7449927759) (lf 7449927759))) (node (node (lf 1384581) (lf 1026915279751708679) (lf 1153049060707205182) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 9371927873127721943092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 124808529903672) (lf 14564237461) (lf 14564237461)) (node (lf 991349) (lf 999887088273063958) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 1144016568994218042) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1117024657037197390) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 999877191997177868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358756543) (lf 1153040262198132762) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120957017686156) (lf 1144046255808168048) (lf 120957017686156) (lf 120957017686156)) (node (lf 1423171021246464044) (lf 1022435872064864268) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731273498665) (lf 6125039686479826386958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522863) (lf 999895885305741348) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335431) (lf 3539307) (lf 140751448506424) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1144009971320078382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 1022435873407041568) (lf 6107553867) (lf 6107553867)) (node (lf 202317723664432) (lf 6493992585651732906004) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 13624254603) (lf 981880385204600878) (lf 1044956073788506204) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 963872580610670650) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788950) (lf 124809334456380) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 936849887629606934) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429659287) (lf 1035945571099918422) (lf 14429659287) (lf 14429659287)) (node (lf 16577405079) (lf 9372062999808240975958) (lf 16577405079) (lf 16577405079)) (node (lf 17047478486) (lf 936838891842076684) (lf 17047478486) (lf 17047478486)) (node (lf 3482023) (lf 1153012774809681952) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455625232) (lf 810742497369554988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325167) (lf 1022421578547707918) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659657) (lf 7305658328797149446158) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506491) (lf 936853187104063524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3187075) (lf 140750776483900) (lf 1351813)) (node (lf 26941055131661) (lf 9371972905825460846638) (lf 26941055131661) (lf 26941055131661)) (node (lf 1504245711217672206) (lf 124808529739812) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 9445818464107210014896) (lf 855765297222090772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5301985295) (lf 98961281417223) (lf 5301985295) (lf 5301985295)) (node (lf 11879702673) (lf 8412697184591615311930) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 124808530001988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 936857584211116054) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 125351037239303) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423310975000) (lf 1117018059967332448) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 13134604255219359170628) (lf 122059750473740) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195157) (lf 1044923081459990560) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044227608580) (lf 1026915279751987244) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140749837828256) (lf 124804502355988) (lf 140749837828256) (lf 140749837828256)) (node (lf 9150634525732254580904) (lf 7969822180245194080270) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 1153018272770555942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204805) (lf 95666437472263) (lf 936857586895470654) (lf 204805)) (node (lf 792728653582860428) (lf 98962489589812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 140754334040102) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 1153042460818767892) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 1116991672695062580) (lf 14026940559) (lf 14026940559)) (node (lf 1466531) (lf 9371981919621785370682) (lf 1466531) (lf 1466531)) (node (lf 14564384921) (lf 127558584238184) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 1153009475872096282) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 1035953265466703879) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 9372063008604333998182) (lf 34638710399003) (lf 34638710399003)) (node (lf 108203214782563847118798886) (lf 6789077437138304417806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 122059750637600) (lf 3195173) (lf 3195173))) (node (node (lf 10847144907794660253702) (lf 8486529189186280128556) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687899719) (lf 124808529625110) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958091) (lf 1153029266276384782) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 1153022671488221232) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 1153049059767681072) (lf 155659)) (node (lf 7046832169) (lf 7896044228741662457902) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 140752723329050) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 999881590580625428) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646737) (lf 1035922481355735084) (lf 1044949475913433156) (lf 1646737)) (node (lf 97318524510375) (lf 1116991671688233012) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482261) (lf 1044959920468590648) (lf 16443482261) (lf 16443482261)) (node (lf 958517) (lf 936838892513165334) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 125353251864654) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 8486484176279750525014) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 936830095748923404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 6125057710773940551712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214780943) (lf 6641611587432091074604) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 140752723214348) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 936836692953006094) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 7010591500505180471332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3441009) (lf 140752388030520) (lf 1597579)) (node (lf 3959808043) (lf 981880382721572910) (lf 3959808043) (lf 3959808043)) (node (lf 6241738821) (lf 1044959918857977888) (lf 6241738821) (lf 6241738821)) (node (lf 141303419363505) (lf 999889287162134548) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476885643) (lf 1035923578652311557) (lf 1153042465382170712) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1035930175722340410) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 127550328954940) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 855766396733718550) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910037) (lf 119855693693018) (lf 1677910037) (lf 1677910037)) (node (lf 12819161239) (lf 1117012562409160794) (lf 12819161239) (lf 12819161239)) (node (lf 193520556802080) (lf 7010555458514021908492) (lf 193520556802080) (lf 193520556802080)) (node (lf 3178761) (lf 1153018272367902752) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 9150395803058917769260) (lf 11208532131) (lf 11208532131)) (node (lf 12819243169) (lf 124808529559566) (lf 12819243169) (lf 12819243169)) (node (lf 136904835915977) (lf 1153012773601722382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 1153025969217847332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3416479) (lf 127557308317756) (lf 188423)) (node (lf 26941055082509) (lf 9150666020136072118318) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107839688) (lf 1044959919126413348) (lf 16107839688) (lf 16107839688)) (node (lf 9445818463007429755056) (lf 140747420958740) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95667176464518) (lf 98962489376773) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686381) (lf 9371927876426256826426) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 1044959921273897028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 122059750555670) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14563877013) (lf 126450683084807) (lf 14563877013) (lf 14563877013)) (node (lf 1515701) (lf 1144040757645852768) (lf 1515701) (lf 1515701)) (node (lf 134705812644037) (lf 140752387670028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 999903581618815008) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 8412679162496524402732) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 1022435872601735188) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 114358739238926) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 8117423167627042734118) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 810742494416699399) (lf 990906279982235710) (lf 598033)) (node (lf 1062944631225090188) (lf 1144013269854961716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 693636810013884438) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 963872583899070522) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 117654187327566) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 1044959922616074328) (lf 16711884953) (lf 16711884953)) (node (lf 25502318652) (lf 1153018271965249562) (lf 25502318652) (lf 25502318652))) (node (node (lf 10403094669) (lf 1117018059967332359) (lf 10403094669) (lf 10403094669)) (node (lf 11584825526706189451290) (lf 1022399588180606988) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 128108608413863) (lf 936831195394785294) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326245) (lf 999917875270189088) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 8855473077860397006892) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 138003608682518) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 972891878251495438) (lf 1663147) (lf 1663147)) (node (lf 3359067) (lf 140749300006960) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3506535) (lf 122058139205688) (lf 548899)) (node (lf 12416524455) (lf 8486340039101441851438) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022413883174158368) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 6051252713483388846100) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767374980) (lf 1116987273641295879) (lf 990906280519106630) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 9150611980239078457396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854691476) (lf 107758783856700) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114357) (lf 7305658333195195957270) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925139) (lf 136348368306254) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296204436) (lf 1080981565830070358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 761947) (lf 1153003977374351372) (lf 761947) (lf 761947)) (node (lf 17249067249) (lf 936838893184253984) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228079639) (lf 8412499018511429255212) (lf 4228079639) (lf 4228079639)) (node (lf 12819325103) (lf 1022401787338113038) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 738668408241160206) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211577) (lf 1153022670682914852) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 122058541875260) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 9150566940944269787182) (lf 11611234443) (lf 11611234443)) (node (lf 182525104832580) (lf 1022413883442593828) (lf 182525104832580) (lf 182525104832580)) (node (lf 132507057856689) (lf 792714902304587796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3020038157) (lf 1080959577141149742) (lf 3020038157) (lf 3020038157)) (node (lf 62125695672337) (lf 8043744288718243676218) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631495) (lf 17181925436) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 936853186164539414) (lf 2089207) (lf 2089207))) (node (node (lf 2214797333) (lf 1117012562409111557) (lf 2214797333) (lf 2214797333)) (node (lf 855785096216887446) (lf 8855473103149164445786) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 811075) (lf 936849886958518284) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 999900283083882528) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 17248493745) (lf 1044959917650018318) (lf 17248493745) (lf 17248493745)) (node (lf 132506789388457) (lf 936845489046159374) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 140751448342564) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3539325) (lf 122060555386940) (lf 1237127)) (node (lf 11068316684945203691532) (lf 7896044232040197341236) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131955422724240) (lf 1022418281623388198) (lf 131955422724240) (lf 131955422724240)) (node (lf 958515) (lf 1153025968144105492) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 1026919680013271092) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 1116994970223116346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882121) (lf 1022438074980466758) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 999920073622388758) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822190145161576596) (lf 131950455947360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515673) (lf 8855473108646722584676) (lf 1515673) (lf 1515673)) (node (lf 9003074085041039229124) (lf 936830095883141134) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 999906880153747488) (lf 3326231) (lf 3326231))) (node (node (lf 8412526037914533249156) (lf 8855419034664868462636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 140754333892628) (lf 1613893) (lf 1613893)) (node (lf 1630363544824922154) (lf 140747018305550) (lf 1630363544824922154) (lf 1630363544824922154)) (node (lf 3457359) (lf 1044949473900167206) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926106668) (lf 8117540274411494113342) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 8855401024664405458996) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352149) (lf 124809469362224) (lf 14564352149) (lf 14564352149)) (node (lf 2056419) (lf 1153006177068728342) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1117012562409111630) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558296054712647706) (lf 1044959922884509788) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 2089087) (lf 114359544545306) (lf 2089087) (lf 2089087))) (node (node (lf 14832378005) (lf 1080990363466727526) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078618) (lf 1022408384273760268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 8559964868217642598414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 1044957170078908448) (lf 3309863) (lf 3309863))) (node (node (lf 15503515811) (lf 9372026947921477763116) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1022407285701640218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 140751448162318) (lf 15906676909) (lf 15906676909)) (node (lf 3539291) (lf 999903582692556848) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 936856486981173304) (lf 1335429)) (node (lf 15637749925) (lf 981880382318821422) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1022421579755667488) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385))) (node (node (lf 1812062219) (lf 837765197262700590) (lf 122060287901784) (lf 1812062219)) (node (lf 96218744414351) (lf 9371981916323250487348) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 15235416124) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 936845489583030294) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253525) (lf 117656670437462) (lf 1253525) (lf 1253525)) (node (lf 12819308711) (lf 9150621006130030886998) (lf 12819308711) (lf 12819308711)) (node (lf 139652943790294) (lf 1153009474932572172) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195139) (lf 1153011675298037792) (lf 3195139) (lf 3195139))) (node (node (lf 1288063580436119566) (lf 6862999537914772619308) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17114325167) (lf 1022413881966198798) (lf 17114325167) (lf 17114325167)) (node (lf 108807751456828358694338600) (lf 999889286759481358) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326265) (lf 972867685371576356) (lf 3326265) (lf 3326265)))) (node (node (node (lf 303109) (lf 3408249) (lf 122058944577596) (lf 303109)) (node (lf 12550758563) (lf 1080959575597514798) (lf 12550758563) (lf 12550758563)) (node (lf 182525104783372) (lf 1022421580024102948) (lf 182525104783372) (lf 182525104783372)) (node (lf 141303419314353) (lf 7010591491709087449108) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11611021453) (lf 1144009971790233646) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 8855401027962940342330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 138003609010238) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8560145016600784257046) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 1144034160575987717) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287171734) (lf 9372026973210245202010) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859779) (lf 122055186415628) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 114359947198496) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 8855274919476792344620) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750240546992) (lf 1022407285298987028) (lf 140750240546992) (lf 140750240546992)) (node (lf 136905372803241) (lf 8560081961807954444302) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 1153049058962374692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139271) (lf 3441023) (lf 140753058463804) (lf 139271)) (node (lf 97318390243469) (lf 8855274923874838855732) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 124808529756198) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 122059750539284) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1035926877187244039) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 124809066971224) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812229816) (lf 720660606801412122) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 139646433230855) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 9372026978707803340900) (lf 16711622837) (lf 16711622837)) (node (lf 9003074083391570215076) (lf 5682272792713718054926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 8560181050895361425440) (lf 3211553) (lf 3211553))) (node (node (lf 56628003282983) (lf 1035922479141093420) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543875) (lf 1022418280549646358) (lf 15369543875) (lf 15369543875)) (node (lf 1941707) (lf 999903580410855438) (lf 1941707) (lf 1941707)) (node (lf 3408215) (lf 1153049059096592422) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384583) (lf 94566926254124) (lf 999920076306743358) (lf 1384583)) (node (lf 61027123601455) (lf 8412697181293080428596) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832836805) (lf 101161714024504) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1080966172666970119) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 1080989262411497550) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350219) (lf 17181728990) (lf 122610379350219) (lf 122610379350219)) (node (lf 210015244632126) (lf 999903581216161818) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 990879889287708812) (lf 1117024658043895920) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 33539064504365) (lf 1022421578413490188) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 936833394418073614) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1153012775078117412) (lf 3359023) (lf 3359023))) (node (node (lf 2751782949) (lf 8043591159733843034158) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022421579353014298) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 8560280120191559106574) (lf 8523751535) (lf 8523751535)) (node (lf 3440993) (lf 1153030368069730352) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 999920075367219248) (lf 155655)) (node (lf 3825541157) (lf 9150395804158429397038) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 124809469181978) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646725) (lf 1035922479140667397) (lf 1153030369411907652) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 1026919677798645812) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443449493) (lf 1022435875017654328) (lf 16443449493) (lf 16443449493)) (node (lf 8121131109) (lf 1153009475603660822) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 6443089925) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1144046255204073550) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1152999579327774732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203773386943) (lf 999920073890824218) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214813719) (lf 1144050653250650117) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 1022438071088152588) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 8560081973902582349860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1153040264211398712) (lf 1597575)) (node (lf 1400875) (lf 8043744282121173909550) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022438072430329888) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363561) (lf 7010501419716539875348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403045515) (lf 95666437881902) (lf 140752254009436) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 981886979388588090) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110882003) (lf 14898978876) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 7969822184643240591382) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 1080981567239487574) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 1026940568519573594) (lf 12819259559) (lf 12819259559)) (node (lf 53332555800609) (lf 999889286625263628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3514795) (lf 7010555469509138186272) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 8412526040109193527340) (lf 1319065) (lf 1319065)) (node (lf 12819308721) (lf 1022424877082640398) (lf 12819308721) (lf 12819308721)) (node (lf 128108608659625) (lf 7969741115451901263886) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 7969849213937586257956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3219847) (lf 118761215164476) (lf 1613957)) (node (lf 33538124898341) (lf 8855473078959908634670) (lf 33538124898341) (lf 33538124898341)) (node (lf 1504262753983479822) (lf 1022435873675477028) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8892402629997261095088) (lf 114359141892116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370723237347941498886) (lf 963869285229969460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 8486484160886587736122) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 1022435875822960708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956299993) (lf 999907978994302998) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877015) (lf 125353386082400) (lf 14563877015) (lf 14563877015)) (node (lf 1405189058262892584) (lf 1144039658134208608) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 13134604255219359170596) (lf 1044949472155336716) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227925) (lf 140748226265120) (lf 3227925) (lf 3227925))) (node (node (lf 99517413499043) (lf 1116987273641574444) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1022421578950361108) (lf 4765294659) (lf 4765294659)) (node (lf 9150666052579047833768) (lf 999900281875922958) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 8560118003799113007142) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335877) (lf 783720902088310828) (lf 8560181067388035842110) (lf 335877)) (node (lf 1062946280693907620) (lf 1035926877187457076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1022418282294476848) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 140752387735572) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 9150666026733141884986) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 17181573219) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 1153011674895384602) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 1035953267681312868) (lf 10805797013) (lf 10805797013)) (node (lf 11584834534455804051498) (lf 9372063014101892137072) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 108203214782563297027211302) (lf 675618013457858574) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1044949473497514016) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794593103878) (lf 8855464070661142249516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1022435872735952918) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 936857583674245134) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 855780690384879664) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 855785088431390776) (lf 286731)) (node (lf 7046897705) (lf 8043618181331607306286) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 140754333941786) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 1153003977911222292) (lf 16175194343) (lf 16175194343))) (node (node (lf 1384601) (lf 1080958477495304236) (lf 140751448604740) (lf 1384601)) (node (lf 97318524510351) (lf 1144013269855109172) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443285653) (lf 140752723574840) (lf 16443285653) (lf 16443285653)) (node (lf 7852564533) (lf 999889287296352278) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243006692703223812) (lf 126450682937349) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098979476296319124) (lf 8855419057754612645974) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 1153002877862707212) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 6493992592248802672672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228128791) (lf 6862972516317008347180) (lf 4228128791) (lf 4228128791)) (node (lf 8523341871) (lf 140754333827084) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 8117288046444081840142) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473717) (lf 936849888569131044) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3457393) (lf 114361960480828) (lf 1335443)) (node (lf 11745468587) (lf 8412697177994545545262) (lf 11745468587) (lf 11745468587)) (node (lf 5033730061) (lf 140752723378208) (lf 5033730061) (lf 5033730061)) (node (lf 132507191877809) (lf 1153011674492731412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624369291) (lf 1035923580733145134) (lf 140752388292696) (lf 13624369291)) (node (lf 1450033) (lf 1080966172667134010) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 127558583386172) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040055) (lf 114359276109846) (lf 2040055) (lf 2040055))) (node (node (lf 2214797335) (lf 119855827910746) (lf 2214797335) (lf 2214797335)) (node (lf 16577454247) (lf 1144034160576036954) (lf 16577454247) (lf 16577454247)) (node (lf 1585320401323098144) (lf 936845488911941644) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211529) (lf 828750296393383968) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 9371756731943835041836) (lf 11476967587) (lf 11476967587)) (node (lf 17248542897) (lf 1022435872199081998) (lf 17248542897) (lf 17248542897)) (node (lf 136904835915945) (lf 792711603769704462) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 936856485638996004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3441021) (lf 17181573180) (lf 319495)) (node (lf 33538393350157) (lf 9372026949020989390894) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027391120) (lf 140752723410980) (lf 14027391120) (lf 14027391120)) (node (lf 974965) (lf 936853186030321684) (lf 974965) (lf 974965))) (node (node (lf 95667109314694) (lf 98964972765236) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030833297) (lf 1026922976333529146) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 140752723673156) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 1044949472826425366) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416458905) (lf 126452897726560) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1117024657037197408) (lf 12416622745) (lf 12416622745)) (node (lf 134705812644005) (lf 5534689832924518449166) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 1153025968949411872) (lf 3162391) (lf 3162391))) (node (node (lf 125906229502117) (lf 9150548925446248644652) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 124809469132820) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 972855590743670798) (lf 909355) (lf 909355)) (node (lf 3359055) (lf 1153025969352065062) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335897) (lf 810742499986800684) (lf 122059750883390) (lf 335897)) (node (lf 1062946280693858444) (lf 8043744285419708792884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 114361021259824) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 102261024309253) (lf 14027071633) (lf 14027071633)) (node (lf 31339638579237) (lf 1117010363385823310) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117012018962432152) (lf 140752723837016) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 208914994659388) (lf 936849887898042394) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14832328853) (lf 1144039658604183652) (lf 14832328853) (lf 14832328853)) (node (lf 11584834533905444192282) (lf 1022401787203895308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407143297191) (lf 7969669057857863204878) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 1153040262600785952) (lf 3162407) (lf 3162407))) (node (node (lf 15503532199) (lf 9150620983040286703660) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 1044959918186889238) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 990906276761010190) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391835) (lf 936853187909369904) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 140749836877880) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 8855274920576303972398) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022418281220735008) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 1144008872278605868) (lf 1044949476047650886) (lf 1138699)) (node (lf 105015240155279) (lf 9371972909123995729972) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098997070428668052) (lf 124807723647036) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007269) (lf 999890386807996438) (lf 2007269) (lf 2007269))) (node (node (lf 1220755) (lf 136348502523982) (lf 1220755) (lf 1220755)) (node (lf 12819308723) (lf 1117010363385905238) (lf 12819308723) (lf 12819308723)) (node (lf 794717) (lf 1153006176397639692) (lf 794717) (lf 794717)) (node (lf 17249018097) (lf 8117306070738196004896) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228079631) (lf 8486285994806401679404) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 1022405085873045518) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642313) (lf 7010501416418004992014) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227961) (lf 855774093315112996) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3424627) (lf 1044939574134423612) (lf 1089541)) (node (lf 11745452195) (lf 9371927869829187059758) (lf 11745452195) (lf 11745452195)) (node (lf 182523896823820) (lf 1022418281489170468) (lf 182523896823820) (lf 182523896823820)) (node (lf 141303419347121) (lf 936845489448812564) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9887652990688889487364) (lf 1116988374025961518) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 963872581281824826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 1022424880303865918) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 7969849206241004863510) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 1117012563281772634) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270054) (lf 9150621008329054142554) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 811043) (lf 1153022669072302092) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 8560118000500578123808) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 837764095133827116) (lf 12013887651) (lf 12013887651)) (node (lf 17248493729) (lf 140752723230734) (lf 17248493729) (lf 17248493729)) (node (lf 136904835899593) (lf 7969786151448175050766) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 1153040262869221412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3359103) (lf 140752253059132) (lf 1368199)) (node (lf 97318390292645) (lf 8043618184630142189620) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422724240) (lf 91266109374502) (lf 131955422724240) (lf 131955422724240)) (node (lf 974947) (lf 936856484565254164) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 1026919677798285319) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1144016568389992506) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1044959921408114758) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 1044957169407819798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 136348368306272) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 9003074085041039229092) (lf 7969660050658608447502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 8560172043696106668064) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 9150566939844758159404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778593349) (lf 1022401787874983958) (lf 6778593349) (lf 6778593349)) (node (lf 1958125) (lf 936853185627668494) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 140751448358950) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1106053) (lf 963864887183458348) (lf 999917877283455038) (lf 1106053)) (node (lf 34637904994343) (lf 9150548929844295155764) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787653) (lf 1044959919931719728) (lf 14832787653) (lf 14832787653)) (node (lf 2056403) (lf 6493974572352735019030) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1035930177802911802) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 131948912312398) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558296054712582170) (lf 140752723869788) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 210015244697710) (lf 122056125939738) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14832377997) (lf 1117019160485757030) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998013082) (lf 1022413881831981068) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8781695141208057757862) (lf 1153003977508569102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326247) (lf 140752387833888) (lf 3326247) (lf 3326247))) (node (node (lf 15503581351) (lf 9372062976718496792620) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789254) (lf 1022418280818081818) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131957302001836) (lf 8117540248023215046670) (lf 131957302001836) (lf 131957302001836)) (node (lf 3318163) (lf 1153025970023153712) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 990906279579582520) (lf 1597573)) (node (lf 12416589993) (lf 95663954706478) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 1022424878290599968) (lf 1663051) (lf 1663051)) (node (lf 202317723713640) (lf 8117288049742616723476) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 9597722763) (lf 95666437734446) (lf 1044953874765250648) (lf 9597722763)) (node (lf 105015105872015) (lf 9150666023434607001652) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 118753900298300) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 999895884366217238) (lf 8121147495) (lf 8121147495))) (node (node (lf 1482901) (lf 117656804655190) (lf 1482901) (lf 1482901)) (node (lf 12819308695) (lf 9371981935014948159574) (lf 12819308695) (lf 12819308695)) (node (lf 14967062742) (lf 738667308729532428) (lf 14967062742) (lf 14967062742)) (node (lf 3227907) (lf 6494001599448057430048) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 810742496161595436) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1022418280012775438) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205487591464) (lf 8560027918612425900046) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 990882084149493796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3424633) (lf 140750642249788) (lf 565253)) (node (lf 12550758539) (lf 1116988373153349678) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 1022424878559035428) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789224625) (lf 936849887495389204) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 774698310208405636) (lf 1144009971924451374) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 9150548933142830039098) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1044959920871243838) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 1153025968278323222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 9372063002007264231514) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859747) (lf 140746884087820) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 972865486348320800) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 9150422824656682041388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750240546976) (lf 1022413882368851988) (lf 140750240546976) (lf 140750240546976)) (node (lf 9150666052579048063176) (lf 1153018271159943182) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 6789194543922755797030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 3473791) (lf 936856487383826494) (lf 204807)) (node (lf 130304007577765) (lf 9150422829054728552500) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 1022438072832983078) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 1044949472692207636) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 9371972912422530613306) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 124809335406684) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9187586568371679461560) (lf 7010483408616565243930) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 139647037456480) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 9372063007504822370404) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 5903633721598635327502) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 1153030366995988512) (lf 3244321) (lf 3244321))) (node (node (lf 10846892702916925472774) (lf 1080958476085887020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369576645) (lf 82470016352278) (lf 15369576645) (lf 15369576645)) (node (lf 1941675) (lf 8560145012202737745934) (lf 1941675) (lf 1941675)) (node (lf 3424599) (lf 828759092486406192) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 94564442800135) (lf 8560280146579838173246) (lf 1646727)) (node (lf 25841409253391) (lf 8486484157588052852788) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482329) (lf 124806918275128) (lf 16443482329) (lf 16443482329)) (node (lf 1728691) (lf 936836693489877014) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1116994971095728186) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1144039658134208590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350171) (lf 17181925598) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953183) (lf 1153025968546758682) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 120957017735316) (lf 1144046255204073477) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094124085) (lf 1022424876948422668) (lf 4094124085) (lf 4094124085)) (node (lf 62129454243941) (lf 999883789201260558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440943) (lf 6789194542823244169252) (lf 3440943) (lf 3440943))) (node (node (lf 3288670247) (lf 810743596881182766) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022424877887946778) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 1153042460416114702) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 122059750768688) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286727) (lf 3424613) (lf 1153042462697816112) (lf 286727)) (node (lf 7046766629) (lf 9371756733043346669614) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 138003608715290) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 7010438369321756573716) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253521) (lf 1035922481221517356) (lf 972891881875374148) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1035926877187604532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443482309) (lf 1022438074040942648) (lf 16443482309) (lf 16443482309)) (node (lf 8121131061) (lf 6789140491931134230550) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 8926265422) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 981902372954128470) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 6051198665889813790732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 140752387784730) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214813711) (lf 1144050653720461432) (lf 2214813711) (lf 2214813711)) (node (lf 4228341807) (lf 124809469067276) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243913) (lf 720654009731645454) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 1153018272636338212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3375473) (lf 999920075904090168) (lf 1204363)) (node (lf 3154485291) (lf 9150548926545760272430) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 124809469231136) (lf 14698504331) (lf 14698504331)) (node (lf 132507192074417) (lf 936838892378947604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476787339) (lf 95666572099630) (lf 17181688016) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 102261024473146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 15235530812) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 999900282412793878) (lf 17114800375) (lf 17114800375))) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819259543) (lf 1035947767908532314) (lf 12819259543) (lf 12819259543)) (node (lf 193520556802136) (lf 1153011673955860492) (lf 193520556802136) (lf 193520556802136)) (node (lf 3547567) (lf 936845490254118944) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 8486313016404165951532) (lf 1319057) (lf 1319057)) (node (lf 12819308705) (lf 1022425976594284558) (lf 12819308705) (lf 12819308705)) (node (lf 136905372803303) (lf 8117315068041846112270) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244349) (lf 8117423166527531106340) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1105927) (lf 3375485) (lf 120960238452796) (lf 1105927)) (node (lf 24741897609229) (lf 9150620984139798331438) (lf 24741897609229) (lf 24741897609229)) (node (lf 1504262753983447054) (lf 1022438072698765348) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9445818464107209818288) (lf 990873288056471572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 783705509597364358) (lf 963869285364187188) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686313) (lf 8855419042361449857082) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 1022438074846249028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 1153030366324899862) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805780629) (lf 126450683084805) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058262794264) (lf 1080990361923141728) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 13134604253569890156580) (lf 140751448145932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277077) (lf 936853186835628064) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565667) (lf 1144008871808450604) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 1022424877485293588) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052578913616040) (lf 1153022669206519822) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 1153022670817132582) (lf 3391821) (lf 3391821)))) (node (node (node (lf 204817) (lf 783720902222528556) (lf 1153030369009254462) (lf 204817)) (node (lf 8707655931444491223180) (lf 1080962874132250676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 96763667513392) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1153049057888632852) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 102263641718842) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 17181728976) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 1153012774407028762) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 1080989263820882020) (lf 10805797005) (lf 10805797005)) (node (lf 11584834534455804051482) (lf 16845135932) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 131407277777095) (lf 7010438366023221690382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260709) (lf 140751448309792) (lf 3260709) (lf 3260709))) (node (node (lf 11342766243) (lf 9150611975841031946284) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 1022438071759241238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 8117459183229922230286) (lf 1859787) (lf 1859787)) (node (lf 3293529) (lf 114361020940336) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 114361557811256) (lf 286739)) (node (lf 11342766245) (lf 837765194645454894) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022407286104293408) (lf 14027399365) (lf 14027399365)) (node (lf 17114734831) (lf 936833394820726804) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646745) (lf 1080958476085460999) (lf 1153040265016705092) (lf 1646745)) (node (lf 105015240155303) (lf 8486529193584326639668) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098999269854691524) (lf 140754334187576) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114405) (lf 8560027923010472411158) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836929063844724740) (lf 126452763508814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 9150566962934502342742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321755) (lf 936831195260567564) (lf 6510321755) (lf 6510321755)) (node (lf 141304358969585) (lf 6789140497428692369440) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 4228128783) (lf 8043564137036567134252) (lf 4228128783) (lf 4228128783)) (node (lf 1432213954964701230) (lf 1022398488803180558) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 62129454227529) (lf 999887087736193038) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522869) (lf 8117396144929766834212) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3482023) (lf 972881979022753852) (lf 1597587)) (node (lf 11611234467) (lf 8486484154289517969454) (lf 11611234467) (lf 11611234467)) (node (lf 6241738765) (lf 140754333990944) (lf 6241738765) (lf 6241738765)) (node (lf 141303419347177) (lf 1153012774004375572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7453250302387237781643) (lf 1035923580867362862) (lf 140752388325468) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1116994970222968890) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 17180680252) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 122055857504278) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1035947770123173978) (lf 3825410071) (lf 3825410071)) (node (lf 16577454231) (lf 8855464095949909688410) (lf 16577454231) (lf 16577454231)) (node (lf 827491) (lf 999895883695128588) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 936849888300695584) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 837764093925867564) (lf 12013838499) (lf 12013838499)) (node (lf 17248542881) (lf 1022438071222370318) (lf 17248542881) (lf 17248542881)) (node (lf 136905372803301) (lf 7010555459613533536270) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 1153029267752779812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3473789) (lf 122060286918716) (lf 581639)) (node (lf 33538124849165) (lf 9372062977818008420398) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422724240) (lf 140754334023716) (lf 131955422724240) (lf 131955422724240)) (node (lf 958563) (lf 7969849205141493235732) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 98962489376775) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 1035930175722487866) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348809) (lf 124808530018374) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185305) (lf 140751448227862) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942553) (lf 131950321729632) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 1144046255204073568) (lf 16711622837) (lf 16711622837)) (node (lf 128108474179749) (lf 5903624714399380570126) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 7305793446681575456800) (lf 3211543) (lf 3211543))) (node (node (lf 6641602578041397330052) (lf 981879283209945132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1044959918052671508) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 990869989521588238) (lf 811051) (lf 811051)) (node (lf 3408207) (lf 990906278371622950) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 1044949475510779966) (lf 598041)) (node (lf 1433647) (lf 963869282746941492) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 124808529838128) (lf 14832836819) (lf 14832836819)) (node (lf 2023635) (lf 936833394954944534) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 102263507648570) (lf 14027202705) (lf 14027202705)) (node (lf 33538661834789) (lf 119853210615886) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 140754334449752) (lf 1794139) (lf 1794139)) (node (lf 25502122044) (lf 1153022670011826202) (lf 25502122044) (lf 25502122044))) (node (node (lf 14832328845) (lf 1144039658738401380) (lf 14832328845) (lf 14832328845)) (node (lf 105015911211163) (lf 1022405085738827788) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805189808295) (lf 8117243010447808053262) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 999920074293477408) (lf 3211559) (lf 3211559))) (node (node (lf 11745419427) (lf 9371981911925203976236) (lf 11745419427) (lf 11745419427)) (node (lf 963880284776317062) (lf 140754333909014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177957) (lf 122059750490126) (lf 16175177957) (lf 16175177957)) (node (lf 3473755) (lf 7969849220534656024624) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 999903583229427768) (lf 1138821)) (node (lf 11879653541) (lf 9150422825756193669166) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 87967574491168) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 720657308266528788) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 810743599364210734) (lf 140751448621126) (lf 1006739467)) (node (lf 131403519221903) (lf 8855473082258443518004) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269451923604) (lf 108858295500860) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 1153012774138593302) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 139647037456462) (lf 12147925139) (lf 12147925139)) (node (lf 12416606375) (lf 1144031961552781398) (lf 12416606375) (lf 12416606375)) (node (lf 1810651) (lf 936836692818788364) (lf 1810651) (lf 1810651)) (node (lf 141304291852528) (lf 999889287967440928) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 4228046863) (lf 9150368781461153497132) (lf 4228046863) (lf 4228046863)) (node (lf 1564847) (lf 1022407284896333838) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 936838891976294414) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 882795691481989156) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3252619) (lf 140750239547452) (lf 106501)) (node (lf 12550791339) (lf 1026916379263762478) (lf 12550791339) (lf 12550791339)) (node (lf 182525104832524) (lf 90166597746724) (lf 182525104832524) (lf 182525104832524)) (node (lf 132507057660081) (lf 1153018271562596372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731940491) (lf 1116988373152940039) (lf 9731940491) (lf 9731940491)) (node (lf 91882494582086001678942224) (lf 8412679170193105797178) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 124808529952830) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 8117423158830949711894) (lf 2023655) (lf 2023655))) (node (node (lf 5972893717) (lf 1117012562409111559) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270038) (lf 9371981937213971415130) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1876195) (lf 855760899175579660) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 1153022670414479392) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 8412553061706957799468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248428193) (lf 140754333843470) (lf 17248428193) (lf 17248428193)) (node (lf 136904835899561) (lf 8117360104038119899150) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 1153042461892509732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630343) (lf 3383707) (lf 127558247841852) (lf 1630343)) (node (lf 97318390292621) (lf 837768493180338228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1153029266679037972) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1035926877187244037) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 8486529196882861523002) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 140752723689542) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360920) (lf 140752387751958) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 136348502524000) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 9371981942711529554020) (lf 16711622825) (lf 16711622825)) (node (lf 8707908163813707907236) (lf 999880490666328078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 1153029267484344352) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855876) (lf 9371927868729675431980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 1022405086409916438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941731) (lf 7969849201842958352398) (lf 1941731) (lf 1941731)) (node (lf 3539279) (lf 1153040263003439142) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1187975) (lf 981879282806915079) (lf 8560262132181328658494) (lf 1187975)) (node (lf 26941189316623) (lf 9371909858729212428340) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832787605) (lf 140752723509296) (lf 14832787605) (lf 14832787605)) (node (lf 2056371) (lf 6789122477532624715798) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1035930177937129530) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 136347495694414) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765561280206010400794) (lf 140754334482524) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1720444884563640382) (lf 140747823611930) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832279693) (lf 1144040758115811430) (lf 14832279693) (lf 14832279693)) (node (lf 1126002723126591642) (lf 76972458213388) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076843046387410583718) (lf 5903651735997144842254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 1153049058693939232) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 6862999539014284247086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 84669039607834) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1153040261392826382) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 936856486444302384) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 122059750834232) (lf 1138823)) (node (lf 15637815465) (lf 1035923578652573742) (lf 15637815465) (lf 15637815465)) (node (lf 647243) (lf 1022425977802244128) (lf 647243) (lf 647243)) (node (lf 1657386792662138928) (lf 999887088138846228) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403029131) (lf 963865986695086126) (lf 140751985573976) (lf 10403029131)) (node (lf 131403384938639) (lf 9372026952319524274228) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 124809065988156) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 1153018271696814102) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1026938371710943318) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 9150666042126304673878) (lf 16577454265) (lf 16577454265)) (node (lf 139652943790294) (lf 7010501415318493364236) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 7010510433512864399392) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 7896017206044386557996) (lf 6509830169) (lf 6509830169)) (node (lf 17114325179) (lf 78071969841166) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404901) (lf 1153011674090078222) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 122056797028388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3449251) (lf 114362497417276) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1144009971320225838) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 61028197523471) (lf 1022425978070679588) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419117745) (lf 8117396136133673811988) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1171471) (lf 837768495663366196) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 9371909862027747311674) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 140750239850558) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 936856484699471894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 1144034160575987719) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1035953265466703968) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 999903580276637708) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 990879885126238240) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 9371783753541599313964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750240481440) (lf 1022418280415428628) (lf 140750240481440) (lf 140750240481440)) (node (lf 9150666052579048063144) (lf 7010591488410552565774) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227975) (lf 999895885439959078) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335879) (lf 3506559) (lf 999906882167013438) (lf 335879)) (node (lf 130304007577741) (lf 9371783757939645825076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 1044959919260631078) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 140751448211476) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 1116991672560844852) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 8855473085556978401338) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 15235530960) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 936836693758312474) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111115) (lf 1035953265466703877) (lf 14698111115) (lf 14698111115)) (node (lf 16711622809) (lf 9150666050922397696102) (lf 16711622809) (lf 16711622809)) (node (lf 57731273252903) (lf 6051207674188580175886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 972891879459455008) (lf 3277089) (lf 3277089))) (node (node (lf 88859811084653856798556166) (lf 1116987273641721900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 1153025967741452302) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 936849889374437424) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1187973) (lf 94567060471852) (lf 1153042463637340222) (lf 1187973)) (node (lf 34637770711055) (lf 8855419039062914973748) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836757) (lf 1022424879901212728) (lf 14832836757) (lf 14832836757)) (node (lf 9224480056518695862450) (lf 7969714098252183502870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1080990361923141710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245066907) (lf 140753059471464) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953151) (lf 122059750588442) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120957017735308) (lf 1144046255673950320) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094124077) (lf 1022425976460066828) (lf 4094124077) (lf 4094124077)) (node (lf 66527500755045) (lf 1153006176531857422) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 792723698397610020) (lf 3457327) (lf 3457327))) (node (node (lf 3825541159) (lf 8412526041208705155118) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 124808529657882) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 1044957168870948878) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 1044949474571255856) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c54051d18bce19e428451cf87ca15828bbd1a722ed132626491cd940a43ae373823721d5472e07080c8a17712ec19e44c9a176132428990bb02aa0e3430491a70df547262098092a17742ec85ec6f30a421ffa85dc8e311be145c1bbc6e721760ddc85e82e705d245f28e3d13d00e542ee37385eb047608f485d51c58eba1e5641b8794a387086c2e251c18186380240ec81d10961f3a3f3c7e70f331fd43cc43718ce20dc28dfc5fb0de946f63088646903f207c2e951bb8c1e1c1a8dcc611054546de3588706a2f71b9c33e82e705d245ec285471f8e3e21228dac729108e1baa8d9c6e7046e0e4c1ba51b18c0e29a28d7c2370bd946b6335867d092546ae42b87eaa2ef13d427985cb22ed468e3f688492341438e30386fa8fff1ffc8718391210145661c89158a1c70e1487147ff87221ffc8acc6e705c20dca3ffc155151646940b08a81234e1ffc8d188e302ba45642fb86fb1542185c53480cd140a46a60618ddaa34f215442c87290e3e211c3f691a0a2b31ffc54591a5234641ec0b78d3f20661b9c46f82e121660dc438b8231047626ac126824f1fe63ea416781ce8fff2a2c8d291a321c51c9639287fea1c71b9c8718a05071a2a8417091592165438e37390e2a27f01cc89f8348a34b144426451a3870a05541ca8aa10726281430486fb10aa2164394871f108e1fb40b08a81234313cc8cfc6510dd146768c28a68a3371b9c1ba5199a3221bd28cbc46108c600ca264c1611501130e264866f09854656374916523271a8430086f6a3234594377518f8a7214f40fb518d8e52206c2e9518b8de246262e9884710ae206a3f8c7250fe1461e3738376a30b144c8c1d1810dd2431642387290fd6215486251818846181c32686510dea114622884f0a2ff212c3f6517d884e45ee212803288a311443f65179a2c2216a8bbc6570de945d629d853d006545ce35186f4a2e320bc3e450eb872643aa8b7c61f22db21244258828a2d7431c41351698842216438f87ed10aa1ca442385130dd2194427851678bf61bda8b2d14b10a91e0e2118a688e4f1c9c3c1516385c245628b0c83f101d457e2f285d504c917862f285e106e1432e86585d28acb0f942b2515d8ba61fbc8adc82f103d45662f285e107220dc28abc2cb04c909ce2e8862104e611128aac2890ba211128a9c4f1086e1fac42b87c4a2a3038c065514f8bca1784875514d8fd6452e42b88468eff20bc3bf51498efe20bc42e5147819a032c0138087024d4516356914386aa1b728a0c34700e644fe3cb913d904a1cc289dc2e50cfe040c19b4569878e0fc2149c0550ad20a4c0fb5139808a028c05e43138086083c0d581d286130c24335831280cb01a40328099016944de16d8370a16f1ae40934f5f85b20cda255c6b7216d129625284ab0cfd3d667af83fd1eb105260208149012544d629c856d0bd944ce0d581d1039e1a5c186513183560742897c69906190dbe02b836ea25b0dfc3cf512b80aa08b411781f6a25314dc29d83de9eb7084410782649eab44a47b24f4f9e9e3d6c1fd8f549e9f0ffc2018f4e86df0f341f7429985320dbc0d8823ea253100c7a8512782a210648924f0b83fa080c7854f21a24e3c840fd8f18a24f08041038f0aa24b01541098092a24708241a14001801a000410281bca24314042f6511f908a1e12259c4b9096619fa88ec40908a5446e31c8454a233015c2068092a22f14e437186af0cfd44561d483b31e49444e20b86d10c7217123b1c8450ec51eee42187baa2231b8c353910ca21f1e743d187290e4a211c3f884f30ca21bc2886c61707361c221afc3870186066a1aec35d06be024a885c417012520863e585d30e4a2082884c6ab09ca1302883c8570f394416171835103ce0cd2228c71f10b1112e225808b08a1440e20f8436a17342e428550cf8dce433a86fc52f0d1a437a880c2db062143fe29b8552a1fb1ae433f50f3877206e41568250a1cb04740be50c58c0e108c37a865709e143061ad830c948b43045af8a4516c142fe0ab836c96a7431c3fb4a45948a2b7c85f8729108e43e4340868b0d122a5c5a990c521c3145437750c5823a0dfc4f581cd06b60c4a85fc38b10aa42fa522d0e521e64314423872910aa1bec304839d1489431687e90c521c2055487f864d0ca21be442c81610e3e2ccc3f684f2a18b1b9c1bb85eb218a143428890dd166543fe87086e8a1fb0b6c54b90fb8d1643e628a86e8a1e7436c11b8231148a27ac30486fb10aa1ca442390f305b62a5c87bc68b07021baa879c6e706e6438486250eb85c20dc2870c51121c1439637390e48f3f43ac394884721e61e7c38f90f590b21be432686eaa1e70d9c878c6530dd543be42c90ed90961e7a875c79d10aa0d9c874c6590df142fe85f86faa1cf0b5c1b250e5870a0e3452290e385c208dc1b850e182c22cca86fc1bb0a8d437622f8508a18314545b0869b21ae211c39488552181436e17090d98dce0dc286bc6830dd1435620985c4a1a71fac39490d1908e1ba2867c23106e943360ab822b09e6197c1b650cb90962072864c6830dd5431e42b8854a18b1ba4340868b0d062a5c5af90c386b6047418650c18dea42fe3038afea17b142433e8376a177142485cc46b08da00ca85bc5390c2a07d42bc50b5879a0fda859c6b30e1916fe20f83e5088116f62de80910b7d) (ReplayFast.packedGroup 6 0x31c0539265815217b2773cee71e46061c6d552639c06061c784526187e614ec1e7867ea4bf19fc084925aa4bb17a411e823b0cfe119e23384690065496e2f485e7015e45d292cc18302fa027c05e52578c02158a92ac0e3249d494e1e683f0a4a3199c33686d6a49f02a4064514f8a7207d48a7524d8d1e16bc36b524b83760942924c53d0bd2074c1335247883e1112922c69109d61b6a921c6ab0d22138436d46e188ba125236fc6df0cc61b82920c40b08220f4291fc14502861b6a91cc69108be19fa91bd1f9005a03fc0fb833ca45f1ab42dd83570db1488e03d802303a501d603a82c510930d541cb83ba80eb0104021922323fa01d40228553247248bc9188849112e234c45f88e50d1248ce1159236909347f4917923100ea48e402285530d16212491988a911e625b491ec227246f0e2491e5233a3fa01d491c922f109206ec9189233113222ec1c59236a46747f49189233070e0e344805233808606ec7d54849807e010c91992408e0b1c14424523380ea48cc1c3923ea45f01d491c922ea48348ac432523f807e010c915886ea47300fc021922b23d622fc1c0886ea45f0e1403a80450aa648e4917889711a622fc11386890732239491ec609229548ee09a9140a45f0d549175239807e010c91c922b10d148e61c2923380ea00fc021922b0d162194437879d21cd01d603a80830036021400e9232a46f010c7d552358d121baa919c6ad06aa0b841c8921b066e463c0fb85a70c1a1b7c2b884af07dd48c6353860e8f1b1e343bbc82f0eed48be0208043245b3e8472582f92029439e11590e6a29f169c354921885070ab4141514b8dd6452c8a747d3905e1f4a8dac4fd02c51e768da879ca4570b2c13652298082010c911522785fa2026404882f0f19489601f8043057e08b4133522386b60c22910c5e50c8d1dee42b877aa43f06ec61c521d83f6317a900d20100e5486e1aa83910669183e3078708a43318342b9521788be145c24b52158c220b14321480f86aa1ab436c45538a6e154a3e8c80f107e1f42909c2e10669154e34785af0aa5484627084c0a41f20bc404520d8c021582397c8370e5e01ca905c807107e2132904c14301250a3e14781f68e9b210c3a651ed829a47b28c1c51123051cc63988072a23f1f843a1c8450e8510d620f84348e6f1cdc88f82baa40f0df44da5205935a0df44df520380e602d4900d1f10e591f8e3f1883723ff1d740d151fd99fa1b943718520a3f7146c67e51f980a6015419e51f78d1a20d641f88350cc147d641b87e28e7f210c39f51f386aa1b6a8f8c8450e6d47be0a791ed81d6024a8f5c37f06fa21a28f4c3550db1479e0768092a3cb05c413451e3981a06145f751e19282251404951df80e606fc3b1872c8e631cc408688250e8d44f6039913d0fc90b3616680928ecb20dc3b2496f92da25bc04951dd82a2024a8edc2d1059e024a8d8c22906fe0da28d2c2bf22a3184415344c986d2132427c485588ca0f3c1f74499867a0cd407f8143024d1246248866909311f261e783c7091d13263d287ad0fe50dd637186af0c261c221b8c7c914ba132455083750bba17642ea839506e21c223eec83f0fb91f5640087d48fff03bc04947eb8f5a1e923e4d15110aa26ac2f883750ffe1f244278847109220bc42b884b0fa61fac3fc91a51502108427d51a5953a2a2c2258a690a56107c2fe90a5088a13f40c38f00a2b70af4151515186ea456c550838b22a20e5c8405151940a238c53480c3214e454470051a3857a0a9a8adc3750bb217543598706902320bc408485590aa215c42387ff0f9143a62e9915b0f412156114837f0f3a21548d18aa1071643a41b251a386ea17642ea86b307321c2240dc44b208d0dd61ba881b135617c438b481b86ea2a842648a5d0ffe1f24423885706fe08a440d838b229f21543ce86f721bb19641b2481b86ea46c455047ff8a2a2a2a391c61b0e2d0dd654585150e462a043ff8a8b14d21c0c1ba8a5d0f92213c424882f10961f4c3fc852b0e26145c54e85fd083e112c222818f20d51ffe2ec85d5073242ca3e6d107108d1e0e30f82ad05451c8e1ba8a5d0e461f2442388570fd61e0c27d47c98dd21bbc344837f152617cc4d5472988b213c227dc15709e90dd62ee84fb15020dd4391c51115150dd62ee84fb150229a421187ff0e060dd48d184f510961fac41488570f8a211c37486ef0d122a4c38985f3153a26ac390c5fd2206093431043758bba17640aa83748e0b212c3fc44fb95161b9c8ed870509f6176c390850d234a4372390c5d50e422a742648aa10ffe146453a8a69083e1f2439487cd088216fc1f08a990d5e1c8a3e4c4c9154229a420f87c5104e211c21b86210dde09344d5839502c2433a391c5710af6187441387290f9a111406184ab14091c862648aa10ffe29a42ea851914ea17c42f789ab1526107c29786890dd2211c426884f0e521c8439187cd1036201c3e484410b7e174c21b83e11532091c35785450af615c2382c4c915421ffc28c8a7514d22a2c37388e30a7214ec33d8a9907ee0f9466b870306f213f48d28cd289f7132455087ff0dce13ec2f68705229d13ee3ff88e311be13ec2808376a3b713245508a690dce17dc2fe860b0c062a745028a9907421abc3898708a3b3211c8ebc8570f9915962988564a3ab1a8430086f4a3a7)) (q (ReplayFast.packedGroup 6 0x211c8d592ad24194d0e17086810d161a0c3448a9d16b20d2c29b830d08ee19fa2f0c39f05c21acc2f053418d161a0c54e51f38d2247ca99fd31714cd4cf60e68310a677047489753398f0e1e541a450cd8d2e433299bc6e922ca1be2861c69105b6430a99ac69721fd2c1621090f9109e211c3e991ab160a13d498b815523662932992c68b26494cce04e8032a5e7185c979531f87264c7a998c6ab265f1a4c1ad86daa65b434c8bb532b85b6461a994c1cd0aa94c9e35a8572a64b0e043785323a34e1be2990c699023a125298fc237226d4c7611682bd04d11e9e3d38745021d19863308846a63728ec5258683084243e48a684faa6234c445725319878e125298bc0c30c16491a98ac1a701254c4e34190f8a6231a0c87c884f0fa64c3455650c18d264302987c5eb04d14c3621180c30c161112985c4f52613108c58145e18bc21c22983c699023a124a982c49309221a541ef530388ba124a980d14d09e94bfe11d90d8a5fb021c22a52fb85b60c3297cc39506e54bde0858178a5eb0eb438652f387361c32973c60721c64b9c92352f18e861caa977c1cd25db17cc2ad52eb84520b5c1b552e984624362973c18f0a554b9616d867ea5c71a6c34192d6a5c31a2437452df814e033296ec231226d4b6e11d823d232d4b661c99290a5af434c27885cb0dd2459437a52d58ff21c7c37452d3a18e13c42e586f4a5a315ec36b52cf8af60f842b852cd899a1afa965c45f091d4b268b286eaa58f06bc0e7437782c20dda95fc2d706fa4afa962c3c707dd4b0e28a92c1a1f249b69368850a57f1bac3e68366a57b184c357840b083215c295dc6130d5e15e42b882150b8d4ae622e848ea56f061475e52b590a21ba2959c0ff216d4a5634a9294a5631f6441c52af9eda3d7424f8e84a55b05541b952ab85de1512954c0a5018d4a9e34884e90db54a9638f883aa54708842e052a18d0a15fc360529f8462461a94ec7890e594a6e93d84f48f4b0e2c3d28368a5330b5c1b35297814a033294ac5d521fd4a4e7bb8f6d0d7a3cda15cc72d0f120ae2866c1cd061542c686690b0a52308dc86c528f831a14a2946c69306194a2e09092898e9a1c72943c69521fd4a1605291caa507029406447078d4e1c1a161c2c30582024a394c50f08421ca2940c45f0a0549fe2879256a4fb1ac4886527ba29a1bb293cc68324ef144c8699266a4eb038c06552738fa61fba938c1870a5549be25484eca4db1c94293526788b2144c92bc42109e149266c8818d1ae948e610b81d6a46f087c2e0522b884613c290dc2c9058e024a906c42109e947b639687890575473e26886bea28f08ac1b65133843e171288ac0e10195433681586bd215942e61e383f290af15fc35f42738c1609ca425c387219921160289266908714dc924483f85ca48da24cd1f9093120f637290b8906f010c89948338d4a473a2dfc6030b7d20be2989256905b1b9491c48258a624832411c5f124550a3e02a828e903f08748f6481985c2486a40bc053228d203620a844c900b0ed488a45438a5e150a2b0c5310ac106fe01d81be838300ec0e041bd807606f21ebc03d07ad02d601b80b48243012c090410f8072043a062c0490189077e02681de83c301340f041dd809a07720f2c04d03c9044601c8110838700ec0e141e3809a078a086c03902190f9e02783e68ac714c42b147c790961f1a400c84b1009198642b86608fb3215c40647bf90ae1f623dac8250f691d9e41287668e77209439d4015906e00523d9c8370f651dc641b87708ea320dc3a84745906e1d123d6c8370f7d1e3e3d6878e8ef31eb43bc47cb90021f2a3abc8010ead201e417881e8feb20bc41647ed907e20f23c5c83f0f151ee641f88068f571eac3dc47e98f5620623e1c7ab0fd11ec63d587c28f531fd440b47898fea1e223b9c7f50ee51da63fa87688e37211438d476d908a1ec238cc8430e311cd642187a88e67210c3b64661906619822e9c8230ba501ce39a80728e5b1ccc039472b8e5a01ca38ec72b00e5005638e80148e371c6c00a47a58f4a1eb443086f686d30e2c0ab83670cbe0da42e886590b9a1bdc42c884b0fda13e22a2c52f0a89151e2978546a4a7015c929524f80a2493a920c53b248148c637192308c1f1b8c30751cb80a2472a90cc5392431215602b8854a34b08b48d251bb8dc646ea8dbc6e3236d42de02990b685270844149456980ae15a2935c60722e544de3739136a263083c898429981560a62889c22122254436371910c83ef01540fb43f380ae0fca1fbc05707ed0fc602b83f087df015c1f743f580ae0fd285ac05721691c2e371870a8e131b8c38447078dc61c1a386c6e30e1942ce37190b283a3010c0e845078dca141a282c6e50a090de637383788a171b9428545038dca140a284c6e50a1106de29e81b687a314ec1e840cd80a203322bcc5390af1049e02981268197014406540c780a2031a064c051019102f601f80bc8aab14dc2aa45598a6e15622bbc5390aed15d629c85748ae714e42b945718a7215c20e7c043039d075e02181d683a7010c0e941d5808607521efc04507bd0dce37383728aaf14dc2ab455b8a6e156a92ac05124a9488e02192228aa717bc2a952258be248928e8c6e523a1463e02a918ea253011489451118e22444240ec81d0ba549a612682491a4d1c6638c8014a4cf) (q (ReplayFast.packedGroup 6 0x42e46e3804d1b562edc9308091081610349538df712d65276189948f293717cc87f496b9c06378c6cf855912d5526620685c2a92f1a54348896b0d7a378c470848d292b0be46ac53c18d324f02a49c0ed089925ae35e854112d51f963da87e4897f0be42a088d4896f12dc25f867ea78301346d5804f1bd22edc5da8df31c0210249dc84bb07ea0f3c2b793c0a92342dc9e0548f8356073a97fc2e10d6e0cda173c2e725fd52362ad821b21fd50ce3429432a8f71a9ca3d46cb8d521b2c33f548b81da03bc1df4d3b9a763e7c1258fe8a9130ef431f83b8a90f037c954517b8cfa45ea41ec5eb047608f441e54858596190a9aec45d26b949ee35184592901499e933851324f5520e96486f4a903144496b464ba3b6192632585d50c9120ce2988832a8ff050409344f7a29a13daa3ec6e9229a48aaa3dc39528f31c4438454778dd24a9435f54758d664d8a938c4230bfa1444374884f108e21443e991ab0e4a111493884f4a3bf081c8ef54738a321c32a38c7d9108d51be427946d8fea18728bdc50b084e45eaa35c465098147fe39791fea8d31ab49b154678af61872a32c58d0d7d518e17a8544a8c31c542d3880ea6c71b9c9b1545f90b61fb435f53b1845e08cc9d8545d83ee0cd2a2dc0d9056a02d48f88784a5631afc9588560a8b31bdc2e68364a8af1b043f6882aa8ab167c3068640a8a7086c0eb545188260f7aa27c5a10db951361e98432a897144491594498fe2214437754478dc61acca22c2d90cfd510e2fd861ca88308a41b2543f8af60ab430f543d8d6e19faa0dc5fb0d361634a0d86f6a87710941ef5439839a17cc1324801900220a29cdd39b10b550de20b8452a86b117427654338b1a150aa18c801107550be2fd91690de950b616f8113061950ae1368269038a08cc019542988be145c9835427823a0c22a12c57d0a85508e356834f1ebd5086345837d0dd5507e8b586f4a83b145429353298be64ca2a0dd16b0c3950662dd80750125505e13f81dc8d931b5436483210ae5505608181010cfd504e11a81f12823185415153c5828a4f12a07c0f5021d5036087834328171e643a454098abe077aa03c02900620f7c05e8695280b071ca01c5f30aa9500639981dd27ff09bc06353fd81ae00dc02580f50e614fee3f184d8a7f31b5420c85c30ab61b549f185ef0b851d4e3d887529d8b013c0258ec4a7ef184c38647898e5a1e2415b51df809a00ec0d491df03be1ccc3b0871d0b1e06fa9fac5c5011a13b29f9c0ef08a94fc604384eca7df03a422953ed881a0fd29f5c6630cde124a9f4c7ab0e954f9e0a784eca3bf00ec2c3857d23bd4f96048808908a54f8e36a85c4a7c30ffc39753df85b24e829eec6b70c2a07d42b9433b8bb617ac1324333867619c419953db8442106436a85c6a7b304dc07a849f02414f5e27686910d5219fa9eac471090219fa9cec0dd27394f4e2a783dea7a3041433f53cf81ea0432363c6c70b861ad427653cd835e074a9e5c54d03a54f262a785c68e7b01bc0358071037a1da43a4873d278f043c00580b4a77b01bc035800d001e4ef29e2c4af024d4f0e19183190cfd4f06194867ea77f1ce405a53bd816a4ddc08653bb81ee04329dcc4bb07dd4ede3a1810ca76b07843998760a76706a40f053b185be00ca062c09701894ebe04e80dd01914eb633d866d06714eae37b93a9a1de0d929d3c21703a545be8b786e8a74b1a6408e830d06224e8e10c81d0a7431ab419a53238a224c8a9cfc1a90382078429f855d0b85472602291c8a73b027405e539b8fda1b029ccd20b0a854e5e06a80d31e4d4e560fe81e2904b1a848c9917910494e4e33e84c4a173101c85c53918fda216a9c7c1a903794e3612d81d0a7172f3c17d8c4aa32b1a248ca4b538df62d4c29550d7a1ae13f48ac53898dce0b8487e538781be032a9c2c10f0e861d3a86bd0d70a414e0e30486f6a70306446c452f98f160bfa86bd0d709fa4be29bfc2e1066d4df68eb87c4a41b081c8e350d7a41a2bc42f090eb21ae28c49bdc84f26f3030c30587d3248d435e286871121ae2ce297cc2e125f14dde39d8746a6e3471c9b853758bee17b29b9c69b0df14dc63f284daa6df497486c536d83ea0cf29b5c0ff024d4a361a7928ca6d3217c42886f926cf193437453658d660e7c384536385c219fa9b0c36d22ed4d7e34d9336a6bb1a6433f436d8fe61fc43f5885f06d94d6e170839121b14d660dd868d0a894cfe1c8933ea6af0e3437c436d87161bec37c85cd0cb20db29a7c38d269d4d561a5935385b244ba9a8c37d21cd4d3e30486faa51b0b6494646cb8d9615c2906c4ef241a148299fc35507794c6e359910ca6231a7441a52ad85c607da906d2ad26361c4498881570a1a48343f88851267e4d061a582d926754cfe9a086e8a17f0e1c11590bea6232ab4572868315a21434211931121f2213c42388510fa646ac392920d0a56061c22284430c060f842558adea6374ab435983990e12177c88686e309de143428e845d26964d3c33f86992622055c98d920d070e08ac3f787f30fa61fac85f82d7267d4d3e27786b30a3a4d2c886850d05aa4c440ab931b241a4d361c3822b0fe61fac85f531195a24c4450a534b86aa490a9a4c2d9069e0c2a9a3c22d04d14d1611682a6a687055c1b552ad8bc20b84359839f0dc6143438893430dd2) (ReplayFast.packedGroup 6 0x12c098872ea66b073c99a81d0ab9f06a40df55cd8d1e1552ae5c63304ba0b4aae4c239053e4992ae3c05503e600caae2c0e32505570e2a781d2ab8303dc09b810cab7f04f439755bd81c24aa29ded3bd0e7956ee17c8110ab734aec2de55b7808a03a4049802507bd56d607180c6ab6703a405e510b843e442aad8c0ad015617b2ad7c6952ad956b6077821f0c7a0b4aad5c0ed08a956a616e8032ab4f00c40e855a581c61132ad1c4210a2610ca8f3c14123cd183e358860ea3771c3c8dd52e58dce4b92ad0c15d02b245d2acfc28d108b0384422559d883e10caacdd16d0c41566616c830aab2f10241f853f18432098a154c08b27e10a8615485e5054156562ff8286ab2716849ee5591845a0af425b8268aaf31ab4abc558f8a0e14242328522ab1b0b841c892e8ab17071c0db5589909e483c2a3558785c20e44abc558581be4a0aac1c4650a32140aac0c75710bd55fe1a58f5eaafb19ac19b557b818637caabcc355066d55de3419482aaeb18342b853cf82564f3aab9d0b72a0e19faab8c4bb024d55be389860eaadb17bc2aa556b848207529e8c10727a1559613f9564aad306a40ee53d98816024a9dbd3d9276e1d3aab3c61b089555962af81e2aac71b343629414a7af102c0a784a927ae0fcaab0c027019109b607180c884c7098c2ee826caabf013c39853d388264f4a3a9c1210ea60f9aa1ec02d03ee0b94a1e47e189b64edc3f0555d883213b2aadc40907dd55660bb8268aaaf073ca4d81d2aaab10341f755538442024aaa8c5172a9f117c284554d81be0322aa5c5170a395526a0a8126aa8f1054a4c5545864e0cbc33f52318e1e48c2aa1c40b07dd55063ad81a2863f03ec0934315863e0c5433f553f84364462a9ec6b30e1554de1a89536aa77117c2825539882a13b29f0c04f27c154de00c8021012554d600b801f01250c1e18383030cfd4f1e8f893c6a9570d1ca068793001652aaa99c13505ee448ca05d40b022154c6a0a950eaa5f1054a49552d87920f7aa95c30303a554a611085c2aa4f144c592552582664eea051c0a1014617b2a91c4ad2a3d523e107948eaa430234048812709da1ab4a0a473180721cc2a8fc14526d5547622e84caaa3700fc0728092aa33105422a47bd8eda1ef2146c28d052e17b2a8bc087011e1132a8ac08d011e15ac2e25513881a15ac92953c988264f22a88c54d0625543e0a284ad024d543639687990685542e02683ff0abe1cb4a84c77303c1447e07b8137021a447c26c5507896a040c09355058732148aa81c1fb03520702a80c22104321552a7fc45d09c21a4424a54fd81c6105425780c727ba0fd2962c4072589442e077910aa9f70a44a7cc1f70052031aa7bc03d0802471aa7ac0a522e953ae2f494eaa9e70d3c99454f180a601549d64bc3978630d463e82fb177d53be0698baaa9db0fe49f7921ca9d709ac9d38268a9d32ee409b8c22a9cf18fc22554e585ee04d408754e3882a4fcaa70c5370a72537e5478a930b0a2a42a67c79306854876a678ce2986330c490e8c4aa9bb0bec9c754db8c7616f25e5c13b02662f2aa6cc5e929ae19e433d85370cce01541899175061a0c8408454c781ba531aa6bc043007e09aaa6ad1c70d7a1e5c1a454d381ae534604c80b4a74f14dc29e93a6a98b14dc29c86bd2989530ea618a98978753445e182f51775534617b82f9187130c610382011861533e2018cc2a993532439554cd81ae2e02a65c72f0e561ce49e3c743278d53263a18110860b0c1499454c7813a031a628cc5118ea07f462f4c518416080462854ad881652b2a62ca991526530e2be8a9ca9832a442bf8a96a65314dc29e9328a97f321c35e8ce8a97b52f459f858d168d52f62bf8585168152ee2a08c1c97c3013c0258be0a973036c8f654b7982a149464354b58cda19e429c853b07e2131a676ccff19da1af464654b399ba149466d54b18a6e14f410d81d2908701fc04480e901de210aa57c7a90e5952b629c853b09520fcaa55d1f1016952a620783de92d701044b554a78afa52966258bcf05f2322aa51c40f27dd252e61a854118fd250e29b85391286252c2be8950a9434a7415a549f86260a8aa4cc0e90899525e2dc8640a7831ccc38e53298432074a89ec21103ed25ae07e809f22e9238620b863d27e51f9e0af815b00651b262fd869b0ded15be34b932880c3012c0308d748adb44f426c44bf868e1f9c26d44b78baa17741534061809e01346f48dab096e15ac2b6856f12d6018436b86c90db101865da8bb7009a36ac0278de9096e15bc4b5856b278212fc0308df7065207b49ea90ff0ab217cca474061897e14fc0268dab0642371c0278de9096e15ac701855d00ba018402f86bd0b361fa43cd8346897f4f040268dab0642371c0278de9096e15ac70183131b3e12fc6fb86bd11c2525617a8dd2897f01346d593c10626367c5da8bb7009e37a425b856f12d615ac70183290cfe4f5423984be92d7013c6f4804d1b5612dc2b58e030ade4f045db8bb50cd61a5419083131b8e367ca4b8df727aa121425fcde3097e356225bd3c1009a36ac0278de900a62edc5da833106520c846e3896b095e12dc9218df70d2a0c4ca4c8d9f292e380a4b5cdc7009a36ac0278de92172378c4b586910d2a0c4c6cf94991c06525c2a08df711aa1214a4a5499842a52624b5c04f1bd2)))) (q (q (ReplayFast.packedGroup 6 0x2bbab71c2bd2dc54d161169344a59f107c30e92cf088107c611a81f0ada317bcb6856e5882e1132b67c22b2d9d5b8e1169438adc308a4b2c56df8b0a1582b6ec69b237d439e1c390e6adb714e42de8cfe901306ec9ac880906015b661c59440a37b0b148de53ab85ae1a6c1c4860904564eaab6bd10710055b5616c834b06695b4e74c85e32b055b462cf8642ad9f182c20f918cacaf108cb2b56cd8d661c2e28e870aad9717cc18956c9872e5b1eb4d8a3ead8b179413456c3909e2be43059658ad8317bc87f56bf8be2099ab5ec1ef06695aee33e963f084a142ab5cc6072aed57f6afd95fd0a055ade0af84270a155ad60f79612ad672a9cb58c6070de95abe1c59336ad5b17c41345345857a09a49d79344ad0b0b2c2f891a5045a5a12b20c5312c8148f61bf923cad570e249c156a9a1d60b9c0fb56a782c2456259fc58d167d07a61168617057a0a9c15193af03d207bc13482630be6074ab22c37d2c895a9616b866128415a8e11682bd28215a8607b940cad3f1474b15569d82fa060c04f8162a9f70844a7d569b870e57b2b4cc16302f15a5e9d78178ad2b03acb49c21105a55a46333853722620c2ab47c5d521655a36359968b873255bab44c5192c555a1e0d7867eac7f0b8cb1f55ff845a57fab42d3af04d15a0eac185e3236d5a06828905b0d7a4052b3fc5eb084a109ca6b8032acfb1ac433f567b88ca146428556798bd61422a39c04300820c42792c6171d331ac4a394daf9e4a3a640c58dae88d747442358508acef083c0fb56738c1259cab3ac5fb259159ce3038a1cac8b578c87355f38c2257ca8d7c6e30c2e46ba8dbc519236d11ae235846d2c8a17b2b38cdd91d6e062c7a4566f839e0b8c19e566d855a06e4131566b87424a421a6c2d902320d3418656698c2615c2410c8212b39599e3fa87fcaccb1ac4260544d8af651327a1c6bd1e85598e11693452c264ebc0d5826688d304942348108acc3167c9ee53118a624c423c7c78f10a5497635c925cacbf0b7ca1fc5e70cfd0b7e16e82de8d2756a433f45cf8b9e19741b241f183e250fa1a7c6ad0d260d3c36e565d8d5215c2b2dc66b0ce21b72b2cc41f100d595e3058806acab015402b8578ac97592c454561f8bf2587ab29c09103ed59462108436ac9f06ac0fb564d8bf2161434e8562ac9717cc2ab45cb8b9610da21dc03d006e10eab24c5850d3a1b02b23d36d07e158de2989636ac8b08e411a8032a6931a4c9a4564388ca19fab20c603231958fe1728032ac7b17f430e563b83ea0cd2b1cc58d0c3950cea19880190021872b1bc6a5106958d60ec833f066958ce30986af0ae558c694182aaac5f010c01f8262ac5b4fdc2de562b8c2e0e8c8595629805e058a99ed3d102c51a5e34b933cac4f039c05e43c9879210a2b12ceaf031637426e2cf331b8a3a9ab11c42309f158862fe8620ac3f161430f517b874208dc8cd483d907a45ec8c3561d8306039c92c544da89a43fab0dc05707da00cab0cc21303ed1f663ec8826ac2f0514093541183ea50429b6c6b726d958562c28b56ac270a8c8e582aaac23155486a855aac1f156ca4681ce88a345cc22c8450ac1b4634413560b859658262f88646ac0f3eac1278d40ac0b483c3fa85450492187ab01c1f52be20cf419a802f0286049ab00c1f50d6e4f7419a857b067e1b02a1fc615054650fc2b955ff8c220afc2f8864304ca15ec0dc917c90ab4f74255840d10aa0dbc284517d8d12151216fc67d05be45f42854507abf61f9c282850708da57f62138032836f07cc0db55fb88d6109428153018842144c98092e0a53f0b6c94f546d8b1a51b2afcd39b0d911e0e30a93dd03ea15ec3c155f78c2208b415f85f105460c4c13255e1908e1734af055f58462436aaf9c22d0be217b2264c1570df61be42e685cb0cae1322af8c4ab2aaa4f72af7d0f722ca4d3a94dc4210a264a6aa2bd4570c3d4b2696486f6abdb50843e69350a8830b5c1bd9440a73f07ec9cf44bf827a12faa0cc5b928314dbe373936ea7af52b49eb47e1826e1f82a85c2012a151b2e29c86caa9b3175ca6c540d826a5032363c4110d8d4976373925ca4c3015c93051538842454a3f2c3fd0fc9574e09e95d2aacb0804ab2543da31e50f2abbc69b2aed4ff609693fca7f308849fc53f588324fd241bc20f106d577635895dcabab04c4aea55cb843e572aaddc1352b7556de20795b6a3cf014c8f35599869656629f8c21d27e153760fd94dca9f70384a7d55eb82660432a04c20128114f8e11093e2a5431a7495051f38d5a47caae1c21b2b854f2e10d93caabd3053ca9c552b843254aa18fc13f063d4f2610d93c8a71f07ec9c748438bae210aa75c5d729d54f7e1a793de9067180c41954558bde51529dcc4092771031606880c4a71b085c9c6482f8d4220ba147c211051d2066356881880c3012403053f78d5e4fda977c69725dd579e20492528ad3101c2b45131808644c26e2c18b1b8956a616f95a8abcb0afc9a355e38fd6214c37651bb8d4e46eaaf0d10706c9433616c834b219916be2d787150d1e203aaefc6b70af1577630993f7097615e285dc4ab03ea42ea8eec21d23b9576e10b81ceabb3105c31e821f0b8d1f9609883c5093e0f5c3f284daabaf1a542ac43f588120fd223cc479091a19faaeac49f01f20482ae9c6bd068d15de35a8576aba3) (ReplayFast.packedGroup 6 0x1041874ad78af22b5c2b95767873255fa00ac745002a017408753b59b8e3aa40c58f36a62b06a49da938ea363055c9a1865f09e51f3640393148f430dfc8d887cd246913e60ab84232c6a1e843f784f9217d1d56297881d248d13e632f84f886bf055c211835f0eaa45fc87684f90cbe451a958c69f07ca180c95851cf8d3e473abb2c2cb0c9157962f895e4a90b17c4a4257638c825d7432157619ff215047c3575d81de1132b6ec39906e94ac62bf92b0acf3094c06c8250a5a746ac96954658dea181c3048a08a6570584b3c932aa38b04e40d191c506854e4634d96dd27225192b88d07b031e37e286ed107218e0e2c86e566d8c1259b2b81c51525c159fe8b286faacdb0e2437d50dd8df61be42e690dcac6b08acb2b556f872a55baacac85d269d4e1607a812b270952be3b38796a8ef1c9429554718bf61bea9cdc227055e56529bac51925e54cc62be971aa62b213c970484ba356441c4254ae3909a1fb442788110d3a1a0433586630ac658d43604ae1873655ba56fc57b27b92b5e206821b0b8d2b3e31985ec958b5d5442c4ab98dd2211c555d0c7237d296634e858528ed284eb2694710dd126e606f80c691ef1a6c9cd96dc91eb17f42ff8a2290431e1c3b881dc8b3b52bc2ce481b831e37f2219c40b07e50f0635586dc839b0734567869115c2198c989884f0fa64cc457183c125e6284c98b8aaa87832b3c3488ae10d024c5456285191571073698a8ac50a2e117c56788f511ee0f0456f881b1372073411782250bd608b42848a130fce17fc28a8433091e125c266811d0a4e29643fc868b0a8f1c7c87c4433959e14541e983db15ae14bc4108aaa839b0f0456f881b13722b3c98a8ac50a2e117c28a966d15c2073456b868925c2213c428975d0866483c3fa872502d64dd431082ad04c606e42a383d32e06149a9bac5fb0bfe2b8c8888a12839b2b3c28a9315158a145c37288f511ee14dc2f981cd14b21a2c87c884f2eba10cc3fa811502d64dd2b36cacf0a2a4c5456285170dca23dc989884f2eba10cc90787f5023a04540b594eb2cda2b5c2f9937584d609a40e382ad2cfe4dd4310566d8b1a45f4b36862290370f045679315158a145c22f88f511ee145440d8a59023a125cbae931325c22b8456b90c107b60b74b88481b8a2a145c1c0881a88672144392884f22e2117c284841d0a4e5c14219575f87a6123abaec8510e4a117c24984cd0a4d0f061e08acf2eba5a3457156ad85965ab2baec51514264d3c42c871f26264b8457085af15ad0f06bae839707815d7638a8ae10e262b8c998c69b159e4c4c42390c72d622aaa1e0cacf262a2b14308851507822b843419313109e211c42887d3218e1c949988ae31d322ae6b978ab8a6632b3c9738aaa878323dc47a82c50d5a0d541e05315959e143c9988ae3262a2b8434d91690d061be496a90d322ee0624295575b86320ee2bacc2b90412082c3605757891e05cc24a53158d224cc45718acf11ea23dc8b4934f14260d541cb97530d5a50bc56f8715058a0f0691792a7248a4c541e057538a1e195c32690d324fd5d0e287916926d34da437c87f10cae49fa998d3312e861c445705743a6622b3cba9927f0ca21c4cba157538fe221449895331a6622b8456797530d6244345558a13261a1f3cbaac71f26255d4e277944d87325b32998cacf0a1e1a44b468adf2ea6444450985ff26622ae439492770fde1a248b887f528994cc6567968d26622b7aba9c6a70baa5d461cc8708a66313849988aab14b25d3e3459270ae9b1c14295533dab624cf2ba5d377279d4c8e9d7929702fd4ad68bb93230fe2193495a5749804e049aba3c0ff2e8b02940b1574395be49c455557418e261482b9fc20d23fd5cf69d78dd2aa7b0e64a9e5553882e554ab9dce0103163b5ab9cc6a3237d5cde34d86f4ae6b1a542aa57338a224b82a26d44d15ad5cc622e84e109895cbe26892c2ae5b213c37456f1a64a0e040dd96f110995cae08e869925f5172e2e5861cae53116491553b1a2fa482c9704697823a4bbc0e6869707b64ec2b93c0f50e6150e611682bf28715b6e210880686d30e2c1b456a38a6e5b6ab48c67b2d21574e10695d2ab530e5cb5141b785c606da9f1c41927c554ae0d7952a839b17cc08e92ef039a09ac34b83db017256a2b7fc2bd2dfd4a86210850f086d15162bf85452541489e9ac81bb244d5c960998730ae47177415556698d5e59a2b90c5850afe2a422abc59f0aad208620f8820ae3f071c19d571d8ff2149ab8dc5f90c39207620f881c8f03184c2b9966903b20f8414484470faa1e02b1cc5fd2c7150c6202856c8a8b50c42a25719a4161ba2b8bc3c707bd5c5634a949aae27196c93f56598c0e5962b88d5a90fce109c284570f8a2e54eab86c1ab2b855c2e210850f09f55c26304822b100d5136210944d0c395c1e1148806ae0b0f4cb81c4cd091d51963429464ae03104424b45458d0a1512b7fc22d04c91326268852686d30da487784c8adfb08b430882bf05455bee26286b50ad15be63038a66adef095412e85ec8aeb18342ba45a98b521ad430683eb0ae15bd61be89fcabc7578c1b256d18c1a5b42a19c58d28655bce2c69604ade31e2c17e56ef936a43dc52b56edac3615e28d1c61723455bae2078452add3021c16946618a5e198497052f9a5f22132b73d0c724d6)) (q (ReplayFast.packedGroup 6 0x2c0c28c8b1f06b21c0c1168f492346076405f84992b522d7a24cc60305be204c3ea924688870d64b1587030dfa0b6c59c8519088627c4114837f12ae2c7c581884f108e2044883836b05aa1264b0181d905be2d7a221c703045a110c8d143598e4e0d623aac51521491c9e1c3822b04de0b6c59c881d16be1abc30991b71606182c061844b083e1d54923878116b21f3c3eb85a30e4e0a240ec857907de00ac0668ba9219520761378b030186207416d8b390a3246dc2f1844b2cf64a5c6f7481d960608ac06186050a622c7c1f2881d088d20be0a1936a85b70b6c54e882f13e2277c5b2895526162b924efc68b016614444ef837d15ca08c41ca919b02aa4c2427a8ad38fe221445a449df816614444ef8ae504620e548cd81552612512427a49df8d16055c94d482f85b62a740598511264a211c88391ab070220bc5728229236120be4ef8a4b016614449928847235620bc8d949df81661444992884f0702089c581944b0d2f196cb2b4359a636292a16dc97b12f21a5c5698ae513be0b6c1ca837302b205741738033226e17a42ee8699023a5cac9d292db22020d641ed92e5222e4cd499086b127e9277e5b2895593be45a44aa4ad38d2e27c494f838506fe08a40598511070e055c525910f15a646c294fc37f045202cc28886ef108e46ac88383650cbe48ac58146978d2e055494f815715c91a5e4bd89790d2e4c045ac530b86fa0da2939d1f509b93c7e1bf822907122d4630486f69693144c3744b4386ee2b92595c6b306fa2a7434c82d92ece0d2c18f830c95a71fc442887f30fd62b4c9708b590dde436c572837f06fa27c4b718a9c95a70894116823713e22b941bf977e8887029406480e301be021c94b8b03017e055420f8ad3070a02cc28a8b2b09363c9459c84f526021fbc8b887d32b3a491c22183fb078a0f5c30187bd8f7a0f9a595d62b0a3a4dac27e8ec9031a3d82569c0e3014a02cc37181550a2a0e6c65b906d20d61bf427e90d71672058c98093d10d2a2d62224c4232e5249cc2244a8b84ee3c7a51ec1871bb5277e875838d1495255e87b9341153925568718b02905f05540b08b390a224c2a349d19322f220ba2b2c40907e513de16b868b2bc50b7e3528564816702cc56982df151650844239107169a55545958b430faa5a6c51e976b288213dc4ef42df85be25544ab95551656056c0af91750d322d3422f944685bf2bdc5a6869905be1bf4349834d2a0e5d9a349cb4d0d321a4c29d94468d2755545958af7169a0b7c37e895512ae142c28b85088a171a6437285e7084e1a4a16fcb4d0d6625544ab955516560b7c34c96510dca50fc2854b158d321b9423285190d62597cb3d4af7aaaa2cac28b8b4d2aaa2cac57b8b51147a5a0c58a860b01862d0c3ea96dd16920f942234b51a6362d3227bcb4d05d613dc5a8839b14795db68e886e50a0a142421284270a4658fc359867eaca3555422f8b2aa31314bc8c492348f3b1e741b5555596861fc40598ad302ae108428984f4a87314e429b85c2a753144cb284b51816657b456944f789ee2bda5a6cb4d01665dbc5694b4d96a25e0c5a6531f909e452e9079358969b2d44aaa914b169a2d440598ad30dee08ac1148a3d13be4c7c42390c723265e1298fc0b315a608a44ef822b147a5084a1c514b96a24c7cbb689de8def452c37b865327515db60598ad32f0e216438f94212ed95e1e0598ad306fe08a42fd97830def1bdc326914aa63f2d440598ad326822a2ca10837d0d16211c91990c7263e28f25a1c0b315a65dbc5a152fb86ea07da5a1d2fb13be21440598ad3246a50845a190cd15155e16ad48b48af0702cc1c58ad2af030b5ca2c5439951650e491a8b42ad9f08b4b67577f8de25df6329836aaeeb1a2428986f0ad9f526413455558c0e2bda98fd5a916920e2c8c952fb90a243dcbb6515b8af215cc1e6955489ef2a2cb468b4d09ee213c3e980b315a60df442385fd0896107c64c918d2d9e089451e91a3017e11127a4c22d22b513de059942115a502ce059915888b7086c0e840b38166058459542859d62062c6e940b3a5f62d441ca82852b1a277c373895712aa144c0ac815d22ea02ccbba962702ce05bc05e939d07723fc47a49031010e3764124818b07023e9c83d8eb715160c0c34c957281674bec5a883950a260b9c4aa895702b20574142958d13be02cc818838115160b6c98f40b3ab1a277c05992fb16a20e5428982e712aa255c0ac815d22ea10840aa828502d205b48cb845b07025df434c8a8a88b73ce4721813303461d6c3a18111021a4c9422d84f6aefb56344ef8381288e2a2abbac39505ce0a14ac689df12ae255469b8381232e2a2c9b2c699288d4c7e08e86990066465c9d283db092d4bee142916921c62bda2b2c6030ac90a161c2895712aa0a14545869905b644dc98f8a3d071a2d44359834b24ba55fc18f92fa850b5dd457b8285070a436a6d6d6692576152c1e84285ab1a277c1c08385044a179411b92df147a182c06182e10d665a349b28b4d055e43dc427877f050a076419a83b31b595dee35192d6aef3108c27a5777842a0ccabbacb5121d60e3451e577387b6583a8adc61722b55dc604f8032ac871b94b2155e1a5925784375576f86fa5db69a08a8aaed70e147928b152d1a2d3457b841f0bfa11041f083e509562d22bb4c6990086) (q (ReplayFast.packedGroup 6 0x4d6c656837d0702073457489bf0bf21a7413282ad28ad21065b085390a6e16f4994833f0bd2175c54a8a9b15421a242fc96a32c920ecc4208cad04ca5bcc4d6482b9056489c94f8bcd19162f3c09a92f9294a312c1029309a8160d0a97cd3a718ea54cc6564bcd839220ac913929f261253c433685e90cf614dc2eb853d0a764be4a2593a703aa0c4c1348339017200cc0928523179a322417b8ca6a5f314dc29c92f8a89720ac5e1544985ae5104114818906d550fe09c80db22814c2629b8539008623944b694a712ed4a7e94f9308a6970be4a0653098a7214dc2de934b0a4633ea94fc5390a6e16f441586790a76199c36794510929489e33d8667061944261d68334963b4b0c5a2482b963a20ac0e4910916c2489a884c53726822a54345804129e2199c8a2847f09c2427c58c927716612c76415853726822a54a78866d0cf614e42de9263287e1b3c18f9109066a20641c28397253d20aea7881c90cda19ec29b8539163a15ec2de9263287e1b3c415831f22120cd41cb930928cd45f6286909f27b144268be85390a6e16f4020811b0cf2199c10a85c122324724884848f288f145c290543fa4c614e429b85bd26960c7a58ecb1d244e0104a788667228a11fc84f8cf327b3144c28a8b2ca3cb2d2c2888b36963b0104a788689039214e45b091e50afa11fc270909f163a49dc59b509f8a7a14ec84f53098bfe17e452452f9952a15f454d4543ae32150a8e2c0db23894b961a5866d0bd219ec2eb85390a7a0cdc9d683972d223d6c0fb529f948657b456e52638cda19ec19b93ad072e46da913c7172d4547960e486670af645145b0482b90521c7c41587b90cf2199c34492e10a861434baf42fd85ae0df417e4c77989a31dc1258b8a991b313464682f917a146de10a918ea2fb14dc29c9137811602242e0510181f600ca85ac68922dd2d8629c8b60a13f1f9c8e84b6196c216342be8b6296c314dc29c961516b9260e10b81d08f1b0b5c34682290376492c3c682fc9303311c2a08cc692fb19e433388098822124a0e4c53716b614e45b085e90bae14f40e4935b15ce202485a897d06a20d2c8be81d3213d25f629b8b5b12fa260429c8b61130631f460c8c69195a083409c80db0afe16048a0498393060df454f4983930625fc2f485d70cce0dfc4f98269285a02e48ba50b5901214dc5ad853916c219b4333913722020e941d690b4a26f17a49ad8ae70a6e2d6c29c8b610cf614f433382c1057a07444f9917d061644da880c5e926b62b9c29b8b5b0a722d84336867b0a7a44044f9917d235344f419a517d867e0d541a58499153e1a142bf837b05ae489a880c8090bd24d6c573853716b614e45b0866d0cf60b1c8c783352daa0d5454f849906fa15fc65648098bd24d6c57381c90cda19ec29b85390b7a0d544049101066a0ee410a82bd231d440629c85370b7a07241aa9101169e2d6c2f4935b15ce2024344857b0bae0eb413281b922fa1ee442690f8a20314e429b85bd0cda199c1e186db083248da61fcc3f19aa150466050fd81fe53d285ac6d9093215fc67f41c9833a42d429b866d0bd219ec2eb85390cce4d6c87e8ae70932440440491a9251a0c2c0e485c108321b6c1db91e4a35352c454f94eb02e22f0a404c57b0a6e2d6c29e89f308b64d2454f868d17860b5c1bd810b101144060ce90b521fa12642f4935b15ce14dc5ad866d0cf6199c36c83af076e0cd488089f322625a4489bc37f187206ec54f51018bd214dc2eb853d04ca09a47ad81d302e24a3287ec5e926b62b9c29b8b5b0a722d8435d857f0b7a32b41be9341153d42d629b8b5b0a722d842f485d706aa0d2c2de849926522a7c2bf8c4b185606ec1d8909f84ca27ca7cec2f705f23e725a1c53716852d962f4935a96bf105ca1c4b5995422a542bf8a9a9687117434a938896733ecc1258d46965700c40f983f08fab11743ea4b1f8a4a427a581d2f90de12a76b1f90fc8b771a0c2c2946f0dd116e62dc85bb012529663418a5891cf1444475971c8ff71fec4734903a3aa0732475d17f0e3e49fc3288b488ff723c42668b03153a194432684e111d62c7c29387fb0fee1f7486384a124d60f944814b1f8a2a23c258ac6832585240e48189f103992c0e47f86831539215e34e885695cb181cb9b4a9d91e2292e26692c293e3184c357965493bf498c7bb497b83163d824bcc5a72cb9255e3948ac72e722b2a3c7c78f06012556021953e90ab043c00781c0903b1c54407481380a6015c26547d78d720b8c33f47d58d224e22393c6ad10590d6602b93d885b725e416d8b3912f60d645a1449986b22b9416d8b3912f625e424c90d706ed12661ac8ae505b62ce44bd897902c220f21acc2db16720d6438b85170166110e225875486b30d640aa82db167202cc58184431496185c1cd8e99163e126442a8b5f07ca117c284844b216a1454849449985b6145c59c444385b62ce41ac81550732126413783870186110c6e480cb102e037c75581851e711266b3d85e31d31110e1ac815505b62ce44bd897906fa2cac58a8a9c86b30d6416d8b390886292c24c87270a321c0c94b8b03070e030c5958dc88e4f126422183991606292c94b838723511266393844314960d643818b03070e030c6bc92751df1110e221849913e20dfc2258ef28933110c24c872788963bfa24cc2db1672) (ReplayFast.packedGroup 6 0x5686ad083a7174a062c60e561581c6330aad0c3a7183a06149418bfcab13087418d918f06420a4465a8bdf032e2e92aacc04d04021caaaaac5370a72333436894daaa7f03446618ba500a2442aa7ac00d01694b061fc92c107fe14b466054bb8cf6199c18693a6a36f0fe44c1921c979b093c9c74b6196c2322a5cdc0d301b62e6a424c041179921062ef85d7108221248db8642909321242eb9215237a08545af4849858a1c5442454b78afe15f424c54a7a94e06140c38b90a963092ca2d54198bbe175c32380ed2831529e5eb819117295296020853d0a76029407e8032a75b4eb46675321a642307aa25cce3080a336aa1fc5370a7652a29d6cce30abe316a990cc110abe30aa630cc6119fd4b96344958925c14b0620184051989335e126824f18653186630855f19ad4a7e67f8ccd0a82313290fd29f185548162f4867b289547963bc8252a2fb4d64b6b9440a2af10644c1510184422d7a4c1c21f28711e8629b853d13050bfe6098249183107263d082ff044207242f4835506962d7c994910126b6322464d42ff8f420bfc2f49157069632b49ad8c88a2af1e840e485e90bae0d2c165932904c932266449204a20317a42eb915699130e041bf8a5e9903489444a4c7d84d207425eacbd51726062c5f84b65842a07da5aed3590f72213487b4b19883250e2415c211231d2076045808928711e860e487a1103a19b433d884107560cd240ec7a1103a53c417f81c90cda19e42f4867b0a6e14e433381a5034e20ac19b833516ba1c54185935b16322d8c52f837f195a08542e191c908325d5a58cc5d70bd20994333867b061626b44df889517860df407d8171187231f4634969b22ea2de4102809528b520ae3d0881d0bd219ec2eb8667070a0ebc1cb83910616099441586670cf60c2c58c8b6397860e040b88c3918d2092c5bc4b5d8bbe14dc2eb85390c8e190c20b80ed042a50642e14b5798e2311c1258b84963b08141048c32908314e429e82cf058a07da3d0c81d29e20bfc0e4866d0cf217a433d866706164d6c3d092f9059e0b2c16282d1231e0cd41c28841112a26b44cc89bf178608ac1be813f09ee32b48ed850d2392106424748418cf619b40e487a1058a0b3c8c78335075a0e142f4935b103a2104333881d0cf60c2c58cca5f06fe32c23d0c5e926b6199c40e867b061653c429b85d704ca0ee41c283971056210454a8a5f0f42055c541851711ca427a420c53721ee0e044238c39220e06eca208adc905726b44cc95ed137d2076a7882ff0392186c33685df0cf614dc2eb853d0a76010c41593a703a6075418994b103f2090419a83391916190c63a83af29d632b4615881d02721e1c3ca834305ee02e48808bce9057072429b853d16ca19ec333830d008653c417f8841195a4b9407d9175105653c40dc93b1008645f2415c5e926b614dc2eb8add06fe20ac4f44afd8cda199c36e86390db5262631e83c2903b082406d82ba85ff0724333857b103a0bfa3c6cc530abe3202166c5370a7a010c10b82cd03a114b629c853b095e0fca17fc5370a5a2d7434182ff099a2c7217fc57b0bae07242ef878d0c8a14dc2968b5d0d0614e45ab896d05fe53c43368679131210245a28afd22fa180c87c94bf109e45c43e991030b7e02c458c84c70982049429084fd248e02fc92d4989931215ec2eb81c90bbe1e3432285370a5a2d744b682ff29e22d145b186bd09a22c64a5a91e7024a048ca5b896f01d2038c644925b221313f42904b638a6e25b4a78917d16c526263c6898896c714dc5a28683258126260e4857b0bae177c0448091089a19123c6c5370a5a2d744b682ff0af61e340e4452d85fe15ec0e48539130a14b44c48b630f1b19b433d82cf058a1e348c7910919d92d9610b82cb03a1262617f852d0afe0724336867b0a6e14e429e8667059e0b1416581d1231e2d9419a839115d20c2c1bf921f16b11e3697c814529e219b42ef867b0bae0b3c16291db231e105419a83ad0c8114b617f878d099a14b428692e110a21c944c4857f0a4e2d324c4c5390a4e2d2a4c2c9770afe261a296c6790cce14b40228041092d14b626694f123ca15fc2c18581130a26245a6932125c2321c63888510e4a50fc29651e58a722d2c8f2926d25c11e360e4857b0bae177c32285370a7652a43c651e58a72427c8f253218a22427c59e478d8cf2199c24a848f0f1a4c849d654578d7a45029d6c5e90a6e175c29e955903a94b9629b93ad25ca0c4a3c6c5d70bd20994333867b0a6e14e45b2830b294a2d6217fc78d05fe515c2eb85e90a6e14e429e83510696074c5ac826516ca52961c0921e96cb27d42bf89ee85ff15ec0e48667103a1e3429c853716ae2d7434e86830af6175c0e485df0c8a0cfc33c85e90a7a199c1a8834b06a6074c5ac935b04ca2b744f4837d05ae43dc61c8c69109a092c3c587ed16f20bfc36195b70216133424a478d867e072429b8539055a515c1a583b305962d645b2878d13d20e04658478da94a15fc0e6878d13dd52964fa8ae90f1b0e043c654578af60724333881ca89756848c352f98cda19ec29c853d066e0a3c9d6529fa976303a5e6c17102ca496a5b0cc4b05ea32b2420d4f10cf65da42f485370bae14f4333830b285a116c8ba882b817209a20e4c1c90bd214dc2eb853910560cfc1aa834b265216f45b088410d16))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc2eb853d076e09a4662930703a933161db866d1982199c36e880902e2051c0228051213e037c2ef867b06163314207809303f233a43868ccd0e2d33a6ba08452998b19b433386dd0bbe175c3228a9719c5330606f848301922e8604e80a503012e3e6008c090d7a2fd2187cc571992043ca1f847b0a1a443433685df0a6e175c29e866702ea05cc8948091076e0ed491386450dba074c5e18a9718ea2e246458cad189609341878bce952f14e4a708ce9296e163454b4849a21a315c6648cc5021e3304424847b287e2eb45c78bb30cda177c33d85d70cce0edc1da8ba1061a19145ce86dd05ee5312886cc1d021d315e62b810e861f17a433d85370bae199c0dc82f9061e099c2a189a4999333146168bb5199233ea674c53929865382664c0df01964a0c3368cc9221a1482666c66d0192032c04a826f15c214845c38c49296231ca665c5df0a6e175c29c85bd1306191a664c51723a133160878c57021e02fc6628cc119be19e43338cc7092605a428b81750a3a14e42b486790cda131c5d280bf008a049492d4cc78a6e14ec20883de998b50fc0874cc38ad2333a660c173109132d60959726992b06541d58b7a987b14dc29c8c3c98ff0ff4adf4c578a6e14eca548c20987b18f491b4c1d8a6e14eca284bfd99d2127c5f34bdf94a20dfc4ce48098cf214dc29d866710120f7a424c5370a760f7c03e897d022a21225e3c5390ad1150e344854296fb05049b54b5f80a603fc5af45e78d9e16f2296c40b0a59043e0878bc70a723324a9f85e7198a2f7c25d8cc1009e0ff462b816d02e605dc5fe8c95183a2df409d803701ae30f4a6987390e5e330c6668cb518fe0c1419091131861315e2f386790cce123a5efc5e70cf2199c5ef94bd091d2e963368679125f014c02b84c68bcf54fc66484ad17be52945d2805518ae01ec03e953f199212b45ef94bd198e52b4660810f178e179c33c853902ca142449784e10abe50e46654ba5aa7e043c5e3811509be2e9460e88492b4a330a5d2d53f199212b45d2553f821e2f1c18f8bdf297a54fc8e88165294954fe28e8cc8925f24bc288894ca9e7144c5934ba5974a2f7aa5ec10f178e05cca52cba518394cce0289332a82f18fc9f94ba5821e2f1c0c2818b17fa4b745d254098a6e14e4a5e53ff81f6543a9cac6390b794b7602894a48acb14e429d856498d747c4a684c3d8482093c1268c3d0f4231aa087c10f19852d7e29e853b007e5dc2421c2110522463a087c10f10862ff407b8c7f16be32d4a0652c18496498604c80d901692d7e087926118fd210e4218c1d021619e43338169092d210e42180d316bd210e0878c7f196a210c930c2f7192932d629b853903f208341048ccb18d618f420b85c09087498465a92c10e721e1c42192dd075a333296ec10f021619ec333830f187a31fc09a867918d64b749ca8b7d274705bc24b53958072092c05a93c710d6003439e872aa5bb17a42eb82649087043c08585370a7a52ec63592dd03aa0c4c120884318ae0ad4137827725522e9296ec10f0216489a960c10f18fe1e5409a8342843b04d410282f90685043e661821d021e307466683a9196a49860c78b5e83bb025c05a410f821e31ac10e8cc303ba47c40b38c9516fa093406c80b5012e2d7eae28ba4821f08740ee87430a6e14f45af8b7d007e027c9c68c3d192a0bec0b38c1d0266043c07980f522ea014c5ef4b5f83ba47c45af9261174a025c05a82410f424b7461e526196be4b040ee9261187a0ec460e8133278e4b761278c9496bf035c5af52c185d64ca496e52a3852a4aa210ed2c1183a07748f88bfd043a2df495183b118d54a8e06c92a329a14b065fe8133274508765fe92c1043a31ac9ca93a3992a03dc0ee8743021e0bac17d932918794e560a68cc301d200fc0ee8763026e04ac6628bdf082a44948f38c57043230f464a824929b90876661803f01ee07743a1821d272a043c09b812b198a2f7c20a91e6a72b14f429b938d25bb30f417d8c94a58330745fe93af030e2e92951c5370a7a090412593a318794986028821d03ba47c429b853d00864ca40e8938d05d609045be93c729a204ac5fe90fd17bd07762ef85e903ba084c190831b2b12463c5ef8cb5054e06340c98c1d2b0a2ff25afc3b118390fdea04855f00260f9a1f1c0f502560482166c2210daa2d7a0eecc5707c6077466441e386964ca20eec31d196a1dbc33c867b0ce614dc29c853b03ba01b40998137183a33149eb950f1982009c0f18ccb0daa1064a9441e3aaca157c5d281e301be4ffa0eec31d196a1dbc01c85370a7a0b34930939519964b04aac81dd035230f402193290432074496e8c9507ee2e9406a80d125450fde02985390a7643f45fe8363039a157c66084bb07ed0776a0b81dd174a09bc0655395859a0c7465a8143009a1dbc1109395187a06a4a0b81dd174a09bc13a80c718d6005c04e953516fa0fe4a9f872aa72b0884a798b5f19854a8e5be938d18d549860fe820118d6555466542cd8286014c29b8539011649840fd81fd040230f46358ccb059a4a8a930c0cf01160c7465a804d0ede14dc29c872b2582332ca9494f3187a06a4a0b8cc301c62e921f1cc57009a1dbc3a780390cda19ec33985390cce2f7c19e812b01ea048424d83a518d607f4ad0808b019e5854930872b174a330413b83e32729) (ReplayFast.packedGroup 6 0x1d84034894302e22da40b587530a7a14dc9c6810f07a605c45cd921f0cf605ac2f49187183214e44218565183a4c8408981cd06fa2a3a5b4c06912861d840b88c1301aa2e5408a856496bf0c4c19c494380d2043c1e986790cce4e8c03487610cf219ec08485650ea6250c0344961821e0f4c3338679092d250e33c8175021e0f4c33384969013043c1e986790cce12523a9d4a717e1159601f853d0a764cca034c761021e0f4c33c8667101203644b080692eae304a034d2f9101203443b0806910860ec45ca4069a5f22d7c5cd8961128615943b0806700d601a40878b690762308c6089321183e0f1424f83e70ea61f04007950896d34be43b083b117ad250e33686791286131a5afcb5f10112586404896116bf339c3b08c2101b20edc6374961aa5e105440480d90ec2033c60984530c7e30b24a1c409296920264048b7f0ec22dbc08783d30cf2199c4a18173091e52b45c349438cf2043c1e9866710122dfc5c394ad092920265c0876116de202408783d30cf2199ca97849490132e043b08b6f10122da406a8b7502ca32545b648098ec22dbc1f080cf170e0144020866d0cf205cc226909f082a2ff23b0c0d701a61d84a668b6912862dacae288089287035c3b08943299a2e6c5c480d316d2210c5b98c1d16fe157c4b0805121fa2d7a4b0c10f0a6e14e402189610a822dc25afc0d70ec22db43b080d71286034c5b494cd16be06245bd4b5f852a49d23b0c943019e2d7ca778051013a210c64d8c5b0ec22e445ff8bf9031232da5c8c53d0a6e4e34621896b1792537412080bc8ec32d7c29e89430a6e4e3462194ef1086316c0d4809d00d2033ca00876096bf14f44a180d30a724ebc5cb828f17462e445af818917252e465d1818d17212e5e06993af187630745d3810f12862e6c5d9853d0a6e4e345cb85411732157c5ce83b317692e765d68bb30cda14dc29c86670dba2e7435e8b549877034c9d78c1d174e043c4a18b9b176614f429b938d172e150401f80cf0a7210546228c3d1732157c4b28c3a988b105408780d3275e30745d383c512862e6c5d9853d0a6e4e345cb8541007e01ac0678053028a024c1088b990abe31143db83d6988b06a40349508987b015461dd1dd25f1307629c853b2b2d2fe614a80c69737105c61e494392864ebc5cd4bed83f2082c1038bec8bcf14dc29c85e697b314dc29c93948bcf18e42f342db81b6068a087c10f198e0b6a24ec3ff238d0c3e14a94c6861b04443a1954085b7043c60e830f061a043ca1f82db0a6e14f424e820b040e2fe461d831b06422f649c68c6e987714dc29e8c51271a30c25fcc30f093a081c18681f904162fb4087943f0766339a5f6c5e90a6e175c29e8c7d18652f6661d818d17b12f1e07092a296c332f40c68bec861f043ca1f8cdb061a043ca1f82db19ce0c3c06d83b318dd0c3e16d830d021e0c3ca1f944b178e2f9409d8bf900721cac03987430f622d845fa8bff188a05bc5c04c45999e57ac9fe801117c60f9c19093ac97fb131c28e4bf9821e0c3ca1f848917912f965b1832117c12d8624d82db0276043ca1f8ccf009e127c5f1814326d62ffc5fa8b6117912f1e5e3810e893b043ca1f8ce2861b043ca1f8ce3021e50fc641830f021e12245f2866d0cce1b74a1f944b0a6e14ec28b83df080e336c286867b0cce1af45e48b81199e05bc5ff8c9b061a03dc17b8a810fc212748a94bf581ee1cc25f2c2db1982043ca1f944b0a72337c6718bf517922fe4642820d17fa334485c84bb27fa2f925fec20d05b6035c01b85370a7a013c9f0872b0e721d0caf581112b76002c1758c452ad602d25fcc2db021e0c3ca1f8ce317ea2f2466f80d7006e3304a258c830d7a08345fc84fd17fa333c02780730f86136c62cc49b0a392ff616d810f0a7242e425d93fd17c52fe616d810f287e035c29c8bff198603dcaaf4bf5821e12241874bf38416080c1048c4b060a322a5c7c22123912d8624d849f063e2f8a187c10f0a6e14eca28830e92fb0ff48ff430f821e50fc187494381b6035c5ba4849827604b45f24809830a2db2187c2db061e53bc0878b6112fa512ca59880910922ecc6758c4b18ea012409d803b040647fa424c5df0bae2024322810f16c225f418782db289652cc4a194ef19b6310c09d803b17e9202640482db2966177c2eb83b310912d8e027804d18b12bde5fe8cd2861f014416d819d021e011433c86670926045496e830f22e921269288af70c82502467f4809821e2d844be884910112d86048912892fb19e429b853d260e074a404c2db29de3304a2594b3021e20245d98b9d172e083401d91ff009e2f1c5d3480985b633045b1897d190620245f982f517f12026a2582db198253bc40494b3190625f4024816b16c22e3cb9f4cc18276315e09c8c8492fb012440482db29de512ca598b6312fa05ac5c78c4319c62fd610391fe971f00ec01b8b7096c7061c16d497d809230245fa8b8f17e6083401d913e901320240874849821e44a44be92dd05b60674028853b0a7a043c022811500660c3e04e817e85b7043c6648c57221a212418783b5198220240b88ce90bae199c33685df0a6e14f436e8ccd03aa0edc1d78cc516c244a420786450a6e14e45b1911305b627b42be89e6a22752fc28a940899d319e498394ea999b19e49834cc5901205c466086790bd2)) (q (ReplayFast.packedGroup 6 0x10402294ff111a2242431c971053625dc01a8041008a218c46990f7108e431c9ab869b0d4625a4a7f891e90c7089c304852f10de0e0444c8807109e2d244314899883e2302437c2270c1248d48c4884f083e483c437842d21be2302437d235109e1ddc11386092312108412981bb10c75a9c4644035806a2264437886311e522668f5923290c714bc3048227120e48f442788bf241e1ddc40383810376437c1eac42d04a500d600c803510c6225c43288a9113222d41c090f7037608a416b884f109a483c3bb878b0fda437c9ac82512cf20bf418083d5041a04d4bac914092f31a6c36149778d121a2c46948b580320104022869b0d4622d4a7f889e92e300fc021882292cf18344bc494984562d4237bc37f0ded24868639356921f1a0c34588de91a72e8c46945578bde155a46cc499111b1a6c9ab488787124d422abc043008a155a434d1650dd1187e1c594708b8321743fa94428ac71ddc92542478bf6187a00cc2470d22011402094ff2452158c44380190b82117c24b850d0dd21a2c43488d3045a17cca6b45c1808a091c02094ff0ac6006491485c10dd61bbc34588cd0a222322443c563048e011402094ff2452006491a85c1a1d617048f5886e8033006442788470fea431c8ea8887111a17ecb9c947110ea0e141168782911b091c8a795a91119221e00c888712424894b9c89708ac7091c022804129fe00644a4856323aa2484935890e8ac70114123804129fe252434892290032010c42e885910221fd438f90f7118a2364351860112ce234caeb85530ab615ec46e85d50bba158c30f81d9055a0e5c1514967848e48a434490eb120d252612392290032453cac993dd0af6252442e88590e3e43dc46e88d30bf61a24b029234929325245ae88dd2e7223124a4c9672e72247a4a0c04b196924f643a926b10e524d65728910921717eca414907a1ee1bac1bf88be88a31084289845091df012c9454247848e23bc48589070afe15ec00c9313108e431c57293dd121d244e5628ae49217241c00c88ef0d36091c29f891312162b94439851512ee4ec434c81bb1181244e00c86f300fe020c04292250b8e115438b90a8920f091c4778907126a252456f80190d36244a49ac0190d3615fc489d6b112171a14020804510b621643f6871f0d7e4b84266850d092123be00c82470166242c49a851525c2214439288ee921746144894247927a0064379807f007e010c0228085121625a434a855b17461c5c2f9849908aa091c448490b927a0064379807f007e010c02280851216250434a855b17461c5c44185f3129e1154341850d10f617ec59c916e9217006449e890b0d2a25da123c5fb1a8e3ecc8468ce50c3a10b4123960c92ef1a6c02080450d064c4c42688470fda46ac35f91cf099a125422b845f08ba49fc48c493d8af6011402195d7128225a4485d313108e431c00c8ae5121524a63039482910702040208045010a2eb200cc019130a25fc49489870d062ed40418085173a24f421085131692213442387ed2356220c34a85c727ba25dc2fc839715c52ed6040807f0086011404180850af61634aeb896e9107006449489870d06010402284f108ae195c4414bad892250d424b498580322e7449e8513130a0a6c4724985803224a45d1896d19024c94427920f26b215ec9ee89849747010c02286950bde156a5cec0191252261c4ac931310a21c944ac851511df01040228527099a23ba494c041008a1a4490b8019127a2564022804129fe24a428787290fe2214491488e50b824c9444a4b998a5e47da5bdc24d1f0523be28b8490803b01040229216803323bc5bd8041008a1244040803f0032005c00e8085222217049798ae109da117428c84970cce1a542fa8429235e058c0c048ef8a2e23bc8758041007e006400b969891fb06240c38dd491df145c88885c102d246cc47e88ef10f60dfc5cc48fd8a1a145c88885c102d246cc47e931310a21c942e8c19d0a5513ee27d85d1236123f647e8891126a055c114837f221e5df494d4b99816624ac47781570d064a6a5cbc1911d052e4678782fb1e592dfe33e849696f701040228b738cc619bc24b4b6d8cfa1252595cedd270239ea441d2cd092918c635c869905b2590a2e0c2bd2c5d0a7e1c5837d25910a6e34c82d928e5017e02a80510bd6178c155405981c25a4a004cecb009a3a5402f8009053617bc8988e8d00b2344476284090c6e18c4b8b8e9d1daa3b04125854111050a6e0248d711d8a3b2c071911c80bf3b1402f80090be201246b88ecb01c6113a02cc0590092531c6b840a9842a10342b585c080bf102476540599d5e013474a80491ae20a4474e8059009235c4120824d273a344202cc0491ae2013474a82911d3a09bc001805f28b64ebc6884015880e5c5a004c0491ae2013474a8ec517d62fa4004808b002a0a6c14f85ed2a264f749294015809235c400480890116013474a8ec517d6005402492df1ae1005659581f7226a02a40664009809235c40268e951d8a2fac5b68b72800b01640048007000a000c02d82fb002a4efa5b9c0c7005600a405380a9226a594c1f84b6d809235c40268e9517d62fa4ae480c896d709dc15a4b6984220eac199494388e6121433f48f7841247123a9c58d0bf61a6c8df885d2aee23dc9079462897f1af425f406980d21d844a181711842) (q (ReplayFast.packedGroup 6 0x63c0cb8e7c90eb07f494e8b6a8a8f151c42c456f8ade15de28a805100a63b246f6897b00a63b248528197075e41aa2b7c875121222042918465111a251444a80b31132133434d96b110b61fb442e84650c0e015c02a8683112e1b0c2bd8577129a14c444e88d1265615bc47896e110fd227619f86830d360154029829f0ff60e44199489988ca015c02986b9098d225602b805309c21aac263488d804a01f429f83df111a133427080b30d0a4e444a98895112f1a6ca2f96b0912b015c02a857b0afe15d44a6488d88ca015c02992cb0cc6131a440c8811ec6223485348758a42220c43a4891831e06346b8488d80aa01441db83af20da0a841c688a69107015402988811ec60ebc1da833291030144029887b9bde062c76548758a42429a439c3270cfd21be0a195072785218616c886090cb0934930435d802e0d72431c0172aa5218635c935c90170ffc02047d1840609d4ab44563878a0fec1eb4557806e034438e444f81ae351a1abc35727411106b66851e885b1ab436e437b88ba1aac908430b8d7214842604301811602242e2429b8d3e17f41f285850ac21f44220427b86664ab419b42518d22124a042c415282d020e2fe87f50fa64b3a03fc41f0bfa110203ac227055e0942022c37b04520b5c0dd868d109e2134423920f0eee1e2c88390df04a259e417e830106d6100c104813517e9010e34c830a808300ec906403f802e03bc88591dd0db1007600b80532411005e14d8016803717542f2826a8033361413f8f1c802f005c00d88730ac601fc0428075089e09ec0208043008a218413d807500fe0214227801910521c7c2ab4019802e006444e8075122217fc310401b8032005c44e8075122217fc13d868b00fe0214227803f008a020c120822707020abc1698d2d1fee31b4218842d2315005e00b801900ea22c42fe827b0036219420f807f010a113c02190f7114a213c28a91710fea10dc310824304963104403401b803201d400b88b10bfa107c03f8085089e007413d801b0086020c4318557109e1f4c3fa84410c3a0f842bd880b2cd207dc456855f1ef1218e13d804100860114430cfad1caa0bec81c45578d161bac37484310aad202e00c8043008a15ec2a0964a802f01d413d807f010a113c00b8019018e010440580c31aa60bec6e5480b80ea01fc042844f002e006406380430186365a2abc041007e010c68582fb1a45007613d8075003a006445d897f0bfe1a2c4ac90f9109e1fd42ab862090071a2c3744563855a58ba2abc01d003222ec15682af2c5e22521eac18f032e39d2140c6a728f109ee03a88dd0032225c00e88e500fe005c042827b0e22243c46680c708a623040619271050237bc464851911890a0600e88e504f62334388890f2e5e237a13dc0750032225c03f8017010a031c229957b11810206359839f242501d600e808110061c5403a85dd007e010c411801d2d1a4d6c44a89010d1609ea040c01d01025a344c34081803a200cb468081007e010c411801d008a22541c0855726b60e442ee855b12da06ec7ca803f0086208c00e88950376006445d8227070201fc00b80c71b260a041ea4557807e010c411801d112a1a1c2ab4081807e010c411801d0d02202cb4688950102155e480827b85ae007400c88bb044e0e0401f8043008a2e8c4b681bb1f2e34741ea84310de2578c427827b0ac50206405968d003a020403f8083010a0e442ab8861174625ba430c03f0086208c00e8895070206ec7ca8fa10086007400c88bb00fe005c1d98f7f04f2031c6c94557807e010c411880b2d1a007444a935b0bba458c1c880191176089c1c086810cd6198c00b801b01060cd419b81f70aae25b40dd8f891f2a1bac427920f0eee4d64925857b0d7a0ab413c86450ae23e6ca7e8d9290170074401d68d11c91de63599750885f3e1c2178d308ba71fac4309470885f093c7f5442b86fa00d61c48948803b10ac28680350c361bcc03f803f008601140428455003a174c38b8fb31a8e10bc427931321f25c0c377890f12d2093c9778890885f01fc04280350c36115401f801d0de6174c38b8d47008a423421680431f6633942fd842f00321fd4403861d0c4215ec2a095d712d222a413886c88ba7007401a85fb0856143421797390032010402294ff113e48a4462868b0dd2213c42387f5220e188444382af11d2563443a442f8032010c022885d10b21fd438f861d0c425c0c2bd82ad2bae58bc45482af1101007601a85fb0de60104022842f169a1a44a7f891b08a20074495442f80322294215850d0d361a0c3748921108d10ae01a861b0de6020403f8083010a1154217871711061a542e390a90eaa10ac059442f8082011424884cd006a1a44a7f849708be10bcb9c891b11ce2462217c85f22d21c94a0e892a885716348f04035806a10ac46e868b003222c4304894f21f2211c863842f22e62492217c0191162010402294ff11b110ae01a842b09321a0c4a790f9108e431c49a442b8d32006401a88b10c12010402294ff124a114400e893087ab0e0429781bb085e437c2159325109e1ddc1ea8806885710ac21891e50ba510be1c0880310161ee48c68779109a094c2179324806b2e8c14d897712e2006401a886310de228c8c2889c90df010401f851702c20602431c97110c6220443788590e3e5c0c43d486f927a) (ReplayFast.packedGroup 6 0xe448fc42ef85da145c22e845716222c5c1778a770d162b4c93f42ef88ba0bb428b8b11162e11dc22b82ef08a1128620083d688a3117433e931321822c8a179c5730be6523a178c2ed08ba145c1788b112ea62c5a178c2ed0a2e1a7c17880b32ea62cf2178c64d05da145c178927716590bc617882ed08de19a428b850d23e61a9432687152ea62cdc59d90f9228a1684427857b1662483c8b887f527624d642e586230372275c05882ad04c50bc6176845d08ee19f428b82f12ea62c44541869f21822cf2178ca8d162e1a7c66042ed88ba145c9a08aeb05da0bc4351975314d90bc61768aeb2682128c237847508ba19bc33e84570cd2145c28682f108a229b42a98a7b0d124b84179884d108e29fc3ee90c723aa128453e45538aa629fcb9c885d10b21fd438f94430dde15ec36b86dd21fe0ea42ee85f321b2169e4d0837f14a9114628685170cd2115c22e847509464d0457582ed05e25204344942f08a229cc2a98a7088a3115c2868aeb29021a2428b866908ba11d4251934105da0bc4228942f11d6180430487db0b4e2a442508a8e8b4f154c501959314890bc653a8a8115de1144a1786890c02126454987bf15310bb657584a30a2e117433e84570a1a1a2c1768b0f15de43e499b884d108e0e1486386f50b92182441a8a3305ae4a4456442ed95d6145c237847508ba115c33482ed05e21a84351975316162c242d0914485e31a2c286948105e20bcc87c884d108e431c8ea86f50b92182441a82d70da2169c59795931461169e2a985a727ba28b2179c8692e710bc63459481161243e42a9884715562c32176c50d25c20bb442787f508de19a451242ef908e46ac93f42ed8a1a2bac970884723564d0428b846f08ba11dc337845705da1a8c559927f16190bb628692e1108e431c29f868b2902198416b82ed23aa1bd42fb86090da215cc189851f05e20bbc1798e4885e338ac1788f9e8da3243451742ed8a1a1984970884f241e2134345857b27622c1c17982ed1c961b4471c4aeba682128c28b847508ba115c57580b2960f4aac5cc4aeb8a1a2bac5838a792ef6114434485fb150a154c5444b078d165dec37496e7108d2bae583918515d5330686080b2961f19343518b0f15df5d4c96b4ab38e2a47ca512d4430af64512443c57b2285128638a84a08f7f167cb6044a38a2e117433e84571982128c9a0888689471434251868310d1128e34184570a1a1efc25190d08f7f49ac28b8aee89471efc341869b09a2128c96a928f0df1221e341869b14da2c1c989884d108e1fb4863910719862acc44382d706fa5e045129311070a58045854cc3a6ae43ac5124cc18a1a115c9714cb5ae02124a410c22f2b15003613a80d703fa516c15a800d1041325607b934a990b03d4a724c81806e03648e34c7f809657541fe928898fb04c41fe849f09b130462fe8c1098db17ccae64c5b8d52168434786d892cf1024ad244a18d52259c2d383e10dae13342504c4595b629749ac89bc988304f4a864c3d8672010c61dc20f2c9d307e05180bc9823149cb33861c97fb51a44afc95d26b523b6465837d11d9251e0d381a50b71235e8c8973891571a9c36d4833906645e4935488581ce0b4a21cc3550dbd10d636a83c284a7094c21a8885070210e2129c435110a235c4278777006e00ec1298227115608a4486d0eb0399235e21a888521ee10e69a088d6886b251c21a890d006e00ec01e958d039a107c28a843925ca45c44af884f2dc6508446b4bf9a6f64c4a3e2c7c523ae111221ac43511552fa69a7937910b910d64868037007a2fa43e2843497d3475c98b890c976b145c1bb47d1807601349e087d0975b03640fe920124c12e8ea6e82fb0ece1d1c46c4b9d85ee503200bc01721f92dae00b920496bb005c84f45b9802e16e2285c0170a150d6600b8358953b005c54e4b51802e5db2325c0170c952d3600b96ec907b005c41e4b39802e58fa571c0172bf9284e00b96ba88d7005c2354987802e49724c2c0172c3525fe00b961c8a0f005c2834977802e479a4b8c0172b8d25be00b91dc86ef005c1bb47e7802e1f9a4b6c017221525a600b942a92bb005c96d4959802e4dba233c01708cd0b0e00b82c2929f005c92c4949802e497a4a2c01724b524f600b921a903f005c40f4935802e476a498c017232d24ae00b9174924b005c8924921802e449a48fc017223100ce00b80328127005c049491b849a47b248cc24d0492348a488cd3d04963e82214c0ad0851243e371967c920f185c30981f692034c6c97d47ff802e10543ff48f5a492065c0c78e8491e7013c63f44f786fa13da1afc38706bd23c634292b091d31a2cb7846618d121982405c04f10150bf634582fc91cb178c8ad47d78a7a1f5a46fc1fb262923763418a1291b304aca0748d381ee5392468c0e117f101661488058800b093c00248cd83f655a2464c6b32ecd23161cd8f48918317ec47a48a38736228a234c2e508d10d3634c834c917f1a64acc48bb8d3250b2188c6990621225622e88948013012c00448b58d324f2a3c0c6af0f0107a61cd81e8916300a4b3148ad8d6e580a454c68b2c89229e34d95f8914b1adc85d48a3845a468a44fc0170832087c8f7489daa0e524244cc6992a21225e04f9626911b3dd4840818f1c01220638f94208aef117427082508adf15bc2bb895c90ff)))) (q (q (ReplayFast.packedGroup 6 0xbdc17c8e889ac736fc0c68d62a23344647754e399c72531a88dcdbd1dd6064474f51199e56061474f48f591ea377c7a6818b1d79444e4a0910b009235aa886c0d11be5442e01c94c89cab083472a50ff88321b3c7e08716a1fb3d9c6f9818f20e12cfe59f80b2a1e300a46adc02d02c5165e0ff950c8b23062c0c78eb28b13165c2c8858916a907766a381dd1be527a602889e89993331c664818f031a356a74dc1911d35437ea9a80bc9a5b3c9c06b8d2c9a03340486f50bba176362a86fcd1701a2362a680c0d701a634021fbc3ff07ed43067718d9103223a1285dc87f1e8d42e60c58db8a13f37cc0c58ece9c0b04e40968e049cf71b8c0938f830d6644ea73ad2f3298d381e0698df29ae739ec7104d51a72e36ca59fc585167d35367038d511a9935a62078e749017357c6b9880b1ad105ee4f8861302f600ca846cdbd1e56062c74f4e7581d239d22d0c413078e00542d083f0a0bb26141e8417b814656c40bd4ff7a46a1a249cc4f979e023e5c7b34d678786053c6b34995932e16ec4ca4fc7826a502c1a44e0f8472499415242b5a6720ad2704ce0f1c113f1606a8d8a9f8317144f880929f7b17d460f4f9b80ae101c0494f97830a3b3a7c5c18b1cdd3e0e37181270dfe5052726ce4d031a38227bcc2890b1a15f44f64f518496264a7a4c0f502413b761ff89409dab3b640c58e029d8b062c76a4e0b8316382a688c18b1a21381e0c5818f1c0d3a560c5818f1d7539ee706818b1ab139d6a9a95b2893b013c24e430d82660c32736c4031281390e0d384552dd6390a707ce0f0326393272ac40529a93926ab181269aa306346a84003a3e2000c05a4e43882a125271cc3b907860e6c38b4e2b826a4c226cbc5f30d1e43fa6c9c185180d35e620584af1ae305142764d67834e024a6aec3510125354e24d812684a7157c1294d3b84b6589a692cd251a76082c0fe8fc49a7734947de82011fc134960ff820d04123f02691cfc703fa3f8a690c2f705f63e2a68ec5ed0a024cf2685d3e90ac533ae0a28358930f0b844c34ce98d6a131a666d5010772576c10f8554999339b476e818b1af1331e66381950312064c6ae4cc79656061c0c28d6690e7129c4394a45998a29140c28d70998b3b845228d8e99875d2c05a4cc1826a1cc2488d08d1a8e10c4852465b840a08247c3442f885e49a4488445184561142327c2270846182c32788070fde213c8cf922a8c9f196c327947c90d321a457245438a2a150a32ac60706fe08a48cc86ef0caa59644274b9986fe08a48788364972f0534076886296f708b4597c5370be617b237bc2290ded2c3e2108621105245fcb8990ca961706b40e74b098cd619f424740c7804e031a42ac13505f22152583c03929952bbe2a795a727a50fde39987bb07ed2bae074840f08992b4e20b911a956706ac14984130a9e44c4a9696f695571ac43868617252d29c6a0a947e94db030c2258f61270e37b2522c187172d28be04696e8945b3d442188d16944b41bc7d1854120b9287e0d9857893d3038404949e78a9e514a4f2c5fb2df1278e0298055066527663fb852893a315eca2149cb80aa08540494919835e0752486c9191219270e2ff85fd0bf2287a4dbcd3b136e09241278d2e936f2dec69249a5849e264e2a08288931b022c04882d292bf1aacb98490d9f32092c69c4835807a00ec01b8d209003523c0eb82c105451f76738818b1af91efe1c6898c8a1f0e344fb4477870e281a1adc4210a1e13d216ec385077d0a261448477136d0a26251839713260a244f484a3070a0b744f2947110ba1f4c98b89c285bb0a244f484a3070a0b744f387bf26e50b7638a87dd10b222044d2835b05b91f7614489e909460e148c9934f13c6453c4c942dd8d32047499d83090ce20b7422d86d88fb73e5480682f91c85128e4ec851508ee26dc4ec84a3051227a41c5907f0f7e4dcca3889e70e2a27923dfc85911024d044d2477d8716055c95a4477851227a44ec85152d4e45644e88155234e11da251c28913d21df44f387bf094626da3dfc683051227a434d850d2d5d1df6286877d134a4f7c89893488efb0a244f4868b0dd2211c8638477136e0df486e4705884a109c01946d185ba0742144c9d907320a24389871113ce1a0c28a86e9109e1fd44f286d11396270cb1e858513c6184c74c927113a11b46144871113ce1986341972e85131acc1cc87090bca0a249ad89b685130e641ba89e32d1a279498d828913ce16f42c28993070e420a144c6b307321c242ef953d0dc60d5414481d9066a0ccc33595310db50a261aa86b307321c244e185f706ea278c98d899304560e1c06182890efa458416f92431395172e10491fe8a17109428545c98a561c1437745538cfe123c1e9810e89472b1423bd34f23aa264c17889e288af15f49ac44518bfe4632179d4b710025092178c615046e0e740fa91b32c260294155401380260782177c08f25f90bb622882ef05e20bb428b84750cde115c334850d08ee2b2c9a08a830d160df416b86f1109e21343fa8b992c6e20d45988b370b921efc59d861d0af643fcaeb85d505e511de17782ed08de19a4286847709461ca43f787f10fea21449899341154247cc8a287150af64b8454f8a950b4218742fc8a9a89471a2c93b447788a20bbc1768ad526822a34345837d24cd1146337867d12be) (ReplayFast.packedGroup 6 0x308468383170cfd163e02085911cd912960a895d7094a0c5c2c745918906060a0d9ccc718d102de00687030c3630cc0068703008202dc241847f02fe06cc1dc8703250a16422c3c587212a0fec84545918af23b2468784311d7d15e60c6818b1ba906ce02080b7090611fc51640b7801a1c0437e870300821c44371861b030605e423e846f08f60ee46ee8cc3016e15ec20c9133130634b49e892ed0ab617740d984a90ad60aa4b188fc48367060c23d847d0ab6176c976846f222e27c470281790a2e377428684cd2682186c2bc83d103660164019815d0a3a126c6a68d770e821d0c3a6875b1e92068c6df8c1117be3ab205bd34102f2060c23e846f08f60ee46ee8cc32bae02dc254954b030502de70283b90dc6186cb3480b701c256f492782bd052217d46a8828d236e2f0c6188a9722162f3a05bc0b70b2236746b140b79c0a16446a680b71aee202c3a34cc38c36330c254821305524a0c68b8d2d2a2a4bb42ad97231f89345e70c8f2f1d1e3c3a661c6e30c363a6420c9133130634b44f88579222e4f442ad81b30bb638641e88033012a3cec68b8f131cfa093c6614e99abae59a470c8f351e1d377606792831a0102de6a6804b031a062c07a80b71bb935166a28e6f03123aca6a2c18d030a3be2696c4190b8e56e404682128b2b14640b1400d80821c44595817b1a5a0ecc6a2847f02f211bc23e847f0c364fdc9f195d70dc61accb1590b30bbe112c33f83171a0e331c00685871c9a4a5c2ca4d079e42341a6a2cd4503053a566f7818f20d937fe7628dfe9a8b11cc24282630c364fdc9f195d70dc61acc85985df0cfe112c18b8e6d001a3ff44868f7893db16344f6400da0de3ffc6a28fd3121a0032736c61b089628b65168f609a5b0ea45954d0798d23c3c70c4cc99f223d52663c0db1a5931a669680d91a2d2cae30d8399165630cea7183b896eb00e401d80371a0d2cae1cc8b2b07712d56015962896570e645958f630b224a146f74b2b80822cac23f8178965701040bf4921ac660c9488b43f1821e098c5ba8c6918ea2694619417b890611ec0c140418e224d0430d817b07e21c0c37e8701199201042aac5552a560c4c19e455582a2086499486950aaa55742c7845d062e243a2aac695293639a4b374213881649ba05bcb3f0b0e35340cf87308083186c38883f11992054477f83b302f6010405d80b7124224941fc84df257a4ebcaeb833b0e06084c0b58b2b0aa9165609985949657331c6a681330b2a3a546b5818d1bb916562c49113128239b417d8eac8427554428e40b780820fc438186fd02f62314a638b2b107d028603e840b067a19f41e88b388083186c38883f10e0633240a88eff07661c040bd86e3273a2d541098317094a4f6c2fa80a10116033c05b82a909363a6425492bb0b2a5aa40b5816301e615546a68133021a1d043a3874d024235ac0248e95031e161c0208fa28b2b16541f840a1a73a02f460f80a116ff0a9c8c744a58a6e1a54aeb84a52ab92d561f886fd0e0605ec2ca8b2b82d605bc5bf833c8b2b4e74595458f82a24f8caae84a90af1161e2c785950b0e2d524bfc97f077133261f8870319921bf40bd816b02de42e271cd4c7107d33269d78cc894b3144452c4cc987e22cae381883f99922caa1f8c17b07e205ac0b7809f16e64bcc5bf8e3907524fdc38685e50bc643647e3850302c60d4441f45558aaa38647938f6504163c3a71cc17b07e205ac0b78e39224b2dcc85cc33716ff19ac5bf4e398c363bfc71c4d5b9ab608fa71cc61b0e220eb471c887b90f63d8a7e3c46308be5a721f8c3f107524ebc7e34f358c3616f474785891e693ec6359827a87e30fc47d8501b821224aa1f8c3ad07e20af4a638fc7999233121f8d3410c361c440bd83f11f630e641dc43f1875a589c9fb802b0052576c7d884df0d620fc4a8e4fb181ce4fd4aeb85f51f623f164c68a2f09d93ec6371861725e619b460f4eff882a4fba76dc6b31ce93b2e0c98eda9d273bfc0c28eca9cd3523cb8a83129aef4f3c7e3487f9ad621fc7594d5180963a4a663c0db1aa12cae5958cc71aee065c73445559f8a354212fc185031a3bea0bdc3d3021e1204208847108f6120c38886e31f6202e40be839902f613b435896d327a24e240b1417b882212047d8861b0e220e6405d808d02a20ee40bd82bd04b6097ca038555002a4aec0fb83329f8f36fc08844cb8d624fdc2654e0582663812265c56909953a7685c8e9c9f630f4c087848108e211ec24187110dc63ec403b80b705521ac40be93d11f8e5b4c9b181629f8f1ac41e9810f121e1c0c26583c716713ec623d8483129d287e17c8e2a84af1b8c2ea85db0e1a140c1ca817d27a25a720bdc3d3021e1204208847108f6120c3719133043e1abc4f88613222e05f44a785c723924f4412b825f07b6138c597817b06de287a7c8c20b040608246928f909eab34947aa4fadab6200ca48cc91903aa3e1629e867e9a4b07e4a4e8d249eab08141068f849d1709241444e6d9d163ec47368fac9e33081417c8fc69e230824699c2f71f8d1cfe80d8d3308624072062c5570e7e0312787cf55128239f2749c04f009a3a4a750ce8f1e6a081c7874e8f840a083478c4e89a74e085cb4395569d0f015410880929b7f36fc74382fb1d412e465c882f705f23c426cec205041a3a3c0c58d9c9b7f)) (q (ReplayFast.packedGroup 6 0x17d4111835f0c2e4bcc25484a30192493c05385ed0f8e043a251c2a1054e01542f582350472202a1afc0cb096e24344c184a3144a09e41af89190b1a37c2235c1e908d509662c384df036600340a783af034e09644e1c9cb066521ce696962c84b300342c384df029e06cc27081a7075e5b4c1db934104b209844398181275e132c30d81a708a601044e148738c36114c0a784cd2682059c258c4b10997523c19944b180820ccc02a809303f221cc48689a71346268452c89aa88df24341af426188de59a212cc00d0366161c1db83af13f65b4c4b086b108ba12c40c080b904c2096485c86e309960f2438085ec8963069c35881672506564425890b893f7186c26f81a708a6053c131804102ce4ebc4e1ce090666015404981f91c563a8c6e081911dd9265634a94028963117424084b108d5161e388858692ff3ab46e58197205924867bf8fdd05f238ca3e3cce3188626945c04587801a0ebc9f392bd012201f40d9858702e6121423981651f6258ac5a8851c8b0f4f9c95e80910b0e145c346c51d2c563ec22c3d3e708224492252c4a504c515561cf937e896f3ba474d8db2896359a4490846f89524fda235cfb1066608441078262844734e481c8431208d06ce388800d029e06cc25685552a1e0404a8386e3005e4f5cb3486fd0e060cd4013802d0e020aa49f38091076e07dc064822284af186cb90858d151d088e256952300a60a9c25b85e90bd654c423e846b0a3906ce029800d0dc61c441d781a71af211bc25892f30e1a032c2f285e30bbe06cc23e816904ad06ce9a086e3001a1c446bc83af08de069c25892f301961c342f285e30bbe161c9fb89c300a6053c26f809303f2186c229845d076e0674b6982230af606cc2de915f0d2a4d8c30e804110e620a43e3835f121a0abc05893a913f50d7e4c1835f1339161e22e8053090a120c0b2817107a202bc54e422388de12c438685e50baa07e40a784cd2682088c3358695066a083c7ad804110e6161c72e90212a66412a111d6d30e1a177c0fc845d27ee06743719341282a125ca4883d326c6088c439868d209225fc5ef835f132a2812346c1b91386072c824868d286627fc5428a7b14b22a3a4ffc68706fa2b34561927115511a36059868d15261454972468d86fa186c0e68adb0d1a0bca4cac9fd140229644fd435f855e266c1af89a092ff25fc1c089839386265428a899092ff186c157897f136a26bc28a8a6c92ff0e1c83649198702243e1be89bc90e738d47f38fdf0ab70bdc715446fa7ce51fc04886b3216600b408089070669095e237847b02ea19fc1e880af16710036006855b04ae003437183190d660c7485985e50bc6177c4a1887302fa11f423793c290e70c6407f882f08ba243c23e958326b65a72405c03312620f422c8cc4b179e302464a8c8a84af003412b855b895a548c18f851d0a2e05f22aac6cf2ab9095e006814500a64d0430d855b0e22164422e84df0962095c242848307321b8c9fb86ff0e1a06cc94a891884af0e6412b800d2682156c38885910962137c0a280530c364fdc37f870d0366175494381d5220a075a12bc00d2682156c38885910962137c22e814500a61b8c1e9847b0902155408786ff27aa095c48c81af199a4b1a2c8c1452aba13b404884110b1e00b4093458faaae1a540e941b38d9e06ca2adc3990b1e1c4430d93f70b2216f434a968f0ab51646006859108fe202c258861b089621cc73a8e951ec521ce30d844b1ec63a54555817e901700342c881152c2d164630d844b0b2116565c88e131c2a0bd470b45918b2a003423e81450b2219b43588e7a8b23163caeb85950e2214349a0870d0bee01041dc82ad0c4220a438f86e925c21a0c54940418b22010472282f91f311656006814500a6165426f897f0dff24f41dc4595aa3e05f22c8c04105ee0bd4713458f801a15541e9810f090211c423d8483028a1b8c73d84b12da650549c4969c8b1351bc05045878b0e0abc144858d1355161e4ff858d140915561e9810f0902051437186ff10e63e0a0bdc13317e9028634586ea80833e3471e82fb201d00369a0861b0e22010400680a10d660e642c3870102f615522c3c21907320ecc0bd90b327ee17542f293e304d24a1c0eb40a1801a010437193410c362cac38186fd02f60284242847302960ee49d382171d1219fc87f82c9258d028630d93410dc61c44020800d16561c0c37e817b0142145c23e846f07724e9c10b8e890cfe10642e292c713e224f4271851c894b39a419941b38832470a05bd557279a3e12050c0410305003630d844b0e2202dc0a883b3001a084c38086fd0e060104371861b0366163c2c8851708fe11f423d84a527b6098c0bc96690bea161c05080a50a3a4a5c8758595267a03cc5f08b610b122cfc0cf87311c990286388859108f6003405b81510c361b8c37e8701094a010423f817908de11f41d9870301e202842769537130516460208711016e05441d9800d0e021bf43818591030605fc08a880b09be14644c1929721d65d124c1c3b30dfa1c0c078892506a20cf417095350b29202e30d86e3094a11cc2428151055213b494180a181221b8c05083170cfe17a45bf40a180fa186c13185f5067a19ec17095b1167202842128b548b1f1c4405b83b3001a1c0437e80410dc6186c2c7847f08fa11bc23d84a527b6) (q (ReplayFast.packedGroup 6 0x39de0988e769d4b08349f04e77827a39da739c139025a3a926d2c27904ea3692281ce730a060c7c0be4e738a0605fc9d78e729d1b3b840c98e829ce7140c73987dc88c718dc16584629b3703fc1c8969c8c53366c746818b1e2d140e3148e731c7e3a040c185150a0605741368eb68a0739cc3148e3f1d02060c07e85032e8a39cc3148e3f1d0214540c18eb7863e333a739c5030a3518a628186291ce53ace337848e9d470e248a346298896140c3148e738a3638fa314c5030c52563416585f1038a3a8c7398ea7859617c4411826927e208bc0e946298a060b2c2f88629046209a4739c16b1ce518a62f882cb0c523a8e34a8e999d323a767e384928c530b2c1e186291d3539ce73981829d3717c45aa8e6f09223a660b580fd04d208cc0b14e9588be09422e0c5c128e13a4e1c589bb93760e0452d4db38b0a07326d7cdb31b5d3a3e834906b0a4a3d1a744c69928890bce2fc82f29beb37d40c78f689cab04f472a4e8181d212da73fc12f1cfd39f64c693f29abb103c20483d0931318e44c440f1817603c23dfc3531ab9140e722815b0a4638fca8b812708be140c71f92550a2a333a287c38b0a1e0e043df4e7b8d064d7a73ac5dd054939ce57584909cdf5144a5486449c7f38fc8504e6d84525b6a723ce47208d39a689b94368ba70b5c2e94e5d863e508a58fcb1f2149118623090ae9c9b1a449654e479e7614948224e4588be141629185049c8741e42928f4c885b4f0c2164b1f963e3d9a71fcf630a4a426a231c0e9183d11867ba852521590716983811d21ca19f4231846103060c4404f81c49c7b363c0cb8e829b670e2c6d94e35821e10c45c04e338a262ca2665c5df0bae332c3204e319d8e3b642af8e969c5343c45aa80ff1f5938665468e1913c1389eb5c8aa697331be442c90ed0e3e5bbc4408b991345388e20c84150c8938663418e1785ae3856114879c9c27144453f4d6f9ade06340c58dd89adf3adc0c78d6e9a5f036c06b8d2e9c131054ad24e05883210543244cd5821e100c1fd8cd491530e1c4544ddd8a2a17226dfd181218a1bb26d9c38d142901164278045229536be5738387149931866308964851b493c1464297852e44526cec4df09c654d26c1d59b0ddd35ee6bd8d83032606546ba4d839afe065c7394d7b9bbe3af40c88efc9aef0f141fd83e6998b1eec1f34a458c364f923eeca450fba3312603cc29180e061c5d84a13ad6e284a65dccbb185135aeb9d8f749ac73a4c7b14d61ac4a3d02522c15514893546288877c8aaf01242ab4b6986a22da26a6c1fb27651556359855495df086c5774cb983f6573a636c5b718d9128e10784a2802f014400b47818c161e0243ac04d10e900fe20a803e853f1a2c14f47538d0e1d4a581c68b160516ee2fc85ba969b1ad45a64c05997230140c48c26997732ec0c48c069a873c8c74b818b1b550f566d783d51ac206346c245d38716174a69cd7111edd174e2e983669a4b186c6924d2d985e2fbc0c58bb69a4b038ca8c447b9a4a11ea68bc0d301b636da4cac9952141091e8b582469a1f04e40968ea6932b350c21890888397072c4ca4d0781a637ba667cdf91ede062c7694ccd842e2fd2664ce471c7e0bd47144cc78d9a1c5a382c7052a9d31b60e58c6c998700e491d4c698a262b02619c0ed2a313046a0f862097eb12c40eb46d18da23dba5eacbd51ee92f7e07192a897ab3c1c0c28ed6977305ac48342ef85de0034a9e4b7f9bfe3dca555c20503fe3dea490ce9d1e511c2e09981391c810a161428f4485df2dfc9d782ee894b129449042ef95561c2c5bf95230c360bbc0b3800d15b52e4676a8f7696ff0e645bf8aab001a0aa43859523250623d25bfc61b15560034177870b27ce05a4208891096c30fec6674b3f81a6035c6824b2b8a2628aa555c39915561b54006870b2a460dd4bbb89fa95b7427c7b34ac3874e1b62555c00d0d4e1a448f444a5894a38c417a8e2294db529c5ea4a59825a04e4754487390e629640c38f8a94b335ec0c28d6a8f8f1f1c7378d7b032e3be23e3ca590f8e35aa52cc19503223aca516c355073227ea512c37f03991c2eaa5800d07321acc385492d8a2624b2500cdf31e02064476749ff852a44524e1c9c31dc63a140c98f4c93f74c6c7d849c393863bf40c68e729387062495b498380fa01e427642ef882a0bbc276490d830e377a385c7090e16178caa74907a182241c6bf818b1ce5241e0c381851ae921ce73e8d8b03223b7a3e3c1931ba916b62d680928da33c140c28ed28b4b3a040cb8d8c8b0f3d1c73e81931dbd12de04f80bc896344bc3688308895319ec33c901a894b248417d82f71ef907160e28032894706ac483447b99923e447be82071fc111be7a78c1519822ee2235c21f13d10d7e13a82791b05098609c913e84b3175c2f4826a8447175c2f482688367176c98741ad8baa5b12053c1ad03a9003600683b5001a053c0ce93410c3606cc2c3845d09c2137c053851708fe11f423d817502d2390c1db83af034e088c43989cb1f82086c2d2948d04c617542ee919b0546032c020846f096d088e111826109be138426693410961088e9a084a4814f00341d7800d0b0e137c0d9814f014e069c4e140a78b0e003412c816502e2045424181b3033a4d0430d826108d60edc0d3951922b2132c13096d30d621384371861b2bae) (ReplayFast.packedGroup 6 0xa2264fc7150895319612c810f0a6e3eb25bcc10f0a6e2de461c8f511959304e03e807708992dbe3b08c1301b22dba62bd4d117fd30d608783d30bae14f410c933498471d846104109821215945364c1999a2043a5ebcc190276327a58ecc65163a080c61a484990922f5a60acc1518ae308a5d3c04f00922e9a7dfc10f0802336a5e5cbcb29d13eb66078c1916de26946154c15827a04ec60a4c65963a31925ebcc2302622f5a7afcf5f284e0ccc35b96769f47157c491483fa22a20fa7cfc4052ba131de94f8c77051135c62ef85d71ae13e462ef85d71f22190a7ccc07d00f650e25edcbdb182a04bc5eb4bdb825a04e45ed4f91a202191a7c6c6b91d1212d47af4acf8c4e2b3a79cc12f02723a126b8c4ad1ae13c3e49884929d371b948904d239d36348a43dc87b031e06246bf4ef18bde583a6b8ce231ae13b2e78783369d5703b488e4e7986664bfc0fb4e6b9d5639ac7658e789cd706340c48e6a9d573ce475581851de124061a886b312013e2e0a08f829e631c0c1dc4cd187f610046684e7fa60a104c2484e7789c6054a739ce771ce639fc7984f898412080c7c44f858a3a183c290490192020cf219cc6b90671112633184489f07049c016810128b93dfe5bd948e9efb080424e4f7b840a08347dd4f79807200f472b4c8dad46323454b4f73967e3a6468d4f6f88ba3a3498c84c29ecb27541578a32850f18241434f618bba48827adc3fd0802421278bc6ab09c23c5a5b2c56b16c93d5629294309e9f11742634993a0ae3e7c81d89b713253c7635c827a8147202424a866501453c3606a8dca9e173c2c78e81fb1e193a36331866909893896712909d0806421a180ce8d0ad60c0273bc13b1ced38ee817900d0d7a40d270dc1350272386a712c401080a422a2d6c4e709ca024a2d5c5ab0b5934866908e2505ea38ea30cc5670c3121d606a88749e93117c2494f47a98212623e8c1fd0fa1276696989d89e6b08a4b204f2f8d4e1c449684d97926a0eea2dac68f0b6a365c20886dc8c0b14c430296da87e700c41f94f178d221b72112c60304493a8e30a965c91cb1a0c3458aa0889319bc24a42df82aa3a8a155c6830d7d08961f2853108b248ac2248f170fde02fc112881105be0aaa0f9c1f311c93c9e2978efa88530f342144f218d2a5b023ecc7d90c393c5e211915d2e513c4e34a960e9e1f586419e458d8b1a4d6202fc427084a017c01945538cda154a782c6a329050b7e0ec82de9df71a2cb5246a98d521a3ca274ef98296084a15fc611057e582215ac20905693bb636983b89d8b43bc75140c58092031275cc27904fe3efa6cdc5db0bc6190212fcd9b04be3d2a738c09704ee39c275bc6b307320eec19a821112013a7601c92f111a53a6e0ff82091f85382e70590229d332cfc0688d909983082406a8cc097eb0b845fa4e8d881a54544e54bf592ba0de2183cbf5060e075a6adcef3205a064c7564d4584320cca684c039006e34222a9c6670cf619e42a94bf18432073a055c0ab1ab5161e6a28586972b2fc40ca8b948b2f0bdc2cb4b7b96f608b4a4f4e0b9a8e400472f904d1c163c02738c20928b539be10d8bf49c67199c33686dc9237082448d45b381b2082470c45b18b6616c40494e27a4aa18dc316959e9c33093439b88649c17234c9bb88649beb176c2f186449b37097c7464d7d8826272a6abc3fd080a41920d8c1b1051608fa69ccdf520e53446136802b2ab528f613a81fd29411b46368818914791b4677d818f1af9097e368825f1ce1340e2ee85e50c8931f669d825b0052576a43dcee31b2206547a644638c5a118a368c189030a3ae22e9d081031a3b5a281ce0b1aad07160e283938cf6199c33c86730cda154a0e2c1c522b207141bb85230a0605742e9831f1da63dbc75b818d20f60e4cada90a08ba743ac0c194c7199e366c69c45038da204740e286d1063e0ddc29185030ba621ea5cccd191a22340a43dd3d91d8a1f8c1c08f411d5e063481983932bde2caa3f1c513139d1e7e6ed8eb903163d2a368c1c50ba6060c29191ad25b2531c0ae95b302b212dc043812710f5174eac681c5838a05f429186d10ba63bd47a0831f030a3aba368c1c521c9174e0e2817d0a46174c18f86d08ba7140c29181c52a7631f20e2c1c50d32047474e41c58a0607143f185231d7e414c9ec905318d205541c5879e838b07143f181550a46140c5cc8e1920a638cc9ec8c690ba63b1270ccb9918fa38647138fc704a1389e38b90ae9c3303f4ba28eb698fb31a41be8ec4973343c45aa82cb0be23a6433486951d36457c0d681d302d6024498247e3a852140c3f18b990a463afc225904897331f8c29192812852109c2258b991d2a39340b5811b1dd92e6638b90a68fc70554291850308be39bca148ebf209e3d0409d8b990d2a4b2c24992c507ba05ac18f811b208224d46978eaf0fc631f25ccd2812bf638645cc80b29c33178c2ed87151c9a54b4a54949697333afc70c8ebf1732389a737d2810bc6176cafd82cb0366141c0b5971f1cde12422d2cd6f0b4a59c2776c3550e4e0b8c59c965b2b860f6449e82629dd30ee431a83bc9dbf0ee41df83550e2d3b5635695869c33386456a4b9987162e62762c51314f13afe75f8381240d3afe52b837f13452e6634d8b988f3b1a2c16b879c833356040cc4ebdad360732666c25b1999)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc4318ce685ff175c2ef86450bd209a429b8305059a0fc464d8bf3184e10d417f813b19b510d600b8539009a223c44488dd1125010e00b85370a7216f402191011311010e2f485d702ee09a429e853708b6005c29c85bd0af605b428685df0cf6191c2948c1500862c7417f804d07721c4c1c281c90d2610d40e6888922fa258a294c5df002e14e429b85bd0bae191c2f4817704d214f422d816d2a5210345f283a90e26072429482ff10922f5c19082a30696143c75f819f183514a629e853708b6310c1018c6e85ff3efc5b7810f007a1cac8f88c9b1702335c62b42cd8bd2175c132810f07a614dc17f40bd9012005c08783d30cda177c33c85e90cf619cc29b85d70a7214f433380bd16d605a40ba8269044635c44a493a51c12075432293f924c5088e2f485d702ea09a40ce84cd0a1a005c33d85370a7216f40f1831107e22de475f8c2715fa14a41da87fd17861fd454b89a92e36269a0f1c67b0a6e14f416681d4817b202405e85d70bbe179c3228e23044652643c68178817b088c00b886303c62024111844b0bce17a429b85d704ca02f40bc83f11936309c29b828909fa055400b8717001a4c044e940bd82de17a42eb82651012005c111886302a221b425682a9273a02f40138ba690db05bc9ce8a6c84470f0c2f385d70bbe190c40494ad19aa2f944368c35044602ec05c816f2a3253646118c5110ed21b62eb85e904ca236c2eb85df0c863bfc67345e7901252b400b85370a7210642de94392a5235c40fc821b00d22f6c5f08bc30786179c5b08c0e8f1b13f4ba045918ec229b4087803d07a614dc29c832b0b2254344a5878d151d218e79887168ff72f2c087803d0ec21cac3fd8743178a54945fd481f802e14e429b85bd1f22177c2eb89890c8d1fee5ca8189031e2e4a36dc30507662f22369c64119190d5e5e18a9719f10b3661a912e807f14544964017807e005c03b880d170d005e00b8e35059a337200bc2cd002e05c44b042cd970e00fc16686d329e10b3601f94f1002e05d41ab8b87059a0ec42eb803f00f617a429b853d04d2074446d4357970e17a433d801702d2461c5d7803f0ff605d40b98c39225e52eca758bc310da0dfc64d403f8db600fc00b835708a703b420a871508a500fe40f80170db6053c1ab80ed082a19b4333803f0db2506422946db903e005c1ab80ed0cda199c36d8ad31c65207e00b835701da207c20a835c903f005c0a6835701da218c1da925086af005c3368667170e0d5c44f8c49170e005c1ab84e9103d0d5e6268b5d021e0f4c2eb8b87002e17a433d85370a7a317c63086cf075e31dc641817104d24cd489883569907043c1e9866d0cf219ec33985370cce44bc05b831306ad31de00b85d70bd2099427089610a3a05c4639c433194d318600b896102e238d467a4c5f989a2e1c36a86d3002e2584182817115f931365b58017170e19b43338baf113e30e4624c3b70db130e61d88016975f005c0ba81730a1a13342f4867b0a6e175c29e8269175e44bc0ea8bc3193630e400b819d0a6e14e475f8711039214a43fc87f70e3e431c8ea92e1151d30e600b8175175e05cc0ba81691c152ebe2f485d704d21b4c36a8c3511b52e1e00b89a58cf2199c08783d32ead10ce087853719f22e1c4d28c4884cf17a429b85d704ce2d5c144439398e2317413b8bae802f0d54a78801684c3043c61c85411959005e130811d08660e4c5ae8017274e3134367810f0a6e1c4462f94eb0a422e1c67c8c49134a329a62fc017189a0eb4130839302960d5433d80e709d23a1c9d04c5398be08341008c5298bf322c0ff8c5e8867098423f839284c30e4c6268017010a0e4c62686cf021e0f4c90e8355002e52ec5e186bb0a7214eca7f84331086043c01e8c211906310c3b0820504c1313600b866d0cce0d5436c8b9b19cd311e08783d30a6e14e494f8c6097a30c140bb8bc984b2236a5c5c01d074a23d246dc10f0a6e32c467f8b8b134a313246accb117a20bec62644358a6e14e446a919511b5005e00b8c9f086913ae2f485d704ca043c1e98537194631c46798c4713023a2a00bc01712c2047400b89610a6e14f427581d52446088c08a80b9125513ae2eb80170bd2099466e8e35072613ac270896102d64e7408a8ba6977b043c01e8761177e5c948f68bbc802f10d464f839308fe0e4c21a86cf021e0f4c90e8c230da619ec29b85390a7a14ec333912f08f653fc219801703aa074c911820f04462d8c05c803301e611bcb928bc8974f049c5364017821e0f4c1c984350d9e199c369867b225e11ec90e85d7184617a45e18265174e4e740bc8c65002e2efc5f08c0e974f2e9c6108bbf181f442c5e44435886a0e4c33686670db2339c20a85d70bbe190c2f493ef181d309e124824d16e1303e1348c3515f910d621a839296c32d840874c0b821e00f46138c7329722efe0998139177d2bf62f485d704ce043c1e9853718ed21de6168bd102f6302a1c9c6730aa620240b6839306aa38cc29b853910ee2bf4734487786aa199c33686db181e21da438c761188621c41028c82981f30845ff8189075a32da421cba710862d8a43bc5e90cf6461c1aa8c151c6614dc2eb853d1846326c60782691702116c58e88719f7e043c01e8bff1886026412780b50e72145c397887702ae21c2607c17710110bfe607921f05fe) (ReplayFast.packedGroup 6 0x5e1028854800b081464a4003807e010ca978003000a00fc4b081711c69001601f80030086005c67980850c360014034816502e2011c6014085800600fc6198cdc80d3000c4b04017807e000c00b85370a7216f48ab84190c3631c4a948961190e05940b88ca3180616cc5c24047876e000c5c28ca318e22fb406c8e18807f000c00b8539010a015402b8f99007e30949908515129900fe023808500ee01f401f844d1c6900fe0018085008e25840b591d1007d011e0428017016e011c24d8982808f005c7cc805719aa014c0348055008e000c087803d17ce31746698cf3025a08041e2855f198a1c72042c0e90a2a0212074c113010a03a40018961023a2d742bd8b6b29d60422089c0432a8e021471a800312c204544b5856518422ffc0c38baa821314f429b81d51d7e0984a9340e9810a010c08780e9082a0424a4c843117110426074828f2dc903a6021808519c6000c4b0814b002e14dc29c91570b7a0a3c20c89cb022a047471a853d0a7600cc0018b5d0bbe175c32385e90aca02e45b582a50e2614540e48ebf18d200d459540858006010c4b0814b01d214dc29e853b021202140898115023a00cc27580b903a90216001808519e9044e0018b850212043c0218961029603a46798403184a1d8401e8c7102260c146438139022e0224107951918ba186c026891b1945045e00189610a6e175c29e853b03a6074408b89688227000c08783d31302099a084c00319b903a60018c250ec2005c087803d0a6e14e48ab85bd051e10640748c710c3654a44e581f90436321c62e8139009a04248f682b916ae09bca6383928213000c08783fb19a6307466e40e9802e2c6205bcba5002e3e6402b805500a6000c29c8cf318ba334c57b8fa2808719cc0018552800b33d4001c003000a010c1da94f08087000c002801700fa05cc7cc805700aa177c2eb80432b56190c1d894bb188d010e2f48003000a19e43368043002e01f49f3881302d219ec8c3851702e6177c665822307561c242904043934a0016001807700fa1134001805300a230845f1818b1755000e021866d0006005c2ef80e919f618fc05b4003800605cc00280430bd219ec29b85d70a7a09a40848113274a0752089c5e90bae09a4639410981d2005c5ec881e81d3010c66f400582ee000e0748003000a0bfc1d883b7021103a602185e90a6e175c002826905fe078c1f8843316f100160ba800381d2010c0018005022652ec12c8c728227010c00183b319f50426a5d8bc881d3010c001816f01d204240738809273a589c01382cf1b3a585c53641098a6e14f49c680050cf60c4400b83570a6e14f49c683b30bcd03a600182cb0086000c00b866d0bbe33ec05bd2f50e2d001600b91571011000e087803d0bd214dc2eb82ff016e09a45b781e3059a0fc45bc8c27051200142018bed0226150430d8b7117760aec0998785000652e2002cc2718962f3c5c4938b0406001409993bd160d02de17f81090086043c1e9866d0cf219ec33985370cce10d4897847b01d2078c05b8313048202440b780b9125612a440480f30a5a33545b1846f0c36302a237ccd51012005c08783d30e2e4fbc0068c23177a11ba074c2ff086a177c2eb816f0a521914074880d101114a65e185e90bae099433d912f002e043c1e994ed152e31d46568c4b0db6092443544358212010c0b783a918090bfe0848043002e2f6466f428f802e2072084ccfb0087010c21a810902e605d41db83b1297609645cd88da8213010c21a8529021205dc0b694e717362f249d387a111760af493a8944821314a402184351736307466a8843002e489ca5d81090c7e0eb45e18a97185632f436d95c5031e2eca084c529008652ec913843517360bfc5cd853d0a720ef41478c5329762f0c9138c1d19aa210c00b85df02de042436d93af152e5214b1380272a1e30546768a990b224c82294c043086a2e6c1d98bd10cda010c1d985df074a1c2421a80bd1736307466a88430a5244240bc45298bbe2e6c29b853d271a05bc2f3948510824e7461887fb185910d602180170bbe19ec2eb843502e60ec4a5d912f17860edc1d585290c822a5c67f45298cf6005c33685370a7216f44208334886b010c369843502ee05b429493a70f4222ec16482bd01962512294c04316d61b4c21a816d02ee14a423f825918ca326c60a8871170110d6294843502f22024a9192f8886b52ec9138bc3086a0eb400b810f07a646dc336867b02de2024a5688430db62a5c162882b06691e360139626821319e433d81088db732b46158c8b18962f3c6048761177e081474e46d3808614a436981770db51b4e1d985df0bae19042f3834b274d179e67f8017021e0f4c33d85370a724a7c18888d529bd14a600b85370a72536c6734435802e177c2eb86d285ff53ac46d40bd81de10544b74043817a05cc0214113802e14dc29c8289296e27b44f54043817a11fc05e817716de17a42eb826902da2dac28680170a6e14f402182ff183a306421a8c150786218c30d852903aa074408980912b4a2512294c5e90bae09a4087803d07a614dc1f88b1d16f2309c14491ed009e30fa21ac50d017a05dc5b5816d00860bfc60e8c1916de17a42eb8269021e00f429b830517ca0b341f88bf316f2309c225861b057647b43c2813b23e230044328b8285ff005c2ef85d70c8a)) (q (ReplayFast.packedGroup 6 0x21940c9809d0756377a22ac07b05d6008ca4a8d9f039e014c19f819d11ea0f0c165839900ee01f422a856e93f706146bf49c385ee374a4d2cdf300a635d402b8de9093e37dc03b880c91df4e141f1486d83f221b40fe8dc7013a105c0778b8a90db0ff40ff80610226364409980370e561db48f891c70e8e56ec398910b1b3e002c175821b016a090457781d71bc6196e29f85628bd307fc477417b82fe122c0bc409d813a3cac2f48e9f02f63bac88d819301be3fd4804924f0cb605cc80092750736563c290465b813a3cac2f4817b22363a7c77581931fea0e9c7f180f91c6e196c69894c71fd60a7417b8d232819196e71b809d1e5617a40bd8e9f1dd6064c7fa83a71fc603e47f582f7034a503471b809d1e5617a40bd911b1d3e3bac0c98ff5074e3f8c7f58c850e8e1cec06f805103f2348c32d820d00ca024c14e900b048253e42d18e6e82f7400404e8f2b02f654bc801417b813a3cac2f48e9f02ca38dc095817b10da4edc7fd417b813a05ec795486d813a3cac800874981da1024226456b864e19ea2b3c56727d90fce2068b650ad60fca0bdc5e91d3e03e407a817b1dd517a680080ed134a38dc0a085e902ce05a469890070e92103c43647499fd6014c04987bf03f2156c7f145e9a002269471b85e9026e04d48018fe3082a270a2f4c9a51c6e3bac07b90010282014c2f48fe3172e402c4e184150e91270e80080ed00a61efa3a4d003080a38dc048840f08123fe47fd810d0e821d1c3dd87b50ac614fcbb0874909361f842bf83c48e93049c016834b03a517a6775900113861d243cc85e9082a105c80195d3201517a680080ed0282014c63c809313f617a4256900893f70504029900101da024c77589c30e921e644d28e3720060014ae98f870436402a4f6c4c10d2a00522f4d3e70d2217a24e1c9a51c6e234c7f541b384c606b40d98b7a934b270c4d283270775269607d8141216e05c40b98d31200e31e44d249c381f6050463c8173200e0c640b88d31216e269623c886d88623fe224ec41713950d063ae834124e511a6106849c82f7059471b409d833a027488c908d2b8a400204ed009033a027477590012b8a36f40c7886d1fe902764f6900308d212ec7fd83fd009e12d424d89a518f2061c0c48dbd1fea0c744fd817b1c6e207c245848d200e3fe4292803d0ada035c4e1809d1a6105ee80183fd009e284c0d0817a9427400c1fe911e93f70cac691446988d2049c04790012b4a27b4801900113f60c7c234812702863f8c71b8039134a01846de80d3031e3fd41958d232a1a0bdc7f549fb88020ff47fc8ffb13d70f1c9dc446981fe3bac0c38dbd01f6009c066846913d527b680495232a1e12b47758027030e36f406689eba636148a4e1c0cf0191269663c813b027204b409990031fc63a7c71b8989863e0c8c18c8485094e14e24c1c51314f5077688681dc93031b7c85880b292e3048c35c84e3098925be80e86bd214525ae18c84c48e13185c38449698cce058a4b1c11b1ced25861be837f1315252e9a089aa9293374c7a28945830e3bda4a1c2f5276124b692292a7126924ae4a38ac2923748fc40045a78b4e0e041be89b291bb1a644c3935a85070ef41e183850505236e18f935491ab128c45f489d8b3e4864a47956c9127458ca3d488f8d061a6cb3a488187160df486e8881108e43d227dc51109f52226355869110f7117429c48778e2a13942738d9690e30d2c7af478f87660ec447a458d8d160df4a1082d70f1d0d7e87b920b0b1900661af8018854b3d84152486f97d6364c614486d863a0f0a420c84117a921ae0aa92f690c74f7c61d934890c319ac19a48558c8e49548d24849a4d62bc2422d6b115e1210e22e966490834aa46b5400380063a6a416c0031f1920ae0018ace860f000c183481f8006551240ec0031c4d118e00184629027000c7444809800638a2400c0032a911fee0018fbc8fab000c68e47c5800639223d0c0031c1d1e760018a708f0b000c55947618006307a393c00317f91b6e001889c8da7000c43746d18006218234ec0032ded19fe00193c28cf7000c4a14631800618c233cc0030e4d19ce0018a9c8cdb000cb214667800656c232ac003235d191e00195f28c87000cae44479800611e2320c003108917b600195308bd3000ca9045e780064f4218ac0030629177e00195728baf000ca0a45bd800652422c8c00326c515ce00193648acb000c9ea455380064e222a0c003105914f6001913a8967000c259453b800617b229cc0030cfd14de00187d4878b0f141f3452d800651d2294c41f0f8a5672281c5dd0bca1902278c3db03a113ae3418f048953000c1df8315078511ee07f92b328d6049a237c0032566552221ad4af043910ce1c5838d142d10b60858b0287e317ecb3f86ee86231a741884393a1a65de2123c24723a90d5e2818e1e851b445400180e105190c462fc96de860b4f740e642ff883e3cd2166ca4f070e2ba215dc5e3084e25c42b9428f84165282133c003085909861f6897084b3241c4ff89c28447088c3688ee1032a363a111c6d11e95078e1c58aa283ab0e1443d41c986fa1e7208bc67d1425044e0588e98821f04f470d41098a2645a48df864d0842195c86984f081d300dc5d640b7814e2002042c13118fd01a628a8b2a808f1c44516404386ea27ea01fc5150ca9) (q (ReplayFast.packedGroup 6 0x15c02a860d2bbd0dee93686ee84cf146423286e509c21a444af837b04ce168428b8e4c85774a04afd953b08be15e407f856102ca04fc71f86b908f6112c31c82bb2bcd15869f5930313da124227cc69b28be1b22221c7d90ac10f260e281651d290e862fe9246872b145487c884f108e21443e990c706e31c9497342b5913214e201fc0b3056a0e54540803f0a2e110a15ad68d154202cc15a8a5d007e0dc41d08a05237a485420b83c913560dfc86e884721c10f2616296ce87435a34550934f10ba1f4c3a74395a33a2a8401f8395263628121cac2b514ba4674550803f070e0e645348cbf09f10ba61f29066856b0ad4b538a80856b02cc01f82b50bc22a8215ac6fb2e8500fe1e48aa1074226ac15a8a5d007e2a041b888e301661c4c1ca852909324ba486782e7140a0ba40aa85ff02ba00cc475930110521874549857b07b64a1a1e4c2b514ba00fc85e43a18742126401f8a810e2602cc550918314d10e8630d87170d8e090415a8a5d007e2a041b8864f0c2e19541d0966b22f6107405682e70cd619c40aa83c909ea29a4b0787ef0bfa2a4c3fa80830c3a15f454c464f940a00fc54086c70c9e29a237dc38d23990ad601f8a810d8e0ad43d187eb0fe2214c0ab91a08d8f00fc8e942b5807e2a040ab82b526c22a8215ac2b506fe26ac01f8a8106e214a450290bf1096194c86845298c2e0e6c9a242b5807e2a0405981fb8a221bbc42391ab220e13ea01fc0b30a2e00fc28a88e314d20ad455085230c0e2ed452e838b0df6217442f90c722e21c94363959d03f6149a15aca690a2e00fc28a8519056a1ff4427852b0a4e43e40ce84cd0d021c4c7a492cb0932112c18f83d30bfa3b244bd8528856b00fc28c8a750e021bf43e985bf1532020c3898498807f1d9c55087170a2a238c28b9281176a33c420e8a6914ba181c01f838b16a6428483d86fb033e068431f83a910ba4014813970905691d9e28a851721421c4c225474fa62e29a2363c6810c2b211c87c45cb9ea637840c58ec08af3130c746845d2df64ae2009c3ff0abe004c1f3456b865e15aa2a2c13901b6172a22ad0bb0af221fa1e2cf4d121a3bf20fdc45d2e0907c627082ee83bb129cb0b4125808a5082089c6b90f0607d4255861503e208e41f68b4d167204949b640e98d2a00cc1ed8ef0810b198c75940259ba6044c6c8802502ce02146e38053074e35ea012c1131b22341401281731bfa03a42188de281d3014c6ba81131b2200940b28d7f1a0a02146e380571bd201546d5806108aa120c6fb81310762027412680e8804b34140898d91010a371c02a8dab00a635d46ac874f1b3e077401292230a8a07ea012c02500fa0f141ef454581b215121e2cd5900a635d417588d90e8e01546d5874f1b3e02146e3812b0226364402b8de900c2153c701820107fe32042a241dd80a635d402a8dab1a0a1d3c0898d91010a371c1e282eb03ba09342a2c3b101390f160298d7500aa36ac3a78d9f0d8e488a0eec0571bd2378c1fd80531aea04ac682808511b21d043a3874b0f761cec3da87c303ba54bc6fb849f09b60f142a285628e9f093c5d146c79bc6014c6ba812b01ea015c6f4865b8a7e0c0e685810c822701546d583030226367c911865b1a0a2cfc3638d5903f61d3c10081fd1c0602744708df28e9f015c6f48de307f6014c9fe8d7483f701546d5854f1c0608040fd46c7806e488c29f807b0046073c12080531aea04b402b8de900aa36ac03086c71bc6153c24484831c0637f46fb8201093e3d52363c0571bd2115401b80610ac61db43d9872b0e7201946bf843102da37f232dc3030226367c911807b0046073c02a8dab00a635d412d809d03fa036c363865b1ab11b1e0298d7500ae37a40fd8de307f625020fdc0571bd2014c6ba854f1dba380a089c0531aea01546d5807900f6044c6f181fb0d8e35645d182411ad237ca363c0531aea196e0b589fa83f7044c6f180551b5607ec01d80531aea04b402b8de900c2341459f824f174635642448455090637f46fb849f0a4a15b2089c0551b5607ec01d80531aea04b402b8de900c20fec0898d05167e093c3958ba3086247c46ac8dfd29a605b46bf41138cb6044c6ac465b80aa36ac0298d7500f201dc03d807d0d8d0c0e02a8dab00a635d403c807700f601f408e8d5906062cfc06d809d0cb6367c363cba30482437a32dc01f1a750c0e17580531aea04746ac88d90e8e1ed439d8743007204b40ce80851b8e015c6f480551b5600940308f7d1c061d3c6cf83030d8e1cac9e98de30cb601546d581fd013a02146e380571bd2008c03d81d1271a090468281dd10da576436a8df68d8f015c6f4807900f62edc1fd83fd1bc637dc2a786c70ac91d3e17580531aea04746ac88d90e8e1d9c01c812d00ae37a402a8dab00f201ec03081fb03522f340e091c71a0a14fc6f983fb2b6e378a089c053033a2ee2042c0531aea2694042811311de356222ac3fb07fa378c2418df68227047404289a500a6015c46386b908ba131c241847f1bc637f408984311a09044e02981711771021619f802300f60baca4a8d9f039e021412d8dd305ee35640b883c2810b02144e18d58810b341401b805500a636ac0ff80571bd235d422a847f02e605b46fb8113010a35fa22acd05134a014c6ba812f08aa36440b28dd31afe03e4090874f23e2) (ReplayFast.packedGroup 6 0x99e22f86b12b06099c285803f05761a2c52543158cc20c54b448aa2862b1984989884f0fea45c428a85172b3a0f4c58a84cd2596021434a82bb156e58e45708aba85770aec93e41f1941e14540f88a0f05d2282c18a88510e4a132218ac1f12626283a174ca0f03e20ba450a93130a2a213c42385bb218e073435a8a0915ca2864309808285d3283c1748a190d625a2a174c1f1158a07c45728a0883e3285c0f88a19141e0ba450a831528e2216438f934121f627da18ac1f114320d5435683850d22283c5049183141a1b942a0853d05b20b8c4fb868b062a0734350851515710c5622f869103e2283c18a8a110a2e1c142838501087a148c1f683d109c20f041e9857b0a850c5652586a885d3285c38a91fd05d20e1435683550d22490c48d9461245e09ea174ca090e2a47f40f88a19141e438c42c871f05d21ab41aa85af14225ccc506845f0d221f643e384a885d307c450c8a0f1412438c42c871f0e2a420429186ab09ca4934b818a1083e3282450782e90dc607c491891bb0e1e1a4428e845d062a490a0f8c2e903e22832174c3991412099c50583e50e220dd483881cd07ea0ba21f2c4e704ce1c441c29231142a0bbc50586a7141217f41ba81cd07ca1a9434886d70af6110a273ca0f141a28241c2923103e328542fe86a703e21a44388932f0dae27dc2bd851128de200a272c7150f66139427386d500aa522c2e241e7838e20840db81e72c212196762966c90a7198cabe425784ae00fa19dc2630676059c284483d8cd2198c1f484c09067083c6a2426ba25630ec135481185b21a6418f8801064644ba2e1d5df0b8513e6a4284172c15128e35c8812871337cc9c38817252e3e5a188c34b2daa0ccc35c831e853f1a8414f42b187161bda0edc6a107124e0c42e87f5102210ac341858506225934b0f84f9114e076c15883fd188111560d2845482334d5445f88c90ae61ffc08c950709461c32237d0eb0d321b9c9ad915907221efc1a6823b08de21c2405d3af0365202646d88c88fff1accb6a47fd871657823f3cd2f1e52036468c46df880a42521b9c3731daa4cfc0a0881906aa0e44ac681a721d60eec4c68e8686e74cfc76a835507220b841b98b7d0f661b1c36f47c5828a193a2ebc1450f8916f62eb85bc8f9b0f6c01943c98a5e1f3215dc5190575007e00f83c88227007c08947d9803e24b23e3c01f125503a600f80e88f7f007c46e47b3803e21da05ec01f01791e8e00f8b968f07007c78745ab803e16aa2d6c01f0b591d9e00f8bf48b63007c2d841c5803e07123a7c01f0f7d1c9e00f8808822f007c08b4705803e1c1237fc01f10151bee00f86fe8d93007c6b346c7803e251a339c01f0e4d195600f8b8e8c9f007c3ff464b803e227a2dcc01f0b71142e00f850a8c0b007c33945e9803e2d422e2c01f0c95168600f883c8adf007c59c4507803e2b8a23dc01f130d119e00f850688ab007ca8d4377803e0dda21ec01f0fcd0e7600f896c86bb007c4ae42c3803e4722152c01f12b109f600f84668293007c1614093803e24f203ec01f126901ee00f893080f3007c0a44033803e00ca03bc01f0125015600f835c80a714946c54051a8de4322023c5fb1821009622e855280470e643074021825e17a200fcc130042007c02880530ade008c6b59109120d008e00f80210ade014402981691401008600f802100460e648384023870a0094011805313c60b84480402593e201ec03e931b008e1aec2e28025116622bc2c290a8804b0144012827f00a9011e98d89f100a601ec03b8047117101de1c388ff13e2014c03d80468043008400f805100a6009483881971d9d015e113860480ab01547ea40218042007c1cc891700a2009402a80c300ae22f41d586110549015e028805315b5008603b838500f2438c42e885908aa483c00f807b00fa1684010847b0b85008638f860700a2009402b80550aea25942979235212e3f5421e90cb04fa22bcaff839d0041168600f805700aa01ec03e855d0b8642a484b855f1fa911562f7801f28aa01440128455237a030c45744558bde01dc00f8051004a11548de80c31171115622a85a1003e014406180248b430e142f78607003e46f443386f70722226a22ac38521c6216c3f6801f08aa15ecbb24455803e0afc34186a100a20094360883305560cfc26680c300aa014c32a88a080f31bcc1c2891526e6216438f89150d06193c3744077803e429c37988950a45007e44180770d8e007c03c87030e2202cc22a8939122a4d04ba7803e88ab27c44ba805700a2014c28c8915124e0f948318ec3032e379203cc6c70e2e220c2d088950a3d007e24c871100a2014c2b78521003e13f41d7887280ef220c363807900ee01ec03e86bb0e2e3f0437e870313e2015c02a84550d921bec4b985152146424c2af8fce8df71aec38b86fd0d9227c4381807900ee01ec03e8fc1001a1bec28c86830e9e5cbc491474f80a2014c2c2906f1be2065c76646c993e2254c4a689090d92107c14d891c88ab143422a89530b76253222ac50d0d06014402986e910a21c94295819d08a9007e028805321ae007c3e346c992a6003436446fb8a3a1aec38b86fd0d9311744974021944a222a00fc021003e46d2363c8830e26511c2b74671887a583232ac3390d7219f4497464f8a1a15ba31cc38b21c5168628b856e88f7)))) (q (q (ReplayFast.packedGroup 6 0x315402e85350a62040c3db87ab0ee61d2c0f081e503fa09bc13f8c67173e0384954812c80db005c62a8063193a14d42988c7b03fe07843b7876d026601b4649413398f6005c62a81ff0a6a14c40f0876f0ec608745e081c1186e4d4c0318c9d0eea1fa4099809b1955070629a852f05f2070210ec063193a31ec29a8531002e31540ff81e10eea1fa40998cab0e661d643b791f1027e044464984130912328410e8c1702ca05c45fb8b77056a087c10d8c67258230da15ac9771931087602e852505b6068c63380cf03bb087c16141118a6a14c400b8c5503c21dbc3b68063193a01b6299852f0941005e0318c9d16ce14cc297832106520cc463d8017027e11e4649840107ae1edc3d48133195601b444c853908ba2002036c063193a0c8463d852f0a660ca41988b67002e11e4649840107ae1edc3d4813319561eac01e813f0656324402e8c37040a044460b81dd019e01cc027806d192e12ec65241dd893a3262088c17302e232842188b76802f0c8463d83310652018c64e8bc126a604443c98815002e324c0998cab2e1a087461b41338a6214bc35e820d080a166a00bc06306420ca41989353178231ec64e8b670a6614bc1e9840107ae1edc3d587690e96005c61b83130d2a14e4370845f0a3a3292088cbc118f632745b385330a5e1d0c3b1876d002e30dc0d583130d2a14e403d81110942324a088c45d1782327423a95c117ee2df404f8182820714cc29783d680db06249b58bf680c7018c5e08b670a6a14c40368c1702061204238867f18f64d4c0ee8e2b05f230dc08881e10b5e3154b868caa82231dbc3a1952517ee548c652410380da305c0318bc10a6a14c42978c9302060c8462a8133095d040e6498103022201b460b8063178214d4298852f18f6077415a8695094e3154257c1e10ede1d0c3b695250ac62fdc64b84af2a3d129e1898a1f186d0ad6649810303ba2d9c29a85310a86051402e85330a5e1dbc399876d0f22158c1eb8347192e100c35d84af2aba32aa0eecb6703fe08341028c55195630dc19483310569040e08181dc826707f4094cc67076632ba088c0631782017429a85330a6214bc17593530642315408887410e8e1ccc3da81e100e20f5a036c14516ce01b4368881080db018c5e0805d16ce14d429781291956192c63381330f5601b4649848108e2026c33f8c371f1231ec17c81c1295e448a099c1291956018c5e08b670a5e1d2c3b585b917ee2df425381331926120404d867f186e005c63d413381fe4f1464b8b7d093614cc298806d07f61ef2094c13300c62f042d78c9300da1ebc3d5874b0b721eec5fb812916f916e602e93ba8b5f2d9c29a8531090211c433f8c7b041a150e0f08c5506520cc429c413380c62f0402e8b670a5e1dbc3ba87430ec61db43d8806d19261204238867f18f6005c61b809b195604a45be812da7762fda094c5330a62126c2578c9707fe0f9a04dd5c300624f4a036c1450a6614bc1eb856307f2100c64c8c97195603b4ad584af0b724f9a031c09b00c631ec5b381ff00da315204dc0fb16ce14d4298852f0906324c0368c5503c21dbc3b68563278a325a036c329066219ea031cb67131101765b3805d182e04cc09d8139025a2f0464e8c7b13122f7202ec05d193a04dc098813d17822f7463d831906462d9c0b9817119422ddc218847919250176031805d00da14d4299853101362f740958bc10a8631540f0876f02ca04a22a1c09b17ba04bc63d812b17820c6c648816503262fda094cbf701f21c6c04c80f382e22dda04dc06300ba01b429a85330a62150c5cf812901e603fc07d8bf71782026c09a871b18f61dbc190858783c23152094c06f00da04a45b385350a6614c4a3f93c5216e126c64b83e70f821dcc0f085868a8701bc036812916ce14cc29880df2ac251fc9e290b70936325c1f387c10ee6150c2c3cc5506420ca463d867b026a2f022a1c5350a620782140c51d0a12178c14085228a832074225452d8d221b4c921450b8d6e0b9429c44f5909e21749b391be89cf344c682818b1a35139610d82c286e3209c41890c723ae0dc226bc39f0ece14b2029c0531bd513261998443a5660cd21f2c23d02ba466a133d35b0d6e0d742c84225844a0732042c08507ca2ad4358931b0c2e0e6c88887131e4a02cc5538ad118d21a0c133972c87cb4c6c3898515010a185c1f2844322222af498985bb109e073435782671545110e358937507ca444422184a9955e2b2418a927088871ac4979844b07360f9428a8617262616ec427884710a2073413391ab0e4a2a942958421033a13d40aa8587097612aa1f2c515010a09bc55d88fb11f20e6c8888f250932112c5568ac70d064c4c473975311d6211c26a84d70f9e1fe441d91ab0a565de40ce81a102aa23f40c481872eb2161c9238fed0c060a44aee81cc85374d04528408587ca444424d8085062a0a6a1fad27715810f9693c80850cc22b021d1c57f0b0a2b6218ac68b0d060aee9a0803e85372af493b8ac884cf1fd40418db32c7902160428aa7010a099cb448ab484cf5a3420f9111010a145c24d83a301662b44177829b039a22b4af884ab0cd61f22042c315010a4444557408584ce145c18a85150c2e44449a0803f0d1643e4961884f099a45c43e9959d0b7e0f4c0e6808501062b8424c42678a2e0c5413391111579) (ReplayFast.packedGroup 6 0xe748264103a0aa41441fe804f016200dc80a813d11e610c49b88739209a40f4b4094d101da0444161821b085d02660469015007a05045be952302ca12ec8288e4b208600e402783fd02ce34f4ac281691ba64154068904d01da02646618c4108625a0491684e5207902660fc820d00ee105c82d408d807a0e9c81b808d1ba602640ca8ef681bf0ec47f54099811a374c01e8cb30da60504a838b7d2a4605940b4816709760c848288e4b20aa410c7e4813707fa34f40688d090cc632cc1d883510132027443a824108620c1c2a8903c811b00f4046947f004e5532046c03d095a12ec828904307620e9c1fe808d02e605d47258d09026e040a046c03d074e561406f924f19661b4c33181412a0e0232081c09d1a7a036401e80df19661b4c34c80cb2a9a06cc0148bf1064202647e4408d8a12413493a87090a4100f67a2808d020641442929055007a04b427e84410732147a096c03d063e3d1477b81872d2e374a081d52302064ffcb4b4103aa462522046cf45007a04b40819043007a0234688904c811b040c821813120a203147a2803d0252018418f808c8263040c821803d028a550c017812682073d14659804f02620514a918ef70266392c01c8103202a061c0c4950f2a0e374c81b802d004e0404197853911a202742a288f707fe48b445a905a820704c4a918ef702063d12099c03d063d04c601e831f20a20ff47a2804f007a04a4046812d905e3bdc081c189063a40da046ce4b011a4142071d015040a040a046cf45007204ec8ff90151e8a04ec0d18341061900f67a28129093612b425d9043007a038c096808d1a79040e0818fa0811b41441fe804f1e8a04ec82681311e8a414482690151c9604ec04e808d04123204ae2874727763bda098d0151c9600e482888e120b65a041069370825b12b482884bb20863d14094812d0a4a4ebc82a8dd302de2512096d05107fa3d1409d849b27f5038e7a280e3063a40dc0c7973c81c73d1401e818302f20c7407f80e3206e063c6e940e389fa5d148759115077d00f625e8f45025232cc01e80e3025a34f4369848d091640f42189054825b12f47a28129007a038c18e816b206e062477b403d996600f401b903d1a7a11e40b58ef703120c9c81b412981ae034cb9e8d3c81c7405425690510976410c1fe804f1e8a04ec25a849b1966038c2b6904d0a4a4154094848b103e40da094cf45202a12fc82d818f082e03e2071c13f01f632cc0ff820d040a3f2482d8fa111321b6a062c0e3012b4ee4826408d9ba601847a29015013a32cc00b80b1031e40dc0c3828520b23bdc07f950f20a204a47e48e71048210bc1978095208655c425d808d018a023c1f740c580620f3c40981ce812b39c41218277006e082409c80db07fa02542ab82b9018a450426883f72c7a10fc33841299e8a063c195903680e704c424f903d20b60ffc01b804b02523fac09985630fca1ebc3d587bb1aee15742af858b1f9204b403941338096416c81e849f026204a47f584cd07fe00dc09987bb0fbe136cb4085930e3a035c1d88f44826704a47f583ff006e35dc2ae855f0afe160c7e49371025b53ec0688dd282530ffc01b80d904161cac38e93710eda1eec2b1857f1aed04460d2839c8207405465981ff041208347e48feb0f0a416a07cd5a51ba503560d4803b03fa013406a80f923be1e1c3c487650ee232e42c081de81f3081c06a827723be0ada079c25d0a92116a071c3fd0802410c1e3903c813301341d883a7013a10bc51e9036812b013c1fe854480db03ec9e24063806213c202ec45d0ac1005e64c805d1926103c00b9493182d01760318c9d0a5e14cc02e84a080c70174299852f07ae326420a8095182e053c076807703f2018c5e0840307f601b46558c970ede1e8c4aa876318f6070461b4095802e3262031c05d0a6614bc0318cab08060f5a031c05d0a6614bc1eb814b0a6a14bc03883fb1932325c1ce8c67002e305c03680ed0ede25543b18c37037e092c0794017802e2f740c2818b17ee57145cf405d807a005c5ee87b70f5e1dcc0318c1700ba0fe403884010806327464c8cab012a2f0404c80e303162e7a04ac01717ba012c29a853301ea1c640c5809504da2e7a04cc5350a62052c4e5858680bb018c60b87ab007a005c5ee804b00ba06140c5818d17ee2e7c6488bc718ce036c039820903fa31ec18d8c5480db14c4200840307f6327464c8cab192e053c076849d12aa31546a68c3680c71eac3a5801717ba018c9e78bc080c71ebc01e801717ba012c29a853302e205945bb8bf7013203e438c4017802e31540368143063a32440818c9300c607e410081fd1956319c16180eb01c2044460b406380da018c10c810319260c746488c99081e25dc00e8c1701c604460c78b9e80c714d4298801718aa07843b787630206324c036814300c632742978c37197209040888405193232ac1ce822118ce35a41258b76822314d4298801718aa07843b787630a5e30dc65c806d02221dd43f48773178200e40818c930286013402e872d019e19546558599056604a2088c103192601b4191831916ce11e2081c06d063a32440a1801718aa018c64e85350a6614c4297840102062f0407d8111040207f46558c6707ae1edc3d787730f76079413f8b9f08d6103464b8d5307cd040e0318c9d080201b418e8c91002e)) (q (ReplayFast.packedGroup 6 0x1ffa07bc45d12e100b6172802d01fe3b2a017c02f077503ae131899281bf01342cb40af8c360bca021c1410bbd0106348867280631ab438a83550fb100be1de801b876e006c37181a50d6654f401880431002541c25183b7003654f401886e30d66010c2f681a507620eac29e85df10025a343bc82970bc61794017804102e205cc0b280af2572112c2b783d9012603dc78081951be501061d8801b0dc60eac35980310a7a06941db953d008655c4a8385df02225a343bc82970bc617942f08375005e03ac06f816902ea02bc2b783d103ba0f641ed844b012648e402080f68087006c1d883ab076e2da402140df80620edc00d953d0d66069437180eb07620eac07c8493196a17b45b4807680630edc1d583b100364c6cb4687790baa1784a9e86b3034a0dd4371802f0cd219ac34c885301be3adc1088c3b2d2a09ac018802d1f0605c40b381752a1e112c096852d0d2a39fc020c0411e02408c098803e80370ec400d83ab10a62da407581a500ee03e4094816502d232d2094c3ab076e006c09480eb029104a61db83ab0762006c09483328293032c6bd410d85ce43ac73c406587ba16c4b60401ba682006a023c521215d006e032801b01d605041db802f029a0ec41d582ad191203dc287838b05820b1474980470af6247c25582470399011e64493dd008d03de0a09019210203dc07d831f27fe55c424d9079021a0e74838410da106355c10684be81ef3bf480c8e53025a03dc17b940d291e07fc7e64065a6820b2c15e810d00360edc017814d07620eac1568515048201940a481911b5e0df4401884f0fea5884558410d80360edc017814d07620eac9a08ebf04820af40868193029304cc032d01920fe3bf40b981751ca6350446982f72d421d1c39d8064821b053400d82bd021a4d040c9410d8282024c15e850d01d60edc0a683b1075605240b8831f0266137c92180b3021a0e740ee891082930af41d883ab076e060412d81330259006e0a083b7029a0ec41d5816526aa052415e82c70596006c0494193947e2a34076d69b15a9006e075814116fa4acc0b3819302d2059400d816902ca00c40d590f108ca112c26f8e7f1cbe01048118f7b1c55006e0fb83eb09be03b4248801b03ba15c20c9c16902ca037c19a867d1969064623b8a5e829305040b2935502d2059cac292b3076e00bc0a683b1075632240c980df066a19f417195db0292143c0c88e5301c63f347d58d412c0e06a439e4149996a05220c9c3b7005e0534075814102ca4d5464481672b0a055408f83b1075606741568e87291e0fe40c882c503ea064c0cc9606832732240c980e303333a4c1c58047839a1a840234193934e266c8ea838b033106465ba80610a1e394c80c80e31f56581c6ef8135040a262c060950c829b050407583b107560b9c8ac90eb2bea0b845be92b3066a084474396950b5207da099c38b071a07c2098c363039a0e8c73380051f7504b672990191f56001477e4129852235ea088c6a71156192c36c410da03241e435e908282071a541ee95572bad04063358b6c81f319a433a867d0cde11743ce833681db30ec18981ab07ba168c2c740e39a421f6a06fc66310c1026621982cc812b3abc77a8193206502361cc90b280e70a4488a404f811a013c017c08d005e3ac40398dd301a2064404c8d3c811b4134039802f050a02343a49042811b01cc0629051005e3ac402d8e4b01ea04ac02583fd0e6202340768095207a0314828802f1d62127c1fe805b1c9603d409587e10606164cb72905a812b103c06f4073812a410c039904c81bf07e4071814d00ed01ce0629051005e3ac49d795a51a7a103c20b8072812b259c826403d807a00bc758805b1c9603d4095810d0e821d341f1403d818a41440178eb100b6392c07a812b0096126c24f9043021a1d1c01e94f7012900f60178eb100b6392c07a812b021a1d2c3e180c520a2127c821849b196601c426e86bb007a3d1406f90152d0208240ff840d1fd63f241b783f306020a2c41540df81f2416c10580de81f31e8c826403d833a00bc7588285030a063477b9037007a4a5a062c0c5209903962f38162818b10540728ef7005e031475840e5aa5e5714046403d93fe0a7401e809c80b7016c072903d02e641540b884311a7903960178eb100b6059477b904d081e03160c880f88133059c77b4095a58a40f2046c02f0509016e0178eb11e8a016c01782852b8a413202dc1851ded013e0948f44805f00bc82c403d83fa3f22017c08d005e12b4a87802d02023adc291402f9966013c0178d3d01a203646e9904d0a823faa017c02f00b6410a017c03d028200ba02dc095207a00f404690150132013c0ba81711dee392c07b905100b63fac09e8141060614fc8268ccd073a3e84b408f18812b00f404690150132013c0ba81711dee392c07b805b1fd6033c659904d08c65baa02dce4b00b601ac6608dd317425532027d051007a025469e817101323bdc72580f7011a405409e80c52086013c1fe8731041208140718feb1f4240f432d8ccc818b026477b80f7007a03940469015027a05049d780c500c21cc40fc820d123e416a04ac03d0282040c821802faae200bc04a4103811a4054828813d07fa00dc0278111238e1d1c04c8ef7007a05049dd8e4b063e05cc24d81028223023480a803d028208241068feb20b6) (q (ReplayFast.packedGroup 6 0x7e49f281291be212fc6e0411f847a0e7c173803322c6023417086b3076a36246c6835d00323b2c06dc3cf0a390066190801900d10356449935b047a45640ac839f05ce00cc2f59163011a0b84b53846f25d206741dc835106a62fc406a80db07aa047ca9181270642541cab895dd07a243541008db51b6236846dd85250abe53ca100c39f033a0ee41a880d3031e0f747f740db85c2224c237839f05ce4ba45f8835306a245640ac9163011a4d6c06d8275031e062c1ee8363047a0e7c17380330bd60b84359835d04760f6c1004363842655c475a42018dc60f441b1856508f215c483b902f1f4a393c17d820087bb224c9ad839f22c60234b5386b3027614940d1835d0eba16448fa869507ba316426c43dd87f210141fe84010b8e41bc75d906513d6418213ac2e111261784b53846f073e0b9c9748bf106a6458c046915902b205549ad86b304ea37246ca824907ba0d7400685911bae1a5429282892602273a13ac39f0d661bcc0c68275071e548c1908da500d10e3e17086b30dc635b41098565047509d606d82e717e208f401982e106c2133409d85250166068c1ae87590eba1cd48fa838f04ea100c7658d651abe0f3c01d82490406272443e84d30e5d100e09383212ae2126c6d183fd09b103560ce8d6f0806345ca9181270642541cab88d392bba0f4409d90d501aa37646fd8d991bce369c1ff87d081ab063c8188fa720fa03547e544179ee2206c83f44039fe2063c6db4379846e4a5c1bc43f78bba176c2ec93dd105650421f9c6310ae6148a1f7c57d2e3645b4b8143eb834a069c03285b1039601da1f1c0bb2d590f5e290814285034f9c00d8e0482e74b2c1ed843c828f0ebc0274055834e051c1eb8173005e13a402a4173828e1c5418f817102ca05cc1eb84832a320a0433e957885030a044ca4147863e05c40b2817307ae120c0a384ed2bd255742428473023a0f8c291899487c757a426682ef257a0f8c2f4944c87c71c4c24c83e316264c4c42384d70bd246ac55d970b16190f8e1da871307c60fac57d8af515fe299ca5b873f209614544a143eb89320c541f588f10cc22d1a1f5d2c316810f8ea4d84cb0ab10f764e9851113b90f5e1cc816502e605c41d784832a0a5c3c28f9091215e10c46a5407180e20bdc69984d5061908de11b92de84d718442f7826a86830d0428a8ad486832ac42fe86bb0c361a0c374884f22e21fd438b96212c7258f456e857b0896107cace843719ca0f4c403971506810f3e1f68ce8840f120c103433b8296193a18cc41902a201da188c01b0675036606c9202852f057c38240d584920352148ce4709fa4122075c51b01d5050e0138cbb0446097c859962b1db60a5c06580872eb60b02013c223275e32ec12f802705220ee40a18319058305ec1b5819885230b1488a40279dbe0f3c11193af1976097c07091cb057a0a3416082910052009c0bf8179027e0c7c18890b72bb611fc22e84890bea130448f95d6879f088c88a8ede879b4ebc14b81ac878b025c06887370169086610c8cc8877b18ac31a866684e71444374884f0fea1f4ca3e82730d2d0eee1dd83bd1a56092468f43bd849e09347c043bb9f2a3f941258d36876f0da453c43b18c2e09aa1d5c3cd00650e8e850870320d5017e2f585e3084e1094b5a856f00be11b429c43838a2e19e417282e30e0906ee28881571096211c37486510ca64d3427940758376483c3bb935900ea15ec9ee81f086eb057c2b743058af615fc182436b8d7221ea1b1c4132b710d0612189be83cb079479643378452107c42788470fa65b8488384450b9e06541b542b786960ada199c34b05b21adc1cb963a866319f417181050a0d079e11782e303cd0ca6019827d20b90c6e2e98f74860f1ae43364303810a07c217cc5ff0bfa27e2179cff31b72063c79442db8296024a166c25b042e118c44242b99a0e3d8a13bc1510daa5572005c00b277d035613b80d4856f0e5c01742b58c622042107cf931f6a1af47dd41d18356083c61d96d103a10a9e1bf804e853b11644ec428b8c4a18bc29d406380c600ca142c165040d094e75c8da904ea36e2031c063266908ee2f5823d04761bfa0eac1d50789026e01c803b050a38b47bc809b0a9e4d0401b8d0d18fa0a2c575864881374d0401c803b050a38b47bc83131c5e026c14580151cce15d41298e58851700e414280371a1a3de4a518e5e850b047414288cb10f20e040274285809e5634476427f8316367a136c84d0dd109ae11c87a10c860a9a134c2e32d79095e35c9393066d091e33e896a843b175473a421b876a013a0d9c22d04d217640d942199f3a3e3c17d9010840f05b40e2420184ae3d1a0f2cf431e7906de0ef81b72d1a148a0dbc2d1036e077c18f82c5003621020dbc2cf0296193c16882c500fa10640ef87130c6a148c31583ad07660c7c0328473090a11fc1658031003633840db810d066650f44b487dc836f41b418f953b250203f42f5850705ce047491c81b70c5237145bf8d6102660bd45ac41df89c6137c03e41dd8f4e0e0a0e0c717009d014e0298dec837f443c42391ab09f5066618f936b02f1064e1aa802e83231c541aa803107861b1c21c8e050786524c324414d81ea2e720a4c385005d004e100801282630e943c740658d2a0192081c091020504b6342885682530ff436f41118732) (ReplayFast.packedGroup 6 0x10d49c742fb889e0bec17a820506861e4c6a38c6b1e010c360de938f001e539471740059c423b8c0028f1a85f73a440c28ee4853b0e941d6829d1a6a006c79b83a320560c3c6e381871dde548c1d683a5204a006c79b829d1a6a013c5e3809f1b8e05bc06990290a4a05ac720830d05f634ec7c9429d874a0eb4647801b1e6e0e64058829d074640ac1d79023204a149481485411b8e061c8848eee875f3cdca918179064e323c09f80fb0ad6409429290292056122c2ef43a39d523cdc9da8185178e3bba14ec3ad074a013c00d8f3701ae0e8c0d1875b23e20a74120839126823afa1d1cc8f02761c2c52c856b20490a76a6880b51dde025c5e38dc681b3080c06c42819aba4fca13dd417005d07e609c813d1ed5050e94b814283d73abc819818d1e81075e2b481eb1f3506064948aac829f23d4a9181d481f33cdc7b68e551eed03ae00d831a818b1444565405581d601549f3839f018a114c017405580aa03ac9f3814f034e01dc07c81f90d760e7c824901f1a66396a07cc0f90a4503ae07c80c5073e13a40758717005d03ae2058411082a106404880f9018a069c02a801b073e053c266819d1bea340c03282812aa2466c28f80eb02ea4ebc5b991512aea3e2c13d40eb83025ab428684b103ae26dc0758c890b4e3afc20186a305390a0620880c500aa0e7c1d740f9874613a407c871305010e8e062839f07464f9a07cc0c500aa0e7c20880f9075f05a45be912481f303141cf80f9075e11f428b80c5257a0244371839f0d661e7434643af873e031402a8411257a02445b9841d0c2e0eba20ec0c500aa104420e8b730a3a1c3220ec0c500aa104424b869516e606041cf802f257a024437181a72e1e1c049d787fb11460ebe7c58fb087471c4401740c587320e8c35d83af00360274062841d00aa148c7888e64883b0ebc1cf841c87470e640a79539075e0e8a20ec5232055100e4d8837d133d0f762918466879f420470081971dad0e7ea9783b5073e0f3c1d143d58a3e429a1e7c355073e0e9c1da93e708225b343bc85170bc655440b389108747148c853439f89be069c3a7438f826632221bcc47b21b50d8e98b937d22050d761bf8e14803f145c00f850486a306940d3807683ef5c2442e96aa82230e64371834b022220b40fb42e5a8265804a0881f505ca08e45a643378a2e391215ac5150fc50a9e289851514f109e61d190a484eb047428b869908be32d4a1482d9069a18c433c84ec84cf1b941a682b484974c0414440d984960362011c51d00461482124c9fd14ae2a3478f89a284773afc0274219ae920322109c01b107d084691a92a502590806a3790f88233475c3bd85ff0186455207ac0a101ea3d94059894b2e9e271207ac0a1132e5a9c4de969b129502860509341007e17fc157959b21ed02860508a4f0232211c07a80a1019e293a09bc34b21e622fa08cd0f70575028630d8399016604dc08c803f0702028442788470fa646ac883801903e208a4a2081c902aa13ec0ca8189146628842fe85c9088a143420e954e82331acc08c41f791aa023209bc6b307321b8c09b81dd069655fc40996d5284e4d5461d813f2a0e4fda0eec381007d04de2ff82af268200fcacd80a082575b5461d88be82530a9c0f840f5a18e46ac51081f12d62195c8ac96a702aa588c51940cf8bf60ac2057c0f5015e2c8c0678abd056202bc591860715d903d64e680af164603d40678abd268200fca108035108e289c86395a923aa2c6a08fc809007d03d60678abd01b70df415d40af816602bc51380cf157a5a6c15d40afad1a126428a839b0dc6033c55e8aed01b627349a080ae81b717f420f837f0dde0cdc427865d2e0d033e23780cf16460356359956f0031033e01f958d21d62734af78a26815f228c15e880a81032b1c16b8a7e8087059c0d64019a1d60e7c17092e90dc6224c2f0935b22b2458c04682e70bd608f40ac8033008600641d98a2f131a155404085df2a0e55c41088dad03ed010e1cf82e106f100669ad823d22b205641cf82e7006617ac8b1808d2d4e1b8c00c816907720d4c02186d32a0e55c424383d080870e7c17382e10d663b2c133847d01b50066449935b047a45640ac839f05ce00cc2f59163011a0b84b53846f25d21acc37180d501ea00642aa80810772548ca47814102ca2df40d380432a0e55c434083d107a635f42b896a927ca033c03480c31686047c4c18a631c2602bc532411f894a09e407140cf843200fc4b790988033035407a85e126b608f48ac8159073e0b9c01985eb22c6023417096a708de4ba435986e306a6047ca9195072ae20f445f883b506423c2cab8804908f2253c22580cf1eb200647b48e1d1e2a3cfc09b82fb2215006619083b5003201a45458804823f224c1a9935b047a45640ac839f05ce00cc2f59163011a0b84b5386b31d960d7413380db24821a5410992ba81b71acc170839f05ce3b2c11e803322c602341ae80da81eb224c2f0915902b20e7c1739163011a0b84b53846f26b64ba435983610dc604a41008353076a2fc408f8d851b0e360433d95230492353c1c780f505f604ac0ee4201a2c602341cf85550772548c0b28dcd1b6a370ca998d54825317849ad823d22b205641cf82e7006617ac8b1808d2d4e1acc266811f0aaa02041dc814116fa069ca83957109360f446be85712d52))))) (q (q (q (ReplayFast.packedGroup 6 0x350c0a68d73004237a401d8df7080a515a01dc14b06b1008601b8ea52a161ce4a7a4011976e2f1c8f1400b800e003c0c583ad0036001416482bd1082000412a825d04b60b2c120829d1e72013c1cc828d1ee6241c27380111a8607fc0a68d730076019c6fb8de903fe00dc02583fd093e0084397800a802306ac196889905260e443ea400f875a006c00282c9057a2104003800104ba096c1658241053a3ce410b804f073230bc68d828d006e3dcc4838d91012e02d439c87ad0e8a1d446428e21001e3ddc01d8f6d009a048400880671eba0ff447983e703fe157461d8f2280cf186412a825d0d3a000c214404d985e126c957840d0ace0dbc34e403b88320b6a007c20d1f3e3d9c19d8f6c800f0eb400d8e850002001412d8d1301ae00dc5f7825d04820a7479c804f051a01846ba8097016a1ce48f887950eb6068c00381ab1d2e07fc0074007875a006c000800504ba2fbc16482bd10820a3448382550732001c0018520800f006c1d6829d1e723a14000800504b6344c06b824104ba2fbc1468d75012e02d48f8875b03461ce43ca8061006e013c003800f8e5e0fe40498343068e0bdc26a8e0d02963b42003c20d03fe3b641498e96800b0e5c88a829d075a001c0078e9703fe013400d8e85000a344c06b8037072e3ce401d8adb2b5a39f4bae8ed90c3610542048ed11c62016635e859c8077001c1cb83ad1d9e56b476c803b080a3b4201dcecf01de2034767400f800244c41d683a5072e30ec62d948f05d60e4400d9355065a001c74280051a26035c01b829d1e72003c10683430f2e11a4763807300c235ac72a8ef91da1003e8988ed900ce167c02c4007872e000414e83ad0036001c007820d007630ec898832d072206140338bc700b2167c7844067a91e1a640d58b911ad6241c69680f305260a643ea403b853a003c0ff83ad0036350c1d6829d001e07fc1cb820d1fb6318c000821701c20b4cae586270c81003e1cb801b075a000410b800f145e263416989e901de2b6a007c00700960e5c002801b075a0a7479c804f029a003c7b9803b0316139c6b98037036e54346fb8df3080a56b45c8403b85a20e5c0008217075a0e641d2801b05d6523c96383390a462102007c2d10195001e1cb800500360eb414e8f39222a006c1d68d1b006e3dcc7b3804b0002085c14e83ad009e0e9400d80ef2b5a0b4c7bb820d029a38840db8f6d252610148a04005800a531c1d68007013e56cc00d8ada800f006c483400581ce0eb400d8295096e241a000c29d075a006c0038067001e00ec035806f0002346c07384b70009019e00d8007075a0a7401d806b00de000468d8c2f02d60c3c4838327065e0c7c33d8f751eda11e425d8f5a80033c6c102804f05ea0004a67403b874a509c14e801b075a001c78d8205009e0bd401d800f07320e941cb8391191201b41278d1b061e01846c880a900ce5434060896103e1019e6178067026a3ce407c856b1c4102a6073801b185e087c44286330c4e1d82036c391009e0e5c78d820505ea0e144c5899b045602a4791806d271e237c2bd87630d42464c3c9885b06860d143f6813d055502a630481d905061dfcaca406d9eee3c6c102804f05ea3c8c1d1938f11be1d8c2af87931eba0d0c1a28f3900da4a4a003c29d015208141d6804f05ea04e4007839900360e5c1c888bf068632243c98743018e01ac06b80d3000e034448384e71aea05ac46c8d7281a32f1c93a8f96800f04e410282f506861e443998385055a0cac003824501a206a446681e1050e45248ea40c7853a04e410283ad009e0bd41a187930ec61e443998797072e00ec1c2801b000206f419580c700c2471c1fc81c3112e3b9c0d4950303c214fc2ae858113be087c91b8031273d070e6828d4b1a52061c0d495031a2a0784a918581104a0ff46a440c7864e03845e3830f018e05ec0bc8d4b171a04fc2ef41bd875a06f45e3830f038506f600d890709ce027cad98ada80031d8c8f882f5049e000405a40a9875a02a41d6804f0036313c14e832b064e0cbc55582591b3e2f1c18781bd02f1096662781871dca156c716816b02da349c7db847908623eba107c90f007d06f609f82c081533a440c581851b3e2f1c772400f801e0c3c14e83ad009e0af405481bd001e2f1c09c824124ea0bea0e1cd13030a3452007c1bd053a02a416482c7075a013c00d800f04fe018409c803b05ea08141a18799023601dc1fc872d17722cfa007c1bd053a02a4120800e837b0cac14e80a9027209041d6804f155606f4186855b1c5906f614e83ad155602a409c82c9058e090402783a5027e01dc1fc8007189e06f41a3856b041e0e747d941bd8f361f0c627831f064e15ac24d836b1f6a122c26c85251f6d001e09c803b05ea0d0c3c98763037a4e3c003950d01a6035c068cdab061e34a2054c241053a0eb402783a5003630bc78d82f5040a02a4193832b065e3c8c1d1867b271e3db43b1813d299d02a614e83ad00363a140978f1b040a013c17a803b04820d0c71587931c421d8c0e1938f0a7e3c8c12c8bc7075a006c6c88061015203440b58d1a81530b2c14e83ad074a006ca8683f90126052c7b680f907fa02a47ae400f875a013c00d813904fe0bd410283430f261d8c0de800f281a35ca13fc27f1d210c3617a83430f261d0c3b1830c87473c6c7918e210b2a) (ReplayFast.packedGroup 6 0xc42bc8323003a101c20682470922140c0b590d91a020052018c16d02de145c6808521002a0b9c0ac815d00660fa400e8f6e802b3afc01e40118012008400183b3000200b400880370029009e31e86370c5a1024bb1401580060ecc0108001001200b40ef800f05960b1400d803b0a2e3e14008d0a70812012a001c0210002002401681df001e0b2c162801b291200440b0815f0a2e000c148838f1d1d000e000802f0c7618ac00d8ee929120b2c162803101663afc0f280150972000c11f81b1036a0cd200ad06d031e3742008c001005e18ac00d8ee900420024016800f05960044290801505ce05640ae803307d203dc03e40159d7e00e46b04011800200240168521000200bc31d862b00363ba4a4480210012077c00782cb059e38fc670901f02da05bc1de8d01085214ec58595af16ea00540088e251d1a03fc00d810f0002412416582c50156396c17380df130a44f47e84021801211740ef8001003600b40109489009a00dc013404d89860c8c26040278002006c004802d004218fc0ef800f05960b1429084fd02be56cc0c180270077013c644850f1c86105a016c7130c1d00860168020806f5a9c290402d80360b2c007800903be00b431d845d023601f420d848d07b20c2c1ba8306805b11740b68b1f06165a9c013cebf00b50086010852109fa0b2c168801b129d008600481df08ba1ae42604011a57205b437040098002003c004968d05960b1400d80110042009cade85231ac20e3c3cf402780360004b468337004d00860a2802c80230b3c0008011021a547c8ac4009ad1a00dc28b800f05960004004807d023600ec17395db0a3e0b14000801b0286012c1d9863f0c76407c8248e5b20da0bdc71580211d41012e16280010036050c16782d1005e0074098403b801200dc28b800f059e0b44000801b0a3e00eca44863f003a03aa01dc2c500020b2c836838f209100e675f822319521c9a004c2cb0036023c004802d824e1e340cc4009805a18ec31f83b30596003c04782d100ca48e41fc8037058a000400d8039028635840a182b9001239cc80f803b1cb605b412f403b85ee442c750820d1bfd00b601680370a2e0f52016c03b0002023c01b82ed0a2e0b14167801b0c7a18dc3168409081e125408084490cca15c423181790cce00b4093802d067a5aa40b140278a36009a01dc03702da122c000802f05da145c01d91fb0cfd00ee000801b04be00e601b85170a3500de00d968d038900860c78dee80230b3c16883b3063202f4281935a801f0b2c16782d10036003c1d986350c7618ac45d811d26760c2433b81af00c61d841de8178801f00041a5802e8017077410740079ac2371417b8356800b0ddc0b090d70b4100064ff8001000a0cac10b829d075a013c1d2801b00c2001c005800f0f8a0c9c2b5912f0022548c85340118002006c63e8178801f0a7400d83ad001e0014195804f00c2001c0058f75000a0cbc193829d0036000419583ad1e4607fc02780111dc60084710831f027e03ec25a85df02f6204c12d86952471008617b96a080230014197832707220a7400d800106560eb479181ff1eda01841cc83a5002213f40b780211ee605b47bb92931c421014661401181fe013c7b881c50ab6048c71085df02d6123468d84311ead003e00d83ad009e0a74002800106560184003800b07320e94069800f0072042c17b80110ab639540ff8ee71fb23f6c1c88327065e008427e84ff0306207c2a68ccc804343c428f88b5096a14e2008c29d000a0cac1d68fd703fe156c027400f800e061c14e801b075a013c002832b00c2002c008800f1cc23c0c856813f01f60c9c2ef816b02da3524855848d0862423a008c3ad053a0014195820d03fe38bc7ed813f073a3f52007c007030e034c1d68061001e3844732829d027200041cc83ad074a4d4c00881a30a4a442473140118eba1d7c3ca94f7068e574c72b86bb1cce279c16593c8801f001c0c380d3053a006c1d6804f000a0cac030800b074a04fc0078f0702da11844c0839d214d003e002832f064e03ec09f831f053a04e400083ad0036541c2ef84bb1026122c34a848d24723d6c165844b163e0042005c6e70dca30bc631813901a6061c0ff8c0d19fa03fc0b19523013e33bc5c6855b006e2f4c18f816d097633dc66c852512f9001e1cb83ad0002001c14e8005065636ac10b804f00161f146f9400b803636445db800f03fe04e403082171bee156c6ac813f0042341401b8df301de56b416980770016380c30d83f91bd2157c02c4021803636445db800f00c2085c07382cd02ee01dc02983f90023026c8ff400f9ee60b347034007853a0eb400d8d91027201840028001042e013c12082c904b63dcc682832b1b5607fc0038de919d637dc0058d5905ee01c4583400b863e12ec7004007853a0eb40008005065636ac0ff825b1a0a006c7b982cb0482364409c804f000e356417b93c70f260184583834907fe0fec35d8e032792378a003c3ad0002096c682801b1ee6090414e8d910272001409f832b1b560084701839d1be500160008217053a0eb4027801b1e72001412082bd0592096c12e8255000e012c007818b00220a340058f73120e139c5c88037041a00ec0d58c3b064a0cb40a68d7301fa01346f483ff22821af433d8df6809b44d405683aa8077083401b804b1e72)) (q (ReplayFast.packedGroup 6 0xc4c09341358bf21614028412f827204bc0fc813518523a0c2b58e1e830b4d1c13196cb0439060683d8df9032e3b4a0bfd0331d5e065c6e8417b84c62cbc0e94179aa0e16f20a5c703009d04361208167039e26da07dc1bf0ddd0196001839700c9038600181430771028e63685f30b6a0af41dc8455268d01ce0fa814b09564f7445283ed00e619ac3d0860480cb08b437280a300e2038403680fb00ca4ebc458805f116a04320b5c6ad0a2e0e0c27092b9087a0f1c7a7415d8f0601ec08a87cd091d053e16c8c3c80bb0d54b2d404789de1444023400580ba001200cc61b0031008630d8020801f186c0074003800600120a6c26b0009052e1fb8004828b5a14002414387d6001209fc3e3000904c61458004824f186c56b412183a2001208ec61b0381045e0c88004807700ec002410f89f20012086d6bf0009014e30d80528217186c6634101913a001207ed1b9000903ee42a800481f33c8400240f7857e0012079c61b1d5503ae30d830081d3521400240e79a060012070d1510009037e753800481af186c76f40d38c365462068c61b145d031e2d480048183186c4ab40bdabca001205ad5f7000902b6b7e800481575a3400240a9acc20012051c6470009026eb058004811f453c002408590460012040c61b223901f62cf800480f31c5400240738c760012038c611000901be306800480db17c4002406b8bde0012033c61b0be90196322800480c71a0c345803e80bb0b9c1188bf107ca0564074815500ca01740b5806280cb0b9c1188bf107ca0564074815502de018e29089b70496263a02ec1c50a420172030c69102d205942bb80550f05016e288936880b3059410340538be6079a01cc2350071013637183b0807b0cc408b403b811e019201cc0292d6900c6130812680471804275400580720014289800502ae008c37788472356441cbbc84fb15e9008e01c837d26822a24002851100720d84011803106fa055cb8593010fe61fc454887eb10a217cc37485290ca642fc501403180720dfc1be800502ae00c454f89f3219a4c045ad4039800a144c01c8019010a00e400c839900222b440f8849917f22ab201cc03115ce2d3c0188039160a001201cc0310d160c548618a9e8063001401891590082055418a8513265900c6002803115a2460c5564031800a055c1b6851322ed005695c86e10a1a10b2002c0050072145c02596a70c62013400a8397007600c4029803d153d014e4408be914cd00c60268ae714b62ab43458394802b18c4b538517009601340188717002a36bc28a907e809b2d3c544888115a100c628b804b2d4e18c423283550cf21a441c184e1228a09441718b09066215ec08d8165087a0f4c20985011dbe0f6c14086fb00460a447fb8b40802b145c02596a7002a2b9c556803112261262018c51700965a9c31886b908ca1b941aa869107061384128826900be003c0b2843d0046391c1408ede802b145c0258631002a2a7c34582d700620e0c0aa800f06ba27ca018c37d03810056440838b13ca1bdc4d4800f0062005201dc03b05d1012e1cc96d2807729344408a028073001422e8039167600ec56385370f7e154cac6849914fe1a044e9869b07021bac42390c7108900ee9a08b3b110229fa01cc00508ba15cc5948a7f00322b1c1be90e1108e441c040868b21ce28c40f489d3288238540c48ddc800b00149a08a7f0d1600e4ac689d3070200ec59d86eb108e431c9a791d514620bc4599403b803200e601c8a7f161a2b1c1be8b2921c2211c883803b21ce28c201dcb2914fe1a2c24c837d21c221343f691cf0af6213c3e993dd166616fc578403994fe2c340138b2916760104563837d21c2211c863884880632a7c544891314cd00b61a5802a800b00149a08a892d4e2b440168881169d00b622f934115125a9c568837d05ae145c34589512d3628ec0f489dd1c2a43dc022815516821a542f44005a68200141cc8011093200b43308a72805b00140168005073200443308498805b1bcc28b802d06fa112c28a9046800b00e400296a7007200c46d7803b15ce293401ec515115100ee34586a30a8e1be201cc031153e280cb538337269e296c0aa885910ca1c7c32990f8806300c454f96a7066e296c0aa800f071644b44d44031806200165908881000900c6b53868b066e0554007802300622b9c70b89f28063008c34588810d460602016cb2100322aea002c005157500ae1e18001005d009e1cc8010804726ec1be837f1351008638b814f11190076b2384c6801f0e5c15e800f036500561c1849880231c440c9400f82ce3b7a004c69b0d4602ba001c2c5059e000400480110b52003c78e800f0012077c008800308ba0ecc35c84c51e9e103420480231b365542007c01b0012000c000802d001e0b2c16280150766456402781d5071e49d48384015800200bc31d801b291200440018009005a077c16582c505a200540bf94c7044612ec20d91392aa2148200ac51707ad0046001800903be117400782cb059e0b44000801b00fa004400e813f005e3ba4315863b02f2589c63e802b014656bc1ef401180fa0b3c168801100f2000c00082c5003638e40bc40118012006c4b14003858a0b449548001001200b400782cb00060ecc0088015006e08ea00ac01b00020b4416782cb001e00240ef802d0042000c1d980270022) (q (ReplayFast.packedGroup 6 0x213c41890f9032618743408711002215ec36c80e5063a2802064c51522064a8450d8aa52d36298202cc027007a145402c87110326213c3fa80c9035a098c1cc80d481b30734b85837d14f903560318027003200f40f480c7040215ec28a8193109e1fd406488510e4a211c8d580130b761ac4371870d0a5606741dc80d1039a049c99396690d2a0c5c25940d1ae160df453e808314c1032601e81e900320ab431080c78bfe0be41be81f080b300f40f4956700b2000400d911521f901660d68778804f00f40f4802700b10296061809fadea07c202cc05906fa298c53c815700c60df4153839280b300640f880130d062b0404f87cf00b1027e38f8b4880b300649868aa6807b0064013800b003200f402c86611d7d00f600c803d0b4e3afc00c86831692214439288472356213c3bf851306b649c4b85852b0312061c181939b135d0166201838106fe294a003c2ef0066147c02a80c9000e30a45f5886f03162ec4ae28ce0800f015406380d1075200cc17780c9025e0004052872300aa1f7435d86c50d9a179c0038059013e00840b14059999e1f745cc818300b210c42e540079b8a24841048d610fba05bc0b687e71732001c1ab824d295502960528d251ac50296052802102c6041c082810b0e45034606482ef00aa097c0a79283250a0642064c0c700aa0bbca8f80c90bae1c8a064ccbb180e0e5c40b40c781a2031c0a880c881a30d5406340c980660bbca9c83d48067032402a80330d9e09dc015403385de1b9406486910a2e117c407803302150326177833702be1c8c02a802b2a3e0bbc39182a900aa0544a9c80c915b5031e02a802a817b397494640adae7255dc05740a79aa2240a01dc03b0e9d025e1a98397045a02b409f803b1249024600086c880bf0d5435682670271012e07b80bd021e5262020c6b900bd00f628b804a806f1a3c23286e50fae138428b8173070500ce291803c80631b5c1d486dc804b47540e6838b0c724dcc5804021a2b20564b5380211daa0e4400280d500621c8c001803302ca069401283b50a3e40cc7288ff32a66405a019c0d500420e449ad96a70a4208dc0a74031a6b6177401083910dce00c41df828d11e900c60108ed5072200bc1a982e125b205641f296a701aa26e4012851f079d008607f8041004205045be802588de0594ac6816700360e4400283e5034e4d6c0b482e700662d0c05383bb0512009426f83d909210096237839105c2563400280d50e9e01dc26480e303da076401f89ad134e15fc3494021ab1a0084740839105ce03fc9ad823d00660014ac6802102c217ac875802504fa357435c837908de031c5ef804105c20354095883506520f44290811f1af2417c7a58fa91bb634fc83a874f0092025c09d840101de0364179402181aa5a9c290839120da0016373838521d60244ac682e105ce45649ad9163047a00141b98ed510321ab41aa80ff004a047c091827d00621b2a002c385012203540868005006e053a002c10d26b608f42f59159070a0b9c170958d012243ac07f8119004a1ae40108329000a047c1d9888c80430e14173935b047a456407f8033078e0082002c38521d60244ac69159004a0b9c07f935b047a0ee41908119021a035406b827d006611bc2f583d11af25a9c1298004804b0344417814880434d6c0868119070a0b9c11e915901fe00cc8b1958d012243ac06a83cb026e009433180210006039c1dc82210a96104c19085c28043008426080d0804b4564ac6809121d60e1437380250cfe03440a4c003077104de1c282e726b608f48ac80ff00660f2c2f582e101221b9c6ae8aeb025619fc13d83b882571b9c3318479090e060a086d15921d64a5a063cbf12bb60ee2048c12b023245640b481a52d4e11bcac690eb290e0b841c282e7076a006c0868091056a0602048c38502560ed41709159034a132406a80410e464d6c0d3801b26d6024403b80c72d5102460488215089a039a086c16502ce04344db8837088620ca08cd6a7023104ae06a803721d60e140a4839f05ce0f940d389b9079e0b848ac83230e9e05645be82a5107a00ca08fd1a907710346417936b01a20ee208cc0d50a4103ee1aa83b881eb080c1e240db80c61baa050c39f005d004e05980190952004c288815701b603ea009caf30a2a24dc49980a10d62126c2fe80db0dde17246c1837b01ea213c423819f03421f4c3fa963d25e6082c2028a330e3a0e1c06187bb0e660464009844681eb17f405086b10dde17246c1837b109e211c0ce819f03421ddc3fa91072c7a101408f89d501ea08a41cd8137007e51040c481c8823f15ec49b893304820a3c027826f070e08acb4d80c30e0600fc3c0812a81430284057880900c649da050c01915920284519969b023d0286059851500322b2405082ef035606bc2e4819d07360af445193412b8a06cc0b78e46835f0df408f41ab80322b2406d80b30a2a02842e4819d0736231415e83b9064239aa050c019035e02844de80b302ae14440d580fa814302bc0d780190142185c0d880b30a220e6c28e8aaf27ee08920d8c1570452072415d41af93aa5a7c05041ab86fe0df44a541a9949e57b457441a380c61bb20cbd31723b243e20c9c0630dd1042e362810b0a71053e0a7879e825f04bc6878f3283230aa42918eed0635053e4488e3c8273508c1cb814e824f) (ReplayFast.packedGroup 6 0x43dc427920f00ea115c0e640178042005c017805305d61a2c01b8ebf0dd6211c863805100be26d403d9593039a1a84b59407b822e1a2c375884f0fea17ec01081f1055e188202fc0530d1600bc1758021006e3afc3758847220e10ac02f96d91321017e00b8051022e014c01780370bf6564c02f829f13b5017e029868b005e0bac01080371d7e1bac42391072db10146029868b005e0bac01080371d7e1bac4239107159a5b64144403780a6005c0178021006e017c0208051158210ac515405f806e014c0178021159a4c2c5924037801a014c1758017022e00bc0108037159a10ac51b800f801e0e0a01bc00d002e045c01b801e80831ab41aa804080a7005c0289341150a29e401b800d2682005c08b8051003e29e2028c017022e0424017c00d005e01369a08a8c805f003400b8b4500422b5408b9421109e00bc59686ad06aa013451f83972b26028c5a589e10a6217e4736404d801a0084076402f801a008456a9341151a5b1c0068017168a564c017805f151900be006801700422b5401789e1045207240aa8382805f00345a280170d5a0d540178a3f00830e5c051402f801a008456a8b45219a5a6c5464017801a4d040178a8d00422b5416b8b450d2a0df40598683002e28fc1cb805113c243dc114835d108e05548839343165a1b9422f85170a12010419b4017801a00840178ad526822a341be80b30456005cb6190c8805f003405986832682008434d802f04823afc3758847218e441c02682492db25192026d341004200bc1208ebf010202cc34d8683009a242c024404d805e02cc34193410042090475f86eb108e431c34d96b3005e02cc34193410042090475f86eb108e441cb6c83b6805f020434a80b326820084026807b0106014c01785170109014e2f98053038e08bc0018264805f0084026808303e2182404080b3268201ec341802f010b2b0401dd185154d00be006869b2682021426686f510b61fb401d89790d7e1c8c19f857b005e072c08180908107020401080b32682013403d86950d361a0c041837d11da027c46796ab10b621643f690ed0e3e064c28682a70dca117c01d81db00a62a1c35b850b0a721c1416a82de80771b9434a8003028600ec0158087280a5c7c1178130810f021426686bf0af603e41ed8483087a05f2042c6951e92057408a829680771a5419f803b0d8604fc266822f04660572041c00d010200840599341009a01ec34d811d219200d4426884713fa1e2c86391072f020e14070833f00760bf405d81b9010901ee0068249136a3afc9d58990809b02040069341004201444da8ebf023a012405489cf13b618040264051801a0e5c34a93410be60af40d996ff0172071c03d80510e46035c0b880a102ea124a028c39700a102060108acd26822a1416b80b30d361a0c1be87fc803f117c00f4033801a4f6200fc033003d019e15680fa80a3025c070404d822e02cc34d80211d7e1e92024c6950dca01ac0018397029a01242f5822d046a5544bb9843c80930034038845f0dca14ec07e842503de181421e8336807b181c5314027a46a211c86390e3154d0076377914d24ad006628a974d2625003600680aa80272fe40f84011a20e5122006c399004e0034008818f2ace40b2008c011004e559c79d400d801a009cab38dca801b004c00680dd25050036009800d00324a5c94195c50116021c01e974716aa5d14083810500921ac400e40498022009c28e81ea807b00440138f25205a3cec0cc818d1d59004e00880272ace3cec81681891de5003600680808023009c01e814b004e069402680112ace372c816897f032a4dac7794011802200f403384bb034a541c2b984ad0a32004c24d804d0102009c10d8019219204d442391070106012471d9669039a2c9c543838702ae4bac51c88a313b50126864884f0fea086c0d3857b15a601443118dcb208a403c81f85fd1e1a0124104813d07fa24142b64083804e06746ee4067807a013404086fd004e069c4bf80d301e63d3a026c03d01021bf4380801b034a1b8c9c393af2a9a08e402682a30112020c2b9817903661a5403340838106006c01e80810e024e1caa68239054601349d781a7249e1bf400881a50dc64d040068f4f03663dfc0eb80eb2bae019a044c45d0107069c9418027034a0864ab38d5a8103009c027403d804e051c013821b27ee069401e86b32c5602047c18a4520910206013804f034e00344218081209100f6013817f2b0a0252013c02710120444013c0270a2e00f2014c0cb019a445496f83cd011200a4213817a807b00f40f48083270e4c8a041c0270106146400c9567014a0e14046801100c5029606382790e0614540528388818f41ac6ea8515014b029402c408d811a145487c8ded10a2063ca3b408d818e016420f809f018611145d487cf23ae432c41382712c41020e013808d0bc64a0202ccaa706fa298a013c02700b2004c388944c80b31a0c02c80270032020c1be83f51569020e3418a6f24ee29e202cc059004e1474177803d003203240099567262614542dd909b109e211c26891ab01b2184c35780d101062a8a064c71100221c1c00081ac80b3145401382ef007a006405893af1146031c06491710f96213c41890f9032618743408f2e804f00f400c86e30d6207a40138059016202e4a6385152ace031c06491710f96)))) (q (q (ReplayFast.packedGroup 6 0x340d440c1801a0302023c00d008d035e00680d681c3003439140df801a0cda062c00d01890266006809881bb003447240d9801a071206ac00d1911034e00688c081a3003449f40cf801a24ea066c00d137d03260068a48818f003455f40bf801a28a205cc00d14ed02d60068a228167003455840ad801a293a055c00d15d102a60068b3c814b003428f40a3801a1482050c00d140d027e0068aca812f00345414095801a28d2048c00d1621023e0068b36811b0034535408b801a2a6a044c00d14bd021e00689ac810b00344fa4083801a2662040c00d138d01fe00689d680f7003456e4075801a290a034c00d1661017e0068a9480b30adc02c405d801a442202cc02f00420054007803f009714544898e7b0716294201ac071009500be08b9341001e145400780590c3e217c39288590e3e21743fa87d322e235441c58015005e1ba434080351342007c2e086ab09c2221a01ac5fb001e09bc15e843b2886188401a852b0a4e082c461819f03421014a504059801e00540108a512306016428a837113a100be01785fb0562008400a829b00a613d48b887f50e41016652a86e5003e2224270805c80a71454007403d801a0e5c06b402f801e17ec1588021002a00bc0e686a10a2a4662017c5fb05620084017885d0fea0a6c56f963c805f17ec15880212e7251c48df83850c9a1bac42787f50666044c5294015801e00f400a8515005d013601090f7108e431c8ea81cd109e1fd49078381072e01442fd8113015900be010888121ee211c86391d5039a213c3fa920f070200bc026805184820bac9ee80a90af64d646228ae5155101368ea81cd07e217ec0568385022500be010888121ee211c86391d5039a213c3fa8381009a235c1f885fb070a00bc0899593156d0136010804c802b0034010803d0702003c87b8847220e005455894491bb90056006800f007a43dc4278847220e46ac42687ed22e2483c01083810d160bac28a910325863774ace84cd28920f4c0288ae90cc22afc1a08053002a197c32c927f0d822b2c182804915b9014e00680710042090417586bd26b20e5c56e803900d63c4a00ac00d070223a400a869515b9014620f90f7109e1fd43e9884700420e0408b807f0bfa1624b1083e10af6090c75196410399013644091d5011e073201ec00d001e00dc010803b0d160bac28a8395191226fc378884f0fa600f402692470c0607d44f7404d809a063c6ee404d8a2a1a2c3788847220e4a640c38ddc807b00340078037004200ec34582eb072a32244df8397001e145434586f1109e1fd401e82ad2c42000a01ec5150d161bc442787d3054202fc92385cd09ee07240c485c8807700344d78881138d00de006800f0a2a1a2c15e80230dd2214439283970ba2035a01ad103074202c405f818480470e5c0a2401786ca0d9c2e68ddd030e491a007c021001a003c00b803b15a9003e007801700422b0200bc00f002e14fc0118037006a4d0453c8397007a042405a403d801e29e41b080171d7e268c1148a630846181c8c44037801a013201ac017001e4d0453c89fd054e1084304822b0791008e0118035072e00da01ac37d006a003c5158a1d00d236fa01bc37d002e48d442391072db20df4175800f002e14fc1b489cf2b5202d459385fb053d008e006802306fa0bac00b800f0a5e256c58b8b2d006e2784028811706aa1a4427083c1246a00f42bd8421108e3fdc22883d3147e53fc95c82bd02ee06ca028c00d001e2cb41be82eb002e14fc297811d246a213c01e80b5147e58d457c403d801a5b2201bc125002d008e00680170046256c028800d001e2cb422c837d002e14bc01b869f0d4a02cc5a581172b5228fc210977508a2211a01bcf27002d008e1be8017001e14bc35192351df6211c22c96e6801f00340118037001e0d84029811726823afc00b80db007a256c02289e0807b00dc007836100a6045c9a08ebf01b6211c88390c700460b5c01e800907165162011c00d006e003c1b08053022e4d0475f80b30a2e000c01e8a8d14de09240118397150e504c1ee4053801a00dc00780532682016454680cf134501660068037002e02cc1af875313c100de9a08059001e00dc08b80b31102017c266800d06fa005cb4d8211147e56a45a5403780b2045c0068a8d001e005c059838b26e6216c3f6805f099a04b454386b7006d017e006803d066e056c28b845f00b2005c29f81c5050a51fc0b391ad27d60c4406f8b5e80b30034007801700a602cc08e837d151a0e2ca0d4053807a007e006801e807b00f428b8577002e14fc27086e511122c2435586912286104ca1d955102ca15ec1e9811b2852003c1b0835505c605ac19386fb1d7e3fda01ec00d001e005c35c8631006e00f44ad8a8d00a304944f0403d86c23afc00b80b30d0a1a6c1c595e125920b5c01e4037801e00dc059869b002e0d84297805100b2181c31c841f10ba07dca368065013d0146007838b0d36005c342888f25920194b394037801a005c007852f15f22a3420f837d023a019451f822b21ce182c8744027801a148a007c021001e4d0452b400f801a00840078ad505d6005c09981f1004e2fa402c400f801e0034175801700421a2456a80b3060a00dc75f86eb263e26d201bc0b3072e0bac00b853f0ea602d2007c00d05d6008400b8117005e003c4da402f8702) (q (ReplayFast.packedGroup 6 0x3c0f8934f17f202ca00eca5110d20222005c8810015004e318800280170004007800700f2145487c884f108e21443e990c70e4a4b9c55740038026002c34d800f00060e2c56286f88007000c029800b00260084015801d1366008c01b402b80424d0452a400380a6002c009800f00061df4010934122d22b9452840038002002c34380530026003c3be869b0042000c13687ed22d24d3c02d80a703e20e1403782e4803b014c005868700261a6c13687b900420e04af7919903e218040e68001072e01c4005868700261a6c010800700f2000c1728839218e0142009c0330042004c04f9341012e22a400a8094802700040038079001e14449a08021002603540d1884f241e00ac066808900161ae400e807b0d2a04040e68057002a07c200ec00f0a22007432f935911d21af4473401380560084007800b0d06008c00981f08057003c288800b0d0600840fd837d2682035401180a110961852005c001000e01e40109341007e007c00588811591002e0008021000e01e40079341007e007c440802b0016008c002974280470004011402b8002003c288800700f200846df8aae803f00040038079001e02a4055802f03f5004e0cb80b2800f0004001801f077e003c0098007070a2b149b94007805a007c003802b009e0df41a5803e805b0004009802d000e0084557801f0006003c1df838521c6216438f934100c643e2016c013003e003c00080030a2a0b7473d4013805a0004018804f00260d841be80d5011a00d40508bf9001d004e0108001009e00c400780d5016600d40094031800e00b401f804f005f0df41c080ab2b1a0212016c02d003f00c402c802f00420674003800f009e0dfc00f4031805e001c0078031009e0004001809d049a0dfc1208021033a14541b1801f01ca00de0028e7a80630084094802f800200840d38007005e01c403780cb006200dc01e80a3004e1194020803b01863414021804f07e60352021c001000602740d380cb00420674012800510be377c3ab83a70336013c2d98dc6807700ec1f9899c808300840f88083110209d44c5403d8002000c04e8e011a960f1407a81fd1f7204847ec4037800200bc01881a700e2032c00785e302ce05d4aa780470146263c8e089c08063000400785e3000614540d6804302ea553c05190ae805f00040d3802f01d25b9404d402f80420674003800f0a2a006429589bd010a1fe43fb838b0e3e431c87c864d0df1007e00c80aa80371adc28b846703e64a02003c11700034d0400f801b000e0004050868b001e49c405a400180020abc11385ff003e2c3c0074001a682007c00d8001000e020c043868b001e09cc040401f8042006c00080072682035400f8095013e5a6c04b401f801e03841c186790a2e007c0af82e309c20184018401baace008400080072682035400d80e12092007c052401b801e0384270801b00420004003934101aa00bc28b8031aace391a017c0210002001c9a080d5003603840738f170af600f41568033005e1bba00dc01b00420004003934101aa086c0d381a501c21a4478b84e108ba15ecbab83d305863fdc2db801500bd006e0108001000e4d0406a800f0436006c0ce80e100aa007c0528fe92026413c01880c50b9100c6104813d001e000400380e10d7607ec048807f01a2033c26782b3228100be42787f50c450006010802f000e00040638031017e5a6c9a080b880630004070802f000e0e5c01b80bd017100060708007000256a401b80412682022c018805e80034d04000805d0176098c0dc81a701ae0e140078021000e019c03a80772e9e01a404f4077801e00840038089014206ec04b40758176069c37280292ace03c2034c68b0b1a21ac95f405d81c2138402e4067811a02ccb4d80b480bb034c07083550042001c02e86a900ce01d407586890402003a033c34d0b560d3a02ed34101c21ab41aa8021000e0324018807518da16d403b83510246046c0a9403187de003a000c0e1001e145435683550042001c1568001057a0b2416380d30b5a00c4091809300ba16d443180c900ea15f485a405d81c20d540078515057a0b2416385ad0062048c2d58f168063445400d800104ae084c02e85a4805f014c018849b000e0384033800f003e1ba442788470fea46ac017872900d24cc4ad4808e805f00c424d800f0dd2211c86391ab01c2007c0038021018200ba033c0670062126c00380e10dd2211c8d590c700420104071800f01831ca406088a90129019e01886e9108e46ac017c49b01c2003c00f8729005d00c607080070d164d0424d8031003e025a018c00f0d124d04345800700be17cc32888eb0e5220a48a987ef016245c498e95a301420f4c2ff94672e2900be0039341012d001e0708007005e0012003c007001e14542fd80e101da00c403386208063003c41488270e3e431c87c864d22cd001e007803101c20e1400394710b8221642bd871f21f21a048a2403181de0e1407086ab28e221743fa8691006103be077802f01c103be2fd800528e221743fa80ef01ae0ab431040ef833a003c00285fb0a2a2d4a002c38d000903b60ce8b5281d715ec78b403189c2274401840e786aa0382002c005071607c203ac07500be5a6c03d40c981923af404540e5938a0dfc55740e181c2003cab3875501c2559c28b80a3214d038e00f8116801b) (ReplayFast.packedGroup 4 0x4008800b001e4d04003807900c6000c057927b001200fc01089192906004c00680010016000c00380792682018c004803f00422464a41860901b6265c0f888b7008a2902006c00100164d04003807900c6000c004803f00422464494800d009a2712009c001001618043049341000e01e4035973500fa291c0248b34802300049a0800700f2018c001800f00160024008851500460016002933680230004005800f2682001c03c8063000602bc93d8009007e008448c948301b617dc3048847218e1be41c2800d03e22b2402480b6801b00049a0800700f2002c440803e801700049a0800700f200fc01080ab05ae0374001800f003e037c0aa835d010a145401188a90159000e00080210026001c03c8063000600fc00a809900160032001c0010026001c03c80630006145c01084650dca003c00b801100e20e5c01c801508ce01cc28a90f900960074423808d01160bfc0434011802e004c01080110032211c8638067000a4dca00cc0010026001c03c806321f2003a008c00f1226004c010800101aa003c003807900c643e45fc8ddd108e07c405080110105005e0008013000e01e403180030a2e1ae401086e5001e019428a90f9109e211c8b887d3218e441c015803700ce2fe488180a1003202c416b837d0052005c0c78dce8057))) (q (ReplayFast.packedGroup 2 0x240028003001e198405c40098002003c9a0800700f2018c005927b000a2b140008003004e001c03c8009000a008457286f9004a0e2c00d8aa480170004001800700f2002400280210016216457281e30df1002e0079755000b0004005800f2682001c03c806300060024008800d00da1454b7f8004801b) (q (ReplayFast.packedGroup 1 0x3428b800b2682001c03c80dd0042031c1be92c31bba13340ce80d8801b002c00480210006003c00680c701220df40fd400d800a1984007400ba682) (ReplayFast.packedGroup 0 0x780050cc20004004800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34819 : (runProg 6 (evenMask 217) (s34819,get4 s34819 0) p34819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h40 h47 h62 h64 h78 h91 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7677 u40 40) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z5203,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6274,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z165 68),Z4166,(R (R Z7795 u47 47) u64 64),(R u68 Z165 68)⟩,⟨Z1149,Z5394,Z1149,Z1149⟩,⟨(R u106 Z2176 106),Z6506,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2946,Z7198,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R Z5744 u103 103),Z1313,Z1313⟩,⟨Z2336,(R Z6725 u40 40),Z2336,Z2336⟩,⟨Z3245,(R (R Z7387 u40 40) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4719,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u62 Z1518 62),(R Z6006 u40 40),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2669,Z6932,Z2669,Z2669⟩,⟨Z3542,Z7503,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,(R Z7721 u40 40),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z5265 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6326 u40 40),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R (R (R Z2883 u40 40) u54 54) u64 64),(R Z7081 u64 64),(R (R (R Z2883 u40 40) u54 54) u64 64),(R (R (R Z2883 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4220,(R (R Z7837 u40 40) u47 47),(R u65 Z207 65)⟩,⟨Z1176,Z5416,Z1176,Z1176⟩,⟨(R Z2210 u47 47),(R Z6553 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7238 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4602,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1375 91),Z5813,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6798,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z767 15),Z5080,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1594,(R Z6062 u94 94),Z1594,Z1594⟩,⟨Z2694,Z6959,Z2694,Z2694⟩,⟨Z3594,(R (R Z7530 u64 64) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R (R Z7751 u47 47) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6377 u40 40),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2906,(R Z7127 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z289 15),(R Z4270 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1213 96),(R Z5559 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,Z6602,Z2236,Z2236⟩,⟨(R Z3074 u64 64),(R Z7269 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4650 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1409,(R Z5839 u112 112),Z1409,Z1409⟩,⟨Z2576,(R Z6855 u64 64),Z2576,Z2576⟩,⟨Z3412,(R (R Z7450 u47 47) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z888,(R Z5140 u103 103),Z888,Z888⟩,⟨(R u96 Z1657 96),(R Z6129 u94 94),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2715,(R Z6986 u40 40),Z2715,Z2715⟩,⟨Z3649,Z7576,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,Z7774,(R u4 Z147 4)⟩,⟨Z1121,(R Z5365 u103 103),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7166 u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z366 68),Z4303,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5578,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2271 106),(R (R Z6664 u40 40) u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3104,(R Z7304 u47 47),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z635 78),Z4674,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,Z5865,Z1447,Z1447⟩,⟨Z2634,Z6905,Z2634,Z2634⟩,⟨Z3488,(R Z7475 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R Z941 u27 27),(R Z5177 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u117 Z2743 117),(R Z7013 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3726,Z7641,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R (R Z7686 u47 47) u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z5224 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6286,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),(R Z7047 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4171,(R (R Z7805 u40 40) u47 47),(R u68 Z169 68)⟩,⟨Z1155,(R Z5399 u112 112),Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R Z6522 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7205 u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4528 u103 103) u112 112),Z436,Z436⟩,⟨(R Z1335 u94 94),Z5790,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2346,(R Z6738 u94 94),Z2346,Z2346⟩,⟨Z3259,(R Z7397 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z708 15),Z4727,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1568,Z6022,Z1568,Z1568⟩,⟨Z2673,Z6937,Z2673,Z2673⟩,⟨Z3550,(R Z7512 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7729 u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5284,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6340 u47 47),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2893,Z7091,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R (R Z7842 u40 40) u64 64),(R u65 Z214 65)⟩,⟨Z1180,(R Z5536 u103 103),Z1180,Z1180⟩,⟨Z2220,(R (R Z6560 u47 47) u94 94),Z2220,Z2220⟩,⟨(R u121 Z3027 121),(R Z7247 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z546,Z4618,Z546,Z546⟩,⟨(R u91 Z1381 91),(R Z5819 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6817 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3341,(R Z7431 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z5084,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1639 96),(R Z6077 u40 40),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2698,(R Z6968 u47 47),Z2698,Z2698⟩,⟨Z3606,(R Z7536 u47 47),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R (R (R Z7756 u40 40) u47 47) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z5306,Z1087,Z1087⟩,⟨(R Z2003 u47 47),(R Z6390 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2910,(R (R Z7134 u47 47) u94 94),Z2910,Z2910⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4282,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),Z5563,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,(R Z6618 u47 47),Z2240,Z2240⟩,⟨Z3088,(R Z7279 u40 40),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z586 68),(R Z4654 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R Z5844 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2599,(R Z6877 u64 64),Z2599,Z2599⟩,⟨Z3418,Z7457,Z3418,Z3418⟩⟩,⟨⟨Z901,(R Z5158 u112 112),Z901,Z901⟩,⟨(R u65 Z1692 65),(R Z6146 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z6992 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,(R (R Z7596 u64 64) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R Z7782 u40 40),(R u4 Z153 4)⟩,⟨(R Z1126 u94 94),(R Z5370 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z6454 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z5585,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),Z6674,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7337 u40 40),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4682,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1471 u61 61),Z5954,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,⟨Z3495,Z7479,Z3495,Z3495⟩⟩,⟨⟨(R u91 Z948 91),Z5182,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1793,(R Z6222 u47 47),Z1793,Z1793⟩,⟨(R u117 Z2748 117),(R Z7021 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,(R (R Z7649 u47 47) u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7693 u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z5229,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6298,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R Z7067 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4178,(R (R Z7816 u47 47) u64 64),(R u68 Z173 68)⟩,⟨Z1161,Z5404,Z1161,Z1161⟩,⟨(R u106 Z2184 106),(R Z6533 u94 94),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7214 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4538 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1339 u94 94),Z5795,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 Z2351 62),(R Z6761 u47 47),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u96 Z3297 96),(R Z7401 u94 94),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5066 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6034,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2679,(R Z6945 u64 64),Z2679,Z2679⟩,⟨Z3581,Z7520,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3831,(R Z7737 u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5288,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1942 38),Z6350,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2897,Z7107,Z2897,Z2897⟩⟩,⟨⟨Z228,Z4238,(R (R Z7852 u47 47) u64 64),Z228⟩,⟨Z1192,(R Z5541 u103 103),Z1192,Z1192⟩,⟨Z2225,(R (R Z6566 u64 64) u94 94),Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R (R Z7256 u64 64) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),Z5827,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z7439,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z5106,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1649 96),(R Z6092 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2704,Z6975,Z2704,Z2704⟩,⟨Z3633,(R Z7555 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R (R Z7762 u64 64) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u54 54),(R Z5329 u103 103),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6402,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2917 57),(R Z7142 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4288 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z5568 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z6634,Z2248,Z2248⟩,⟨Z3096,(R Z7286 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z592 68),(R Z4659 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5851 u112 112),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2606,Z6892,Z2606,Z2606⟩,⟨Z3425,(R Z7462 u40 40),Z3425,Z3425⟩⟩,⟨⟨Z913,Z5166,Z913,Z913⟩,⟨Z1706,(R Z6166 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2735 53),(R (R Z6998 u47 47) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3683,(R (R Z7620 u40 40) u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4135,(R (R Z7786 u40 40) u64 64),(R u4 Z157 4)⟩,⟨Z1131,Z5384,Z1131,Z1131⟩,⟨(R u106 Z2164 106),Z6478,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),(R Z7185 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,(R Z4396 u112 112),Z384,Z384⟩,⟨Z1294,(R Z5728 u103 103),Z1294,Z1294⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6689 u47 47),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u62 (R (R Z3183 u54 54) u61 61) 62),(R Z7353 u94 94),(R u62 (R (R Z3183 u54 54) u61 61) 62),(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩⟩,⟨⟨(R u78 Z689 78),Z4694,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1495 u94 94),Z5974,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,(R Z6914 u47 47),Z2660,Z2660⟩,⟨Z3501,(R Z7485 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z956,Z5187,Z956,Z956⟩,⟨(R Z1814 u103 103),Z6234,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2783 117),(R Z7025 u40 40),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3739,Z7656,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7704 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5234,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z6310 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2857 u103 103),(R Z7076 u40 40),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z180 1),Z4198,(R Z7833 u40 40),(R u1 Z180 1)⟩,⟨Z1166,Z5409,Z1166,Z1166⟩,⟨(R u106 Z2188 106),(R (R Z6545 u40 40) u94 94),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7229,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4590,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1370 91),Z5806,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2439,(R Z6790 u47 47),Z2439,Z2439⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5072,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6050,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2689,Z6955,Z2689,Z2689⟩,⟨Z3586,(R (R Z7525 u40 40) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R (R Z7742 u40 40) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5293 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6362 u94 94),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2902,(R Z7118 u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z262 78),Z4244,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1207 u32 32),Z5554,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,(R Z6590 u47 47),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7262 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4640,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),Z5832,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6842 u40 40) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7444 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z864,Z5110,Z864,Z864⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6110,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2709,(R Z6979 u47 47),Z2709,Z2709⟩,⟨Z3641,(R (R Z7565 u47 47) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3882,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u4 Z143 4)⟩,⟨Z1108,Z5335,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z7157 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5573,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2264 u42 42),(R Z6652 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3100,(R Z7292 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z631 78),(R Z4670 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1431 96),Z5857,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2610,(R Z6900 u64 64),Z2610,Z2610⟩,⟨Z3469,(R Z7468 u40 40),Z3469,Z3469⟩⟩,⟨⟨Z917,(R Z5172 u112 112),Z917,Z917⟩,⟨(R u106 Z1740 106),Z6178,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2739 117),Z7005,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3716,(R (R Z7631 u47 47) u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4161 u112 112),(R Z7790 u64 64),(R u68 Z161 68)⟩,⟨Z1137,(R Z5390 u112 112),Z1137,Z1137⟩,⟨(R u106 Z2171 106),(R Z6492 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2942 121),(R Z7192 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4405,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z5737 u103 103) u112 112),Z1302,Z1302⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6702 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7364 u40 40),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4710,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1499,(R Z5990 u94 94),Z1499,Z1499⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,⟨Z3534,(R Z7495 u40 40),Z3534,Z3534⟩⟩,⟨⟨Z970,(R Z5197 u103 103),Z970,Z970⟩,⟨Z1818,(R Z6254 u94 94),Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7031 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3759,(R Z7666 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,(R Z7681 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z5204,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6278,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R Z7036 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z166 68),Z4167,(R Z7796 u64 64),(R u68 Z166 68)⟩,⟨Z1151,Z5396,Z1151,Z1151⟩,⟨(R u106 Z2177 106),(R Z6510 u40 40),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7199 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4420,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R Z5747 u103 103),Z1316,Z1316⟩,⟨Z2342,(R Z6728 u47 47),Z2342,Z2342⟩,⟨Z3247,(R Z7391 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4720,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6010,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2670,Z6933,Z2670,Z2670⟩,⟨Z3543,(R Z7509 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,(R (R Z7722 u40 40) u64 64),(R u65 Z26 65)⟩,⟨Z1018,(R Z5267 u103 103),Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z6330,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R (R Z2885 u40 40) u54 54) u64 64),Z7083,(R (R (R Z2885 u40 40) u54 54) u64 64),(R (R (R Z2885 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4222,(R Z7838 u40 40),(R u65 Z208 65)⟩,⟨Z1177,(R Z5533 u103 103),Z1177,Z1177⟩,⟨(R Z2212 u47 47),(R Z6554 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7242 u40 40),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4604,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),Z5815,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6800 u40 40),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3335,(R Z7422 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5081 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u91 Z1597 91),Z6066,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2695,Z6964,Z2695,Z2695⟩,⟨Z3595,(R Z7533 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R (R Z7753 u64 64) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,Z5302,Z1079,Z1079⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6378 u40 40),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2907,(R Z7128 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z301 15),(R Z4271 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),Z5560,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,(R Z6606 u40 40),Z2237,Z2237⟩,⟨(R Z3075 u64 64),(R Z7272 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4651 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5840 u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2581 u54 54),(R (R Z6871 u40 40) u47 47),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3413,(R Z7451 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z890,(R Z5142 u103 103),Z890,Z890⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6130 u94 94),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2716,Z6987,Z2716,Z2716⟩,⟨Z3651,(R Z7577 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3907,(R Z7776 u40 40),(R u4 Z149 4)⟩,⟨(R Z1123 u94 94),(R (R Z5366 u103 103) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6448 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7169 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4304,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5580,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2272 106),(R Z6666 u40 40),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4675,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1450,Z5867,Z1450,Z1450⟩,⟨Z2635,Z6906,Z2635,Z2635⟩,⟨Z3489,(R (R Z7476 u40 40) u47 47),Z3489,Z3489⟩⟩,⟨⟨(R Z942 u27 27),Z5178,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1773,(R Z6210 u40 40),Z1773,Z1773⟩,⟨(R u117 Z2744 117),(R Z7015 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,(R Z7642 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7687 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5226,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z6290 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),(R Z7050 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4172,(R Z7806 u40 40),(R u68 Z170 68)⟩,⟨Z1156,(R Z5400 u112 112),Z1156,Z1156⟩,⟨(R u106 Z2181 106),Z6526,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7209 u40 40),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z440,(R Z4530 u103 103),Z440,Z440⟩,⟨(R Z1336 u94 94),Z5791,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,(R Z6742 u40 40),Z2347,Z2347⟩,⟨Z3260,Z7398,Z3260,Z3260⟩⟩,⟨⟨(R u15 Z710 15),Z5057,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),(R Z6026 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2675,(R Z6940 u40 40),Z2675,Z2675⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R (R Z7731 u47 47) u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z5285 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u38 Z1929 38),Z6342,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2894,(R Z7092 u47 47),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z218 65),Z4233,(R Z7845 u64 64),(R u65 Z218 65)⟩,⟨Z1181,(R Z5537 u103 103),Z1181,Z1181⟩,⟨Z2221,(R Z6561 u94 94),Z2221,Z2221⟩,⟨(R u121 Z3028 121),(R Z7248 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4622 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),(R Z5820 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6820,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3351,(R Z7433 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z5085,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1640 96),(R Z6078 u40 40),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2700,(R Z6970 u64 64),Z2700,Z2700⟩,⟨Z3613,(R Z7538 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R (R Z7757 u40 40) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5307,Z1088,Z1088⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6394,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨Z2911,(R (R Z7136 u64 64) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4285 u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),Z5565,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨Z3089,(R (R Z7280 u40 40) u47 47),Z3089,Z3089⟩⟩,⟨⟨(R u68 Z587 68),(R Z4655 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5846 u112 112),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2600,(R (R Z6882 u47 47) u64 64),Z2600,Z2600⟩,⟨Z3420,(R Z7458 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z903,Z5159,Z903,Z903⟩,⟨(R u65 Z1694 65),Z6150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),(R (R Z6995 u40 40) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,Z7601,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4127,(R Z7783 u40 40),(R u4 Z154 4)⟩,⟨(R Z1127 u94 94),(R Z5372 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z7178 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4388,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R (R Z5718 u103 103) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2284 106),Z6682,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7342 u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4683,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1472 u61 61),Z5962,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2649,(R Z6911 u40 40),Z2649,Z2649⟩,⟨Z3496,(R Z7480 u47 47),Z3496,Z3496⟩⟩,⟨⟨Z950,Z5183,Z950,Z950⟩,⟨Z1799,(R Z6224 u47 47),Z1799,Z1799⟩,⟨(R u117 Z2751 117),(R Z7022 u40 40),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3733,(R (R Z7651 u64 64) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R (R Z7694 u47 47) u94 94),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z5230,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),Z7068,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4179,(R Z7819 u40 40),(R u68 Z174 68)⟩,⟨Z1162,Z5405,Z1162,Z1162⟩,⟨(R u106 Z2185 106),(R Z6537 u94 94),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2976 121),Z7220,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4542 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1340 u94 94),(R Z5798 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6763 u64 64),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u96 Z3299 96),(R Z7405 u40 40),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u15 Z717 15),Z5067,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1581 96),Z6038,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2681,(R Z6949 u94 94),Z2681,Z2681⟩,⟨Z3582,(R Z7521 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R (R Z7738 u47 47) u94 94),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z5289,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z6354,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨Z2898,(R Z7108 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u38 Z244 38),Z4240,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1198,Z5551,Z1198,Z1198⟩,⟨Z2226,(R (R Z6568 u64 64) u94 94),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7259 u40 40),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4637,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1388 91),Z5828,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6833 u40 40),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,(R Z7441 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z5107,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1650 96),Z6094,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2705,(R Z6976 u40 40),Z2705,Z2705⟩,⟨Z3635,(R (R Z7556 u40 40) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R (R Z7763 u47 47) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1101 u54 54),Z5331,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6406,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2918 57),(R Z7144 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4290,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,(R Z5569 u112 112),Z1231,Z1231⟩,⟨Z2250,Z6638,Z2250,Z2250⟩,⟨Z3097,(R Z7287 u47 47),Z3097,Z3097⟩⟩,⟨⟨Z595,(R Z4660 u112 112),Z595,Z595⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5853,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2607,(R Z6895 u40 40),Z2607,Z2607⟩,⟨Z3430,(R Z7465 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z914,Z5168,Z914,Z914⟩,⟨Z1712,(R Z6168 u64 64),Z1712,Z1712⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R Z7000 u64 64) u94 94),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩,⟨Z3684,(R Z7621 u40 40),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4146 u103 103),Z7787,(R u4 Z158 4)⟩,⟨Z1132,Z5386,Z1132,Z1132⟩,⟨(R u106 Z2166 106),(R Z6482 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2939 121),(R Z7187 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨Z1296,(R Z5729 u103 103),Z1296,Z1296⟩,⟨(R (R Z2318 u47 47) u61 61),Z6694,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3211,(R (R Z7356 u40 40) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z691 78),Z4696,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1496 u94 94),Z5978,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2661,Z6915,Z2661,Z2661⟩,⟨Z3505,(R Z7486 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z958 91),Z5189,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨(R u117 Z2786 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3741,(R Z7657 u47 47),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7706 u40 40),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5260 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z6314,Z1865,Z1865⟩,⟨Z2859,Z7077,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z186 1),Z4200,(R (R Z7834 u40 40) u47 47),(R u1 Z186 1)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨Z2189,(R (R Z6546 u40 40) u94 94),Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7232 u40 40),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4594 u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1372 91),Z5808,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6792 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3319,(R Z7410 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5074,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1588 96),Z6054,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2690,(R Z6956 u47 47),Z2690,Z2690⟩,⟨Z3587,(R Z7526 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R (R Z7745 u47 47) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5294 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6366,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨Z2903,Z7119,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z268 78),Z4250,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),Z5555,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,(R Z6592 u47 47),Z2233,Z2233⟩,⟨Z3052,Z7263,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),Z4645,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),Z5834,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6845 u47 47) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R (R Z7447 u40 40) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z882,Z5111,Z882,Z882⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6114,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2710,Z6980,Z2710,Z2710⟩,⟨Z3642,(R Z7566 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3883,(R (R Z7768 u64 64) u94 94),(R u4 Z144 4)⟩,⟨Z1114,Z5336,Z1114,Z1114⟩,⟨(R u57 Z2102 57),(R Z6426 u40 40),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R (R Z7160 u40 40) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4295,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),(R Z6654 u40 40),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3101,(R Z7297 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z632 78),(R Z4671 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1433 96),Z5859,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2611,Z6901,Z2611,Z2611⟩,⟨Z3470,Z7472,Z3470,Z3470⟩⟩,⟨⟨Z924,(R Z5173 u112 112),Z924,Z924⟩,⟨(R u106 Z1746 106),Z6190,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2740 117),(R Z7006 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3718,(R Z7632 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4162 u112 112),(R Z7791 u47 47),(R u68 Z162 68)⟩,⟨Z1138,Z5391,Z1138,Z1138⟩,⟨(R u106 Z2173 106),(R Z6493 u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),Z7193,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4407,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R Z5739 u103 103),Z1305,Z1305⟩,⟨Z2323,(R (R Z6706 u47 47) u64 64),Z2323,Z2323⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7367 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4712,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1505,Z5994,Z1505,Z1505⟩,⟨Z2666,(R Z6926 u40 40),Z2666,Z2666⟩,⟨Z3536,(R Z7500 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z973 4),Z5200,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6258,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),Z7032,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3760,(R Z7672 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R Z7682 u47 47),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z5205,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z6282 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z167 68),Z4169,(R Z7802 u64 64),(R u68 Z167 68)⟩,⟨Z1152,(R Z5397 u112 112),Z1152,Z1152⟩,⟨(R u106 Z2178 106),Z6514,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2948 57),(R Z7201 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4525 u103 103) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5749 u103 103),Z1328,Z1328⟩,⟨Z2344,(R Z6730 u64 64),Z2344,Z2344⟩,⟨Z3257,(R Z7392 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z706 15),Z4725,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,⟨Z3546,Z7510,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7726 u64 64),(R u65 Z27 65)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6334,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2890,Z7086,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z212 65),(R Z4226 u112 112),(R (R Z7839 u40 40) u64 64),(R u65 Z212 65)⟩,⟨Z1178,(R Z5534 u103 103),Z1178,Z1178⟩,⟨Z2216,(R (R Z6557 u47 47) u94 94),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7243,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4606,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),(R Z5817 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2467,(R Z6803 u47 47),Z2467,Z2467⟩,⟨Z3337,Z7425,Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5082,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1637 96),Z6070,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2696,Z6966,Z2696,Z2696⟩,⟨Z3596,Z7534,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R (R Z7754 u40 40) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,Z5303,Z1081,Z1081⟩,⟨(R (R Z2001 u40 40) u47 47),Z6382,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2908,(R (R Z7131 u40 40) u94 94),Z2908,Z2908⟩⟩,⟨⟨Z304,Z4278,Z304,Z304⟩,⟨(R u96 Z1217 96),Z5561,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2238,Z6610,Z2238,Z2238⟩,⟨Z3084,(R Z7275 u47 47),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z581 68),(R Z4652 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5842 u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R Z2582 u54 54),(R Z6872 u40 40),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3415,(R (R Z7452 u64 64) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z895,(R Z5145 u103 103),Z895,Z895⟩,⟨(R u1 Z1663 1),Z6134,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2717,(R Z6989 u47 47),Z2717,Z2717⟩,⟨Z3671,Z7586,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4122,Z7780,(R u4 Z150 4)⟩,⟨(R Z1124 u94 94),(R Z5368 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z6450,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5581,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2276,(R (R Z6669 u40 40) u64 64),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4676,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1469 u61 61),Z5870,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2639,(R Z6907 u94 94),Z2639,Z2639⟩,⟨Z3491,(R Z7477 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R Z943 u27 27),Z5179,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1782,Z6214,Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R Z7016 u40 40),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R Z7643 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7688 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z5227,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6292 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2833 117),(R Z7052 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4174,(R (R Z7807 u40 40) u64 64),(R u68 Z171 68)⟩,⟨Z1158,(R Z5402 u112 112),Z1158,Z1158⟩,⟨(R u106 Z2182 106),(R Z6530 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2955 57),(R Z7212 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4533 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1337 u94 94),Z5792,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2348,(R Z6747 u64 64),Z2348,Z2348⟩,⟨Z3263,Z7399,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z711 15),Z5059,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1573 15),(R Z6028 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩,⟨Z3568,(R Z7516 u40 40),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R Z7735 u40 40) u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5286,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1931 38),(R Z6346 u64 64),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2895,(R Z7094 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z219 65),Z4234,(R (R Z7847 u47 47) u64 64),(R u65 Z219 65)⟩,⟨Z1182,(R Z5538 u103 103),Z1182,Z1182⟩,⟨Z2222,(R Z6562 u94 94),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7251 u40 40) u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4624 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1385 91),(R Z5822 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6823 u40 40),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3352,(R Z7434 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z5087,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1641 96),Z6082,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2701,(R Z6972 u94 94),Z2701,Z2701⟩,⟨Z3620,(R Z7540 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R (R (R Z7758 u40 40) u64 64) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z5309,Z1090,Z1090⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z6398 u64 64),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2914 57),(R Z7139 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4286 u112 112),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1224,(R Z5566 u112 112),Z1224,Z1224⟩,⟨Z2242,(R Z6626 u64 64),Z2242,Z2242⟩,⟨Z3090,(R Z7281 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R u68 Z589 68),(R Z4656 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),(R Z5847 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2601,Z6884,Z2601,Z2601⟩,⟨Z3422,(R Z7460 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z908,Z5162,Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z6158 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z6996 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3680,(R Z7604 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4128,(R (R Z7784 u40 40) u47 47),(R u4 Z155 4)⟩,⟨(R Z1128 u94 94),Z5382,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6469 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z7179,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4393 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1290,(R Z5722 u103 103),Z1290,Z1290⟩,⟨(R Z2293 u112 112),(R Z6686 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7347 u40 40),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4690,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1473 u61 61),Z5966,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2658,Z6912,Z2658,Z2658⟩,⟨Z3498,(R Z7482 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u91 Z952 91),Z5184,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,Z6226,Z1805,Z1805⟩,⟨(R u117 Z2752 117),(R Z7023 u40 40),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3735,(R Z7654 u40 40),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R (R Z7696 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5231,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6306,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),Z7071,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z175,Z4186,(R Z7821 u40 40),Z175⟩,⟨Z1163,Z5407,Z1163,Z1163⟩,⟨(R u106 Z2186 106),(R Z6538 u94 94),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7224 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4544 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1368 91),(R Z5799 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6778 u64 64),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u96 Z3308 96),Z7407,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u15 Z719 15),Z5068,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1583 96),Z6042,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2683,Z6950,Z2683,Z2683⟩,⟨Z3583,(R Z7522 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R Z7739 u94 94),Z35⟩,⟨(R u117 Z1062 117),Z5291,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),Z6358,(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,⟨Z2900,(R Z7112 u40 40),Z2900,Z2900⟩⟩,⟨⟨(R Z249 u14 14),Z4242,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5552 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,Z6570,Z2228,Z2228⟩,⟨(R u121 Z3039 121),Z7260,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4638,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),Z5829,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z7442,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),(R Z5108 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1651 96),(R Z6098 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2706,Z6977,Z2706,Z2706⟩,⟨Z3637,(R Z7560 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R (R Z7765 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,Z5332,Z1103,Z1103⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6409 u94 94),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2920 57),(R Z7146 u40 40),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4291,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5571 u112 112),Z1235,Z1235⟩,⟨Z2259,Z6646,Z2259,Z2259⟩,⟨Z3098,(R Z7290 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z599,(R Z4662 u112 112),Z599,Z599⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5854,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2608,Z6896,Z2608,Z2608⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩,⟨⟨Z915,Z5169,Z915,Z915⟩,⟨(R u38 Z1724 38),Z6170,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u117 Z2737 117),(R Z7003 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,(R (R Z7622 u40 40) u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4154,(R Z7788 u47 47),(R u68 Z159 68)⟩,⟨Z1134,Z5387,Z1134,Z1134⟩,⟨(R u106 Z2167 106),Z6486,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2940 121),Z7190,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R (R Z5734 u103 103) u112 112),Z1299,Z1299⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6698 u64 64),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7359 u47 47) u94 94),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4700,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1497 u94 94),Z5982,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2662,(R Z6916 u64 64),Z2662,Z2662⟩,⟨Z3506,(R (R Z7487 u47 47) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u91 Z961 91),Z5191,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1816 u103 103),Z6250,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2805 u102 102) u126 126),Z7027,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3756,(R Z7659 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7719 u40 40),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z5261 u103 103) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R (R (R Z2880 u40 40) u54 54) u64 64),Z7078,(R (R (R Z2880 u40 40) u54 54) u64 64),(R (R (R Z2880 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4210 u103 103),(R Z7835 u40 40),(R u65 Z202 65)⟩,⟨Z1172,Z5412,Z1172,Z1172⟩,⟨Z2191,(R Z6549 u94 94),Z2191,Z2191⟩,⟨(R u57 Z3001 57),(R Z7235 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4596 u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1373 91),Z5810,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6796 u94 94),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3321,Z7411,Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z5077 u103 103),Z758,Z758⟩,⟨(R u91 Z1590 91),Z6058,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2691,Z6957,Z2691,Z2691⟩,⟨Z3589,(R Z7527 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R (R Z7747 u64 64) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5295 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1990,Z6370,Z1990,Z1990⟩,⟨Z2904,(R Z7122 u40 40),Z2904,Z2904⟩⟩,⟨⟨(R Z277 u102 102),Z4252,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1210 96),Z5556,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2234,Z6594,Z2234,Z2234⟩,⟨Z3072,(R Z7264 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),Z5836,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6847 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R Z7448 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z885,Z5112,Z885,Z885⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6122,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2713,(R Z6981 u64 64),Z2713,Z2713⟩,⟨Z3644,Z7567,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R Z7770 u40 40),(R u4 Z145 4)⟩,⟨Z1115,Z5337,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6434,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),(R Z7161 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5576,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),(R Z6658 u40 40),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3102,Z7298,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z633 78),(R Z4672 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1438 96),Z5861,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,⟨Z3471,(R Z7473 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R Z938 u27 27),(R Z5174 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1752 106),(R Z6193 u94 94),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2741 117),Z7007,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3719,(R Z7633 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4163 u112 112),Z7792,(R u68 Z163 68)⟩,⟨Z1141,Z5392,Z1141,Z1141⟩,⟨(R u106 Z2174 106),(R Z6494 u94 94),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2944 121),(R Z7196 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4410,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,(R Z5742 u103 103),Z1310,Z1310⟩,⟨Z2325,(R (R Z6708 u47 47) u64 64),Z2325,Z2325⟩,⟨Z3243,(R Z7369 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4717,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u62 Z1507 62),Z5998,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2667,(R Z6929 u47 47),Z2667,Z2667⟩,⟨Z3539,Z7501,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z976 4),(R Z5201 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6262,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2809 53),(R Z7033 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3761,(R (R Z7675 u40 40) u47 47),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z7684 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z5207,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z6284 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),Z7044,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z168 68),Z4170,(R Z7803 u40 40),(R u68 Z168 68)⟩,⟨Z1153,(R Z5398 u112 112),Z1153,Z1153⟩,⟨(R u106 Z2179 106),Z6518,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2950 57),Z7204,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4526 u103 103) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1329,(R Z5789 u112 112),Z1329,Z1329⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,⟨Z3258,(R (R Z7396 u47 47) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z707 15),Z4726,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1567 15),(R Z6018 u47 47),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2672,(R Z6936 u94 94),Z2672,Z2672⟩,⟨Z3547,(R Z7511 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7727 u47 47),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5282,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),(R Z6338 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2892,(R Z7089 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z213 65),(R Z4228 u112 112),(R (R (R Z7841 u40 40) u47 47) u64 64),(R u65 Z213 65)⟩,⟨Z1179,(R (R Z5535 u103 103) u112 112),Z1179,Z1179⟩,⟨Z2219,(R (R Z6558 u47 47) u94 94),Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R Z7245 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4612,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1379 91),(R Z5818 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6805 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3339,(R Z7428 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5083,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1638 96),Z6074,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2697,Z6967,Z2697,Z2697⟩,⟨Z3601,Z7535,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7755 u40 40) u94 94),Z88⟩,⟨Z1082,Z5304,Z1082,Z1082⟩,⟨(R (R Z2002 u40 40) u47 47),Z6386,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2909,(R Z7133 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R Z328 u79 79),Z4280,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),Z5562,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,⟨Z3086,(R Z7277 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z583 68),(R Z4653 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5843 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2585 u54 54),(R (R Z6873 u40 40) u64 64),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3417,(R Z7455 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z897,(R Z5147 u103 103),Z897,Z897⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2718,(R Z6991 u64 64),Z2718,Z2718⟩,⟨Z3672,(R Z7587 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4124,(R Z7781 u64 64),(R u4 Z152 4)⟩,⟨Z1125,(R Z5369 u103 103),Z1125,Z1125⟩,⟨(R u121 Z2123 121),(R Z6453 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7172 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4380 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,(R (R Z6670 u40 40) u64 64),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7331 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4678,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1470 u61 61),(R Z5914 u94 94),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3493,(R (R Z7478 u40 40) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u91 Z945 91),Z5180,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z7018,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3730,(R (R Z7646 u40 40) u94 94),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R (R Z7691 u40 40) u94 94),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z5228 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2834 117),(R Z7062 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4175,(R Z7811 u64 64),(R u68 Z172 68)⟩,⟨Z1160,Z5403,Z1160,Z1160⟩,⟨(R u106 Z2183 106),(R Z6532 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2974 121),Z7213,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4534 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1338,Z5793,Z1338,Z1338⟩,⟨(R u38 Z2350 38),(R Z6758 u40 40),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3295,Z7400,Z3295,Z3295⟩⟩,⟨⟨(R u15 Z713 15),Z5065,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1575 u27 27) u32 32),Z6030,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2678,(R Z6943 u47 47),Z2678,Z2678⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7736 u94 94),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5287,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1933 38),(R Z6348 u64 64),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2896,(R Z7106 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z225,Z4236,(R (R Z7850 u47 47) u64 64),Z225⟩,⟨Z1186,(R Z5539 u103 103),Z1186,Z1186⟩,⟨Z2224,(R (R Z6565 u64 64) u94 94),Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R (R Z7254 u47 47) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),Z5824,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7438 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z5104 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1642 96),Z6086,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2703,Z6973,Z2703,Z2703⟩,⟨Z3632,(R Z7545 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R (R Z7760 u47 47) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5311,Z1093,Z1093⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6400 u64 64),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2916 57),Z7140,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R Z4287 u112 112),Z334,Z334⟩,⟨(R u96 Z1226 96),(R Z5567 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2247,(R Z6630 u40 40),Z2247,Z2247⟩,⟨Z3095,(R (R Z7282 u40 40) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z590 68),(R Z4658 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),(R Z5849 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2602,Z6886,Z2602,Z2602⟩,⟨Z3424,Z7461,Z3424,Z3424⟩⟩,⟨⟨Z911,(R Z5165 u112 112),Z911,Z911⟩,⟨(R u65 Z1700 65),Z6162,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R Z6997 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3682,(R Z7619 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R Z7785 u40 40),(R u4 Z156 4)⟩,⟨Z1129,(R Z5383 u112 112),Z1129,Z1129⟩,⟨(R u106 Z2163 106),(R Z6470 u40 40),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2937 121),(R Z7182 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4394 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1293,(R (R Z5725 u103 103) u112 112),Z1293,Z1293⟩,⟨Z2295,(R Z6688 u64 64),Z2295,Z2295⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R Z7352 u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4692,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1487,Z5970,Z1487,Z1487⟩,⟨Z2659,Z6913,Z2659,Z2659⟩,⟨Z3500,(R Z7483 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z954 91),Z5186,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1813 u103 103),(R Z6232 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2780 117),(R (R Z7024 u40 40) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3738,Z7655,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7702 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5232,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R Z6309 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7072 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4190,(R (R Z7822 u40 40) u64 64),(R u1 Z176 1)⟩,⟨Z1165,Z5408,Z1165,Z1165⟩,⟨(R u106 Z2187 106),(R Z6541 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2981 121),(R Z7226 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4552 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1369 91),(R Z5801 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6787 u40 40),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7408 u47 47),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z722 15),Z5070,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6046,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2684,(R Z6953 u40 40),Z2684,Z2684⟩,⟨Z3585,(R Z7523 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R (R Z7740 u64 64) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5292 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6361 u94 94),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨Z2901,(R Z7117 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z256 78),Z4243,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1205,Z5553,Z1205,Z1205⟩,⟨Z2230,(R Z6578 u40 40),Z2230,Z2230⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7261,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4639,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),Z5831,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6839 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7443 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z859,Z5109,Z859,Z859⟩,⟨(R u96 Z1652 96),(R Z6100 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2707,Z6978,Z2707,Z2707⟩,⟨Z3639,(R Z7563 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R (R Z7766 u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z5333 u112 112),Z1105,Z1105⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R Z7151 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4293,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5572,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,(R Z6650 u64 64),Z2261,Z2261⟩,⟨Z3099,(R (R Z7291 u47 47) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z615 15),(R Z4664 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1429 91),Z5856,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2609,(R Z6898 u47 47),Z2609,Z2609⟩,⟨Z3465,(R Z7467 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z916,Z5171,Z916,Z916⟩,⟨(R Z1736 u42 42),Z6174,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2738 117),Z7004,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3688,(R Z7626 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4159,Z7789,(R u68 Z160 68)⟩,⟨Z1135,Z5389,Z1135,Z1135⟩,⟨(R u106 Z2169 106),(R Z6490 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2941 121),Z7191,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R (R Z5735 u103 103) u112 112),Z1300,Z1300⟩,⟨(R Z2320 u61 61),(R Z6700 u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7361 u64 64) u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4706,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1498 u94 94),(R Z5989 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2663,Z6917,Z2663,Z2663⟩,⟨Z3531,(R Z7488 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z966,Z5194,Z966,Z966⟩,⟨(R Z1817 u103 103),(R Z6253 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,(R Z7030 u64 64),Z2806,Z2806⟩,⟨Z3758,(R Z7661 u40 40),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R (R Z7720 u40 40) u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5263 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6322,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R (R Z2881 u54 54) u64 64),(R Z7079 u47 47),(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4218,(R (R Z7836 u40 40) u64 64),(R u65 Z206 65)⟩,⟨Z1174,Z5414,Z1174,Z1174⟩,⟨Z2198,(R Z6550 u94 94),Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R Z7237 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,Z4598,Z493,Z493⟩,⟨(R u91 Z1374 91),Z5811,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6797,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3331,Z7414,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z765 15),Z5079,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u91 Z1592 91),(R Z6061 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2693,(R Z6958 u64 64),Z2693,Z2693⟩,⟨Z3591,(R (R Z7528 u47 47) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R (R Z7748 u40 40) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z5297 u112 112),Z1070,Z1070⟩,⟨Z1996,Z6374,Z1996,Z1996⟩,⟨Z2905,Z7124,Z2905,Z2905⟩⟩,⟨⟨Z281,Z4258,Z281,Z281⟩,⟨Z1212,Z5558,Z1212,Z1212⟩,⟨Z2235,(R Z6597 u64 64),Z2235,Z2235⟩,⟨(R Z3073 u64 64),(R Z7266 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4647,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5838 u112 112),Z1394,Z1394⟩,⟨Z2560,(R Z6853 u47 47),Z2560,Z2560⟩,⟨Z3382,(R Z7449 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z887,Z5114,Z887,Z887⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6126,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2714,Z6983,Z2714,Z2714⟩,⟨Z3645,(R Z7575 u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R Z7773 u47 47),(R u4 Z146 4)⟩,⟨Z1118,Z5339,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6442,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),(R (R Z7162 u40 40) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4302,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z5577,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2270 106),(R (R Z6662 u40 40) u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3103,(R Z7301 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z634 78),Z4673,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1439 96),Z5863,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2623,Z6903,Z2623,Z2623⟩,⟨Z3472,(R Z7474 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z940,(R Z5175 u112 112),Z940,Z940⟩,⟨(R Z1761 u102 102),Z6202,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2742 117),(R Z7008 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R Z7637 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4164 u112 112),(R Z7793 u64 64),(R u68 Z164 68)⟩,⟨Z1146,Z5393,Z1146,Z1146⟩,⟨(R u106 Z2175 106),Z6502,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2945 121),Z7197,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4412,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R Z5743 u103 103),Z1311,Z1311⟩,⟨Z2334,(R Z6710 u64 64),Z2334,Z2334⟩,⟨Z3244,(R (R Z7385 u40 40) u47 47),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4718,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u62 Z1509 62),Z6002,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2668,(R Z6931 u64 64),Z2668,Z2668⟩,⟨Z3540,(R Z7502 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z978 4),Z5202,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6270 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2810 53),(R Z7034 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3762,(R Z7676 u40 40),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34819 ok34819)
