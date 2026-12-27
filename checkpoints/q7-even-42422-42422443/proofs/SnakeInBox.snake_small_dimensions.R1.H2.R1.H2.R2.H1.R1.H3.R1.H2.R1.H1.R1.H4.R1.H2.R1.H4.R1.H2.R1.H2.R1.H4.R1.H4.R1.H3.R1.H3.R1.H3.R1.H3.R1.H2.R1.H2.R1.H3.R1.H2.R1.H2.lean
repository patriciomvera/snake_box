import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s37585 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7305793436785970806798) (lf 155653)) (node (lf 7046766629) (lf 123151745499141) (lf 8191246178216592326704) (lf 7046766629)) (node (lf 130306960629901) (lf 9298239977124063477814) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 1022439171136667668) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 837764097751072812) (lf 990896381558767636) (lf 10403045515)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 963882476215369804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111830139851395718072385586) (lf 1022424879364341808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704458261) (lf 963870381587218437) (lf 6051252716781923729434) (lf 5704458261)) (node (lf 136901614280857) (lf 819754094268170292) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187843141784) (lf 1008923970718318676) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 15973728446) (lf 8191020978444014092300) (lf 15973728446) (lf 15973728446))) (node (node (lf 2214780943) (lf 1008918475643289676) (lf 990893083829141536) (lf 2214780943)) (node (lf 56630687899719) (lf 9150620987438333214772) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 8855473106447699329120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 990873291411587086) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3309929) (lf 5903633724897170210836) (lf 1335443)) (node (lf 3959791659) (lf 1035951068658057312) (lf 8560289150480558047288) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 8412643141396086767674) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177933) (lf 1022439171270885398) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 1035922481221517356) (lf 5903651740395191353366) (lf 918813498284261508)) (node (lf 1482805) (lf 918828888023990316) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1026932871938129996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564565) (lf 1022424880303865918) (lf 7852564565) (lf 7852564565))) (node (node (lf 7896026202252887867526) (lf 1135007169977434117) (lf 8191102050933888303130) (lf 7896026202252887867526)) (node (lf 2072763) (lf 9150422829054728552500) (lf 2072763) (lf 2072763)) (node (lf 53332690034767) (lf 1135030259721961556) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 8191048000041778364428) (lf 3514795) (lf 3514795))) (node (node (lf 10551960966120767406094) (lf 113255738097669) (lf 990906277968871456) (lf 10551960966120767406094)) (node (lf 4899528773) (lf 918834385179476022) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 1022399588180606988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 6493947546356924235790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3473779) (lf 8191048004439824875540) (lf 319495)) (node (lf 11611234469) (lf 1080990363466727526) (lf 999920076843630662) (lf 11611234469)) (node (lf 8781650092566125265038) (lf 8486466146488078221370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1044959918455324698) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 918833285130780677) (lf 8191075027137100775446) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1035922479140995116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 113255738146894) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 124809335406672) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 963872583899070522) (lf 990899680496353306) (lf 12416393367)) (node (lf 12819325111) (lf 8855364995867386429492) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 8412724221582542372950) (lf 6510338137) (lf 6510338137)) (node (lf 3277079) (lf 7010510422517748121612) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 117656670355540) (lf 8560172045895129923620) (lf 11476983971)) (node (lf 15638012101) (lf 100061598613558) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1022399588314824718) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539277) (lf 6125057700878335901710) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253509) (lf 3244417) (lf 8560027921910960783380) (lf 1253509)) (node (lf 11142328850567661961254) (lf 7896017206044386557996) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 123709085573321) (lf 8855464078357723643962) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 1022421580024102948) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1035926877187244037) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 855785096552530086) (lf 9150593961442522431532) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526963769429) (lf 1080977167783510094) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905573990584) (lf 7674485122781442850828) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12483518610) (lf 1116994970222804997) (lf 7674584212968361459744) (lf 12483518610)) (node (lf 14161600707) (lf 9298122882434240004148) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1080987063388209242) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 990900779068473356) (lf 3457325) (lf 3457325))) (node (node (lf 6912548903) (lf 138547391594580) (lf 7674701309857208188966) (lf 6912548903)) (node (lf 44535388872717) (lf 1080963973643976758) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 1022399588717477908) (lf 893003) (lf 893003)) (node (lf 3539285) (lf 7969786151448175050766) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 126450683035653) (lf 1044956071641022512) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 7896125300132025040954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 1022407285433204758) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 927836090164428844) (lf 990899680093700116) (lf 13624369291)) (node (lf 3557187603) (lf 837764094328520748) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 1035940071327039564) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1022435874480783408) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 1008906378532012037) (lf 7010483408616565243930) (lf 810731505810817156)) (node (lf 1531963) (lf 8855256909476329340980) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 1117010363385823316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389533793) (lf 7674521151578461880332) (lf 8389533793) (lf 8389533793))) (node (node (lf 6375612431) (lf 1035940073407561804) (lf 8191210140623480274976) (lf 6375612431)) (node (lf 98530627489893313900199942) (lf 7527109351664846848054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 9298240000213807661152) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 5903633721598635327502) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3457387) (lf 7969669061156398088212) (lf 1089541)) (node (lf 12550774955) (lf 1035953265466703877) (lf 999920076306759742) (lf 12550774955)) (node (lf 122609573945543) (lf 9298086856935755857978) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676909) (lf 1022408385213284378) (lf 15906676909) (lf 15906676909))) (node (node (lf 647183) (lf 1116987273641295877) (lf 7674539171474529533974) (lf 647183)) (node (lf 64324987297813) (lf 9150503889449974857772) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 1135019264605634636) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 1022431477776384068) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 918836583665713157) (lf 8191147086930162090010) (lf 1677910037)) (node (lf 2072757) (lf 7896125296833490157620) (lf 2072757) (lf 2072757)) (node (lf 6510338127) (lf 1135032458745249876) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 6789122472035066576908) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613441822734) (lf 1026933973664432206) (lf 8191327234213792120864) (lf 10551960982613441822734)) (node (lf 5436416069) (lf 8412634131997808754742) (lf 5436416069) (lf 5436416069)) (node (lf 1071983720075411622) (lf 1022407284762116108) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293509) (lf 990876589946519566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3375481) (lf 6789122476433113088020) (lf 1368199)) (node (lf 11879686285) (lf 1135033558861054054) (lf 999920077514719312) (lf 11879686285)) (node (lf 62127843434573) (lf 1008908577555562554) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1022418281220735008) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 927840488345157684) (lf 7305658333195195957270) (lf 82209907429036952849072140)) (node (lf 34638441930775) (lf 8265105209906579554348) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 1080977167783460942) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440164409) (lf 124809335472216) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563877013) (lf 1008908577555300357) (lf 7969930273233320935450) (lf 14563877013)) (node (lf 12819308721) (lf 98962086985780) (lf 12819308721) (lf 12819308721)) (node (lf 6510288977) (lf 8486529212276024311894) (lf 6510288977) (lf 6510288977)) (node (lf 3473693) (lf 7231916387398939181068) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 123154228576340) (lf 1044956070835716132) (lf 1351717)) (node (lf 1663051) (lf 1080963973643927606) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1022408384407977998) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490127) (lf 8560027918612425900046) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384593) (lf 94567060045829) (lf 7305658332095684329492) (lf 1384593)) (node (lf 11142328850567259275278) (lf 9150395803058917769260) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 123709085556937) (lf 9150620990736868098106) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 124809335046180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 1116991671687872517) (lf 7969849206241004863510) (lf 10403094675)) (node (lf 855784546461073558) (lf 9150611975841031946284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048137830297584074776) (lf 9150593980134220103758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 8559928838321111941132) (lf 1007707) (lf 1007707))) (node (node (lf 2214813717) (lf 1135009369605242938) (lf 7010510433512864399392) (lf 2214813717)) (node (lf 55530505183301) (lf 1080962874132348980) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 1080989262411497562) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408175) (lf 990910674673270796) (lf 3408175) (lf 3408175))) (node (node (lf 819747502366670982) (lf 117656670388310) (lf 8560289140584953397286) (lf 819747502366670982)) (node (lf 12249124497688531386380) (lf 8486511180285328752694) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1022407285298987028) (lf 811083) (lf 811083)) (node (lf 3473751) (lf 7010591488410552565774) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 8191291195521168441358) (lf 1597573)) (node (lf 11879653541) (lf 136347495645189) (lf 7674728341350577111096) (lf 11879653541)) (node (lf 44535523139655) (lf 8486421110491804434490) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501029) (lf 855766399216762902) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167489035) (lf 963864887183458348) (lf 7969930269934786052116) (lf 5167489035)) (node (lf 12550840499) (lf 8412553061706957799468) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 963882476483821644) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1022421581366280248) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1026920779524898870) (lf 990879889286758426) (lf 5838675991)) (node (lf 11585104749883086422042) (lf 7600896326860307644468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553499295948) (lf 126450683035732) (lf 138553499295948) (lf 138553499295948)) (node (lf 211114555015264) (lf 6125012663782550487052) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 6375563287) (lf 1117004866700378188) (lf 990899680899006496) (lf 6375563287)) (node (lf 127008023060679) (lf 837769592289312822) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 9298240002412830916708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326265) (lf 7674521152677973508110) (lf 3326265) (lf 3326265)))) (node (node (node (lf 565253) (lf 3408241) (lf 6125012668180596998164) (lf 565253)) (node (lf 26941055082509) (lf 1080989263820882020) (lf 8560181070686570725444) (lf 26941055082509)) (node (lf 131405666967695) (lf 1026922976333430842) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 1022424877887946778) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113259295359110) (lf 1135001673023848492) (lf 8559982887014198624278) (lf 113259295359110)) (node (lf 11363716796102272647188) (lf 8412643133699505373228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641372183) (lf 9150593979034708475980) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1044959921273897028) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 927843783054671877) (lf 7969822186842263846938) (lf 2214797333)) (node (lf 1564735) (lf 8486421107193269551156) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1117024657037197396) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 7969714092754625363980) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 1080977169192976462) (lf 8560289137286418513952) (lf 6509830161)) (node (lf 7047094345) (lf 927841584434233398) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 1022424876948422668) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 6493974567954688507918) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598033) (lf 3375485) (lf 990879888884105236) (lf 598033)) (node (lf 8707655931444491223180) (lf 1135039055815114759) (lf 1044956074325377112) (lf 8707655931444491223180)) (node (lf 62127843434513) (lf 1116994970223067194) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 1022431475360464928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 7010555464011580047382) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 9150548925446248644652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 8265105228598277226574) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8120901689) (lf 127558584336488) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 1026922976333217797) (lf 990910675612794906) (lf 1269787)) (node (lf 1515681) (lf 1080962874132299828) (lf 1515681) (lf 1515681)) (node (lf 12986944728738332016672) (lf 8855473100950141190230) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490079) (lf 8560081960708442816524) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 126450682986501) (lf 7674638259462424887334) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 8412679167994082541622) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 1022425976594284558) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260753) (lf 7969741115451901263886) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646761) (lf 138547391594503) (lf 7305703368091958116372) (lf 1646761)) (node (lf 11216124826914660876304) (lf 7600878308063751618604) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 9298276008120105762874) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 1022421580158320678) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 837769590141796357) (lf 990900779739562006) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 9298194935630231552044) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 9298185947122674466894) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549869) (lf 6493920523659648335884) (lf 16980549869) (lf 16980549869))) (node (node (lf 156132798840852) (lf 112159112200268) (lf 7305703374689027883040) (lf 156132798840852)) (node (lf 97926681115941660810297348) (lf 8486511179185817124916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1117019159478976602) (lf 843875) (lf 843875)) (node (lf 3522863) (lf 5534689832924518449166) (lf 3522863) (lf 3522863))) (node (node (lf 1035927981061849222) (lf 1026938371845161046) (lf 990896383437815856) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 8486529194683838267446) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1022418280415428628) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 8560117990604973473806) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 999920073085534222) (lf 1597575)) (node (lf 15637815465) (lf 1026943867054456837) (lf 990906279579484216) (lf 15637815465)) (node (lf 43435743043599) (lf 927843783457488954) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 1022435872735952918) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 1008900883457245228) (lf 990910675210141716) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 9297996777246626889772) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8855401037858544992332) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 120958627897400) (lf 8121131061) (lf 8121131061))) (node (node (lf 118207768879251) (lf 1080963975053443126) (lf 990882088310046746) (lf 118207768879251)) (node (lf 12550758555) (lf 8264979113515059462196) (lf 12550758555) (lf 12550758555)) (node (lf 16913244364) (lf 1026943867054456916) (lf 16913244364) (lf 16913244364)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 4228046863) (lf 113255335444485) (lf 990900780410650656) (lf 4228046863)) (node (lf 8486466154191170060422) (lf 8855274924974350483510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427854647335) (lf 9298276032309361573990) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473723) (lf 8559964868217642598414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3506545) (lf 7305604288900155785236) (lf 1613957)) (node (lf 11068532859376786292748) (lf 1135032458745249797) (lf 8560262135479863541828) (lf 11068532859376786292748)) (node (lf 8781650092566125297862) (lf 1135009369000935482) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 925807) (lf 1022435873004388378) (lf 925807) (lf 925807))) (node (node (lf 3288473615) (lf 819754097288069172) (lf 7010483406417541988374) (lf 3288473615)) (node (lf 12416622757) (lf 963864884029325356) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215052822) (lf 9150611993433217990732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 124809335324742) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 102263507550266) (lf 7969849208440028119066) (lf 5972959257)) (node (lf 516151) (lf 927840485325258804) (lf 516151) (lf 516151)) (node (lf 14967038159) (lf 1035945568885227606) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 6125057699778824273932) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1135020364117164037) (lf 6789194542823244169252) (lf 2617548835)) (node (lf 14564270279) (lf 8855364996966898057270) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 124809334849548) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 7969714093854136991758) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3473789) (lf 7231862348601457147924) (lf 1253511)) (node (lf 4228259855) (lf 6862999537914772619308) (lf 4228259855) (lf 4228259855)) (node (lf 101553901350691461298454544) (lf 8855446063959214129210) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 1022408385884373028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1008905281503756340) (lf 8191147084731138834454) (lf 11879587985)) (node (lf 105015777091735) (lf 1080958476085837868) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 9150548944137946316878) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 6124958620587021942796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107127819) (lf 1035930177937129530) (lf 1044956070164627482) (lf 6107127819)) (node (lf 4765294659) (lf 8412679166894570913844) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 9298239994716249522262) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 990896381021896716) (lf 3309863) (lf 3309863))) (node (node (lf 8412526037914533249156) (lf 136347495596037) (lf 7969822193439333613606) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 9298122883533751631926) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 1022435872199081998) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391829) (lf 7010555459613533536270) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597722763) (lf 819749699107340332) (lf 8560081965106489327636) (lf 9597722763)) (node (lf 132503030833297) (lf 8264961094718503436332) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265082710607389065360) (lf 8412643151291691417676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 124809335062566) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 927841584031383557) (lf 8560262110191096102934) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 7527091336166825705524) (lf 12416639145) (lf 12416639145)) (node (lf 1117015867454570696) (lf 9150666037728258162766) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16040845503) (lf 7305577262904345001996) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214813719) (lf 963882479503720524) (lf 8560081971703559094304) (lf 2214813719)) (node (lf 1026930679425286276) (lf 8486529193584326639668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 1135043453861691482) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 6493920524759159963662) (lf 3391797) (lf 3391797))) (node (node (lf 3825541159) (lf 1080981567239487574) (lf 990899681972748336) (lf 3825541159)) (node (lf 130306960662733) (lf 8855473083357955145782) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 1022431474555158548) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 7969849201842958352398) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 7674728318260832927758) (lf 548869)) (node (lf 3825606697) (lf 123154228576346) (lf 8560181059691454447664) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 9298276005921082507318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 1044959918052671508) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 918828887084204037) (lf 7305793440084505690132) (lf 11476787339)) (node (lf 3691421747) (lf 9297978762848117375020) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 112156226519116) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1022425978875985968) (lf 2007267) (lf 2007267))) (node (node (lf 5704687637) (lf 963870384741597238) (lf 6125039693076896153626) (lf 5704687637)) (node (lf 16711622825) (lf 8264961099116549947444) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 1026938369496236116) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 15973728446) (lf 8559955859918876213260) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228128791) (lf 1026932871938015237) (lf 7674701306558673305632) (lf 4228128791)) (node (lf 47834057990211) (lf 9298194940028278063156) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598382910851810972958756) (lf 9150621011627589025888) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408183) (lf 8191020979543525720078) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3359083) (lf 6789077440436839301140) (lf 1597587)) (node (lf 352291) (lf 1080987064797626464) (lf 7969930293024530235454) (lf 352291)) (node (lf 100949364644899552838074382) (lf 8486430117691059191866) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 1044959918186889238) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891447050372) (lf 1035922481355735084) (lf 6125012669280108625942) (lf 918828891447050372)) (node (lf 31339638579221) (lf 8265060173910305767468) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308434414017740820) (lf 1035940071327088716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564533) (lf 1022431477373730878) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870386017198214) (lf 1135007170581987382) (lf 7010555466210603302938) (lf 963870386017198214)) (node (lf 16980074677) (lf 9297996781644673400884) (lf 16980074677) (lf 16980074677)) (node (lf 6510338139) (lf 1035953265466703956) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 8559982881516640485388) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844508694) (lf 113258623877198) (lf 8191291205416773091360) (lf 10551960982613844508694)) (node (lf 5436416071) (lf 7896125297933001785398) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999238) (lf 693631315072991244) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3195205) (lf 7010456380421731205134) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3506547) (lf 8559982885914686996500) (lf 581639)) (node (lf 11611234445) (lf 1117019159478976517) (lf 8560289158177139441734) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 8855401027962940342330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 1022407286104293408) (lf 1974511) (lf 1974511))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 8560009908611962896406) (lf 3288604689)) (node (lf 1499191) (lf 1080958476085788716) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1008919572671791182) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147497) (lf 1022439175163199568) (lf 8121147497) (lf 8121147497))) (node (node (lf 14563877015) (lf 102260621656069) (lf 990900780007997466) (lf 14563877015)) (node (lf 1564857) (lf 9150512901047276126260) (lf 1564857) (lf 1564857)) (node (lf 53332690018337) (lf 8486511197877514797142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 990883186882166796) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 6040485893) (lf 990906278237306916) (lf 12013854883)) (node (lf 14564335817) (lf 1008906378532257846) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 1022401787338113038) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408207) (lf 7010501416418004992014) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384581) (lf 3277185) (lf 6494001592850987663380) (lf 1384581)) (node (lf 11142328842870677880846) (lf 810742496966901804) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 132505178595529) (lf 9150611983537613340730) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1022424878559035428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 1035926879268028468) (lf 990893083158052886) (lf 1812127763)) (node (lf 855785096552530070) (lf 9298167914032467279916) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526426865689) (lf 1117005965339344974) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121530463204868280) (lf 7969633027961332547596) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12483518602) (lf 1116994971095728186) (lf 990882088712699936) (lf 12483518602)) (node (lf 8338874188302428700867) (lf 1008905279020679220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1117015860944044122) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 990906276626694156) (lf 3506477) (lf 3506477))) (node (node (lf 6912663591) (lf 138546787287047) (lf 7969849215037097885734) (lf 6912663591)) (node (lf 59928551661581) (lf 1116992771199811638) (lf 59928551661581) (lf 59928551661581)) (node (lf 892971) (lf 693635713119502356) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 990888684574605326) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7969885230639977381902) (lf 1138821)) (node (lf 11879653543) (lf 126452763508826) (lf 8560289146082511536176) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 918836584605384762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 1022408384944848918) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 94563637493765) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 7896044227642150830124) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 1080976068271833164) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 124809335144496) (lf 1859763) (lf 1859763))) (node (node (lf 98966046916740) (lf 1008906381015384118) (lf 7305631313796454940698) (lf 98966046916740)) (node (lf 11585104751532957909034) (lf 9150404814656219037748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 1135024762163740756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121098337) (lf 7969669056758351577100) (lf 8121098337) (lf 8121098337))) (node (node (lf 6375858209) (lf 1080976068271767557) (lf 8560145022098342395936) (lf 6375858209)) (node (lf 98531217785703672605851654) (lf 7600896327959819272246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 9298276029010826690656) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227961) (lf 6493929531958414721038) (lf 3227961) (lf 3227961)))) (node (node (node (lf 106501) (lf 3506539) (lf 990874391325884436) (lf 106501)) (node (lf 12550758563) (lf 1035953267547095140) (lf 1044956072580546622) (lf 12550758563)) (node (lf 114912858267791) (lf 963872580610719802) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 1022413882771505178) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 1116987274514333740) (lf 7969687076654419230742) (lf 79174434898054)) (node (lf 11363716797751741530148) (lf 927836086876094508) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 65427317923927) (lf 8412724216084984234060) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712114357) (lf 1022435875822960708) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797335) (lf 918836587491065914) (lf 8560081968405024210970) (lf 2214797335)) (node (lf 2072749) (lf 918833286070501428) (lf 2072749) (lf 2072749)) (node (lf 52232909938767) (lf 1080990361923141716) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7010483400919983849484) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1035941170838618117) (lf 8560262115688654241824) (lf 1318945)) (node (lf 5973286981) (lf 8855355989767643299894) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 1022408384273760268) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 8191048001141289992206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7010483405318030360596) (lf 1630343)) (node (lf 11611185293) (lf 1135033558995271782) (lf 1044956073788506192) (lf 11611185293)) (node (lf 53331750412361) (lf 1026922976333479994) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958095) (lf 1022421579755667488) (lf 1958095) (lf 1958095))) (node (node (lf 9731956877) (lf 98961684070405) (lf 7674593214670058078230) (lf 9731956877)) (node (lf 31339772698647) (lf 8412679162496524402732) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1117005965339295822) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131097) (lf 1022439175700070488) (lf 8121131097) (lf 8121131097))) (node (node (lf 12416458905) (lf 1008908580038639674) (lf 990906277566218266) (lf 12416458905)) (node (lf 12819308705) (lf 1008905279020630068) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 8855464093750886432854) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 7674638245168773726220) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338083) (lf 123154362794068) (lf 8560289139485441769508) (lf 29140078338083)) (node (lf 5302231115) (lf 1116992771199762486) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1022413881966198798) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178833) (lf 7010510423617259749390) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646737) (lf 112159246352389) (lf 990883187419037716) (lf 1646737)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 9298194943326812946490) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 1044959919126413348) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 1116991672560844852) (lf 990896381692985366) (lf 12013707411)) (node (lf 1515577) (lf 9298185928430976794668) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 9298167932724164952142) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007675) (lf 5903624713299868942348) (lf 1007675) (lf 1007675))) (node (node (lf 2214813709) (lf 1135009369739460666) (lf 990883188224344096) (lf 2214813709)) (node (lf 55531042086981) (lf 1116991671688183860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 1117018059967332442) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440943) (lf 999920072951316492) (lf 3440943) (lf 3440943))) (node (node (lf 1035920284480454790) (lf 1008923973201428566) (lf 990893084902883376) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 8855446061760190873654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 1022408384810631188) (lf 811051) (lf 811051)) (node (lf 3490135) (lf 7305739393590442262542) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 8560226076996030562318) (lf 1138823)) (node (lf 12416524453) (lf 136348368306266) (lf 7969885253729721565240) (lf 12416524453)) (node (lf 52232238784583) (lf 8855355991966666555450) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 1022424877619511318) (lf 7315693645) (lf 7315693645))) (node (node (lf 3020038157) (lf 94564040146949) (lf 990906277163565076) (lf 3020038157)) (node (lf 12148170915) (lf 8486340038001930223660) (lf 12148170915) (lf 12148170915)) (node (lf 117661905731730) (lf 8265105227498765598796) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389599349) (lf 1022424879901212728) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838659603) (lf 1035927976698888197) (lf 8191075029336124031002) (lf 5838659603)) (node (lf 94905178124557991190806554) (lf 837768492375031860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15034196172) (lf 131948912263252) (lf 15034196172) (lf 15034196172)) (node (lf 211114554949728) (lf 6493947545257412608012) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 4228079631) (lf 1135019264605519877) (lf 8560172043696106668064) (lf 4228079631)) (node (lf 127008023109831) (lf 8264979114614571089974) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 9298276031209849946212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 7969669057857863204878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3441009) (lf 6493947549655459119124) (lf 1155205)) (node (lf 11068262641749675245580) (lf 1080989262411497479) (lf 990906280384790596) (lf 11068262641749675245580)) (node (lf 122609439694991) (lf 1035930175722389562) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 1022425977399590938) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1135001673158066220) (lf 6125039690877872898070) (lf 1187857)) (node (lf 11363716797751741415444) (lf 8855364991469339918380) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038939215151174) (lf 9298167931624653324364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982748852) (lf 1044942873944719428) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3825410069) (lf 927843786745823290) (lf 990893083426488346) (lf 3825410069)) (node (lf 4228341815) (lf 8855355988668131672116) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162959) (lf 1135039055815114836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522827) (lf 990879888347234316) (lf 3522827) (lf 3522827))) (node (node (lf 15100813465) (lf 1080977169327194190) (lf 7010510435711887654948) (lf 15100813465)) (node (lf 7047159881) (lf 7896134305132256542774) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 1022425976460066828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 7010483402019495477262) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 8191075026037589147668) (lf 79791760605869320014184452)) (node (lf 3288686631) (lf 1135043453861691397) (lf 8560289168072744091736) (lf 3288686631)) (node (lf 62128917192781) (lf 1135009369000984634) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194609) (lf 1022435873407041568) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805715085) (lf 98962086723589) (lf 7674638250666331865110) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 9298122878036193493036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962077846) (lf 8412679181188222074958) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 66527500640313) (lf 5460875833932270125068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 483355) (lf 1026922978548154426) (lf 8191327230915257237530) (lf 483355)) (node (lf 1450145) (lf 1116991671688134708) (lf 1450145) (lf 1450145)) (node (lf 123710025212121) (lf 9150621006130030886998) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522847) (lf 990893082486964236) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 126452763508820) (lf 990888686185218086) (lf 125906229502117)) (node (lf 13758980291) (lf 8486466144289054965814) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063176) (lf 936826794463068174) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293521) (lf 990883187016384526) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7379454317793767374980) (lf 810742494416699397) (lf 7674638249566820237332) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 819749695819005996) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353737) (lf 927853679062138956) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 1022424878693253158) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 837769595174993974) (lf 990906277297782806) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 9150666019036560490540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 8855473096552094679118) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549853) (lf 6789068428839538032652) (lf 16980549853) (lf 16980549853))) (node (node (lf 156132798840844) (lf 112155823800327) (lf 7674638256163890004000) (lf 156132798840844)) (node (lf 125907840311491) (lf 8855446060660679245876) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1135033558256894042) (lf 1876195) (lf 1876195)) (node (lf 3260721) (lf 5682263785514463297550) (lf 3260721) (lf 3260721))) (node (node (lf 1384489) (lf 1035945568885194757) (lf 8560145030894435418160) (lf 1384489)) (node (lf 121509793849485) (lf 8855464076158700388406) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 855765299705135124) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 7231979438893234110478) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1044956069359321102) (lf 1204363)) (node (lf 15637881001) (lf 1026943869269082208) (lf 990910677626060856) (lf 15637881001)) (node (lf 52232104501263) (lf 7896134307331279798330) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 120956346195990) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 1026915279751708677) (lf 8560262109091584475156) (lf 112711552835723)) (node (lf 12550824099) (lf 7600977387255553949740) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 9150548943038434689100) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566565) (lf 124809335210040) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782145171) (lf 1080963973643681799) (lf 8191093043734633545754) (lf 118209782145171)) (node (lf 855786745484361882) (lf 8412553066105004310580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138553499295948) (lf 1035951066443415636) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 7674539165976971395084) (lf 3416479) (lf 3416479))) (node (node (lf 6375530511) (lf 113258623828046) (lf 8191246169420499304480) (lf 6375530511)) (node (lf 8486466157489772093574) (lf 9150422830154240180278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 9298276037806919712880) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 5903651735997144842254) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3359091) (lf 7674539170375017906196) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1135032459349426276) (lf 8560289157077627813956) (lf 11068532857727317475340)) (node (lf 8191291231262545068174) (lf 963872580879171642) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 120956614631450) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 837768490630152197) (lf 7674566193072293806102) (lf 5435957263)) (node (lf 12416622741) (lf 94564040474668) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038389123694614) (lf 8855473095452583051340) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 1022439174492110918) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 102263641767994) (lf 990896381961420826) (lf 5973155865)) (node (lf 12819325111) (lf 8265069185507607035956) (lf 12819325111) (lf 12819325111)) (node (lf 123160269340878) (lf 1080981565830021206) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408145) (lf 990882087370522636) (lf 3408145) (lf 3408145))) (node (node (lf 11208532131) (lf 1135020364721520718) (lf 990888686051000356) (lf 11208532131)) (node (lf 15638012103) (lf 9150512902146787754038) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 1022439170599796748) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440973) (lf 990879888481452046) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 3506557) (lf 7305649324896429572116) (lf 1384583)) (node (lf 4228210727) (lf 7527082324569524437036) (lf 4228210727) (lf 4228210727)) (node (lf 101553901350691461164236816) (lf 9150593969139103825978) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7583965233) (lf 747687706351681572) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 1008905281637974068) (lf 8560081966206000955414) (lf 14027071633)) (node (lf 101717107859607) (lf 1116987273641672748) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 9298122896727891165262) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 6493893502061884063756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6107389979) (lf 1080966172666970117) (lf 8560289133987883630618) (lf 6107389979)) (node (lf 13356277955) (lf 8486466143189543338036) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 9298276023513268551766) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 7674728317161321299980) (lf 3375405) (lf 3375405))) (node (node (lf 8412526040113556504708) (lf 136348368306260) (lf 990893084231794726) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1008906378532306998) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 124809334865934) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424597) (lf 7231916388498450808846) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10403029131) (lf 819749699241558060) (lf 990893083023835156) (lf 10403029131)) (node (lf 16174686377) (lf 8412535047308448284716) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 8486430127586663841868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 1044959919260631078) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 927841587722567734) (lf 999920073622405142) (lf 1220629)) (node (lf 12416639129) (lf 7600878312461798129716) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 9298239990318203011150) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1949918) (lf 7674512144379207122956) (lf 1949918) (lf 1949918))) (node (node (lf 2214813711) (lf 112156226453509) (lf 7010591498306157215776) (lf 2214813711)) (node (lf 1026932878448541828) (lf 8855464075059188760628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 8486529217773582450784) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7010429358823966933006) (lf 3424565) (lf 3424565))) (node (node (lf 7046766631) (lf 1117010363385823237) (lf 8191237171017337569328) (lf 7046766631)) (node (lf 121510062301325) (lf 9150620988537844842550) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 1022435872601735188) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 990896381156114446) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 8191237152325639897102) (lf 286739)) (node (lf 7046832169) (lf 125351037190149) (lf 990906279042613296) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 7600977394952135344186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986468854513834) (lf 1022401787874983958) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13624270987) (lf 918828890909671468) (lf 7674728321559367811092) (lf 13624270987)) (node (lf 3959857203) (lf 7527109346167288709164) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1008918473160163404) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 936845486160740400) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 100061598367749) (lf 6493974574551758274586) (lf 810731505810817156)) (node (lf 16711622809) (lf 8412535051706494795828) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844703002698) (lf 1035945568885194836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8389599345) (lf 5682272791614206427148) (lf 8389599345) (lf 8389599345))) (node (node (lf 6375612439) (lf 1026932874152804428) (lf 7969849211738563002400) (lf 6375612439)) (node (lf 56630687883331) (lf 9150666023434607001652) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 9298194964217533874272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 8559955861018387841038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3391851) (lf 7010438369321756573716) (lf 1597603)) (node (lf 483371) (lf 1135030259721961477) (lf 8560226103384309628990) (lf 483371)) (node (lf 122609573945547) (lf 8855364999165921312826) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484325) (lf 1022405086678351898) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891648401540) (lf 1080958476085460997) (lf 6493947550754970746902) (lf 918828891648401540)) (node (lf 29140480991253) (lf 8486421102795223040044) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486509076) (lf 1080976068271882316) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852433461) (lf 120959030550590) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870385950048390) (lf 1135007169977434119) (lf 7674638252865355120666) (lf 963870385950048390)) (node (lf 16980074669) (lf 7600977391653600460852) (lf 16980074669) (lf 16980074669)) (node (lf 53332690001999) (lf 1080989262411497556) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844508686) (lf 1008919575154917454) (lf 8560226086891635212320) (lf 10551960982613844508686)) (node (lf 5973286983) (lf 918834385582129206) (lf 5973286983) (lf 5973286983)) (node (lf 1071984270166999206) (lf 1022401787203895308) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3227973) (lf 7674539167076483022862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3539315) (lf 6125039689778361270292) (lf 1171591)) (node (lf 11879686309) (lf 1117019160351539302) (lf 990910679236673616) (lf 11879686309)) (node (lf 1712209) (lf 9150548933142830039098) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1022408385615937568) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 927840484519739397) (lf 6125057705276382412822) (lf 5436088337)) (node (lf 31339772796967) (lf 1116987273641623596) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1026933971449708622) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147481) (lf 1044959922079203408) (lf 8121147481) (lf 8121147481))) (node (node (lf 10805780629) (lf 102263507599418) (lf 8191246166121964421146) (lf 10805780629)) (node (lf 1564849) (lf 9298086853637220974644) (lf 1564849) (lf 1564849)) (node (lf 6510338129) (lf 8855446079352376918102) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 8560036924712169029644) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 8926216276) (lf 8560226089090658467876) (lf 12013887651)) (node (lf 15638077641) (lf 1026920777310175286) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 1022405085873045518) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440975) (lf 7674584203072756809742) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646725) (lf 3309953) (lf 7010510426915794632724) (lf 1646725)) (node (lf 11142328850567661961230) (lf 8264952087519248678956) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 132506252353743) (lf 9298185936127558189114) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 1022425978070679588) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422773267) (lf 1080962874132037637) (lf 8191183113528157863958) (lf 3422773267)) (node (lf 828762948696850582) (lf 8486529189186280128556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103971162662587912732344344) (lf 1135020364117262414) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904768684216) (lf 990869992742436876) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 102264984453258) (lf 1116994971229945914) (lf 6494001599448057430048) (lf 102264984453258)) (node (lf 1613893) (lf 1026919677798596660) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1135030259721961562) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 8191291194421656813580) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120682653817520134) (lf 138547525812308) (lf 990896382766727206) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 1135007169977729078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 1022401787740766228) (lf 909387) (lf 909387)) (node (lf 3408215) (lf 8191147080333092323342) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 8191246159524894654478) (lf 1204357)) (node (lf 12416524455) (lf 131948912263173) (lf 7674701319752812838968) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 8265060181606887161914) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 1022413882503069718) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 94566926155820) (lf 7674737328758622568468) (lf 1155085)) (node (lf 3691405347) (lf 837764094731173932) (lf 3691405347) (lf 3691405347)) (node (lf 6107586579) (lf 1117004865827668044) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1022439173015715888) (lf 1728691) (lf 1728691))) (node (node (lf 98966248267908) (lf 1008906381149601846) (lf 7674566195271317061658) (lf 98966248267908)) (node (lf 11585104751532957909018) (lf 9297978767246163886132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 123151745499220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1729450434685173856) (lf 990874390789013516) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 1812127759) (lf 1080976069681348684) (lf 7305793446681575456800) (lf 1812127759)) (node (lf 98531217821732469624815622) (lf 837769591886659638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 9150621013826612281444) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 7010438366023221690382) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3539307) (lf 5903651739295679725588) (lf 172037)) (node (lf 837764100167843978) (lf 1035953267681312868) (lf 7674737355146901635140) (lf 837764100167843978)) (node (lf 131406606508239) (lf 102260621869114) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484269) (lf 828747000475746330) (lf 16980484269) (lf 16980484269))) (node (node (lf 927820697673220230) (lf 1116987274648551468) (lf 990876590483390486) (lf 927820697673220230)) (node (lf 11363716797751741530132) (lf 7896134299634698403884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775720983) (lf 8486511192379956658252) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 124809335308356) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 918836583665713159) (lf 7010591495007622332442) (lf 3825410071)) (node (lf 16980025517) (lf 8265060178308352278580) (lf 16980025517) (lf 16980025517)) (node (lf 6376087639) (lf 1117019159478976596) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 7231844329804901122060) (lf 3260681) (lf 3260681))) (node (node (lf 794657) (lf 1035941172919189582) (lf 999920074293493792) (lf 794657)) (node (lf 7047028805) (lf 9150503894947532996662) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 1022413881831981068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 8559982882616152113166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3187075) (lf 7674566191972782178324) (lf 204817)) (node (lf 15906218149) (lf 1135039055815114757) (lf 8560289163674697580624) (lf 15906218149)) (node (lf 62127843434569) (lf 1035930175722438714) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1022424878290599968) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 98964972666932) (lf 990883187553255446) (lf 10805715087)) (node (lf 30239992635415) (lf 8486466138791496826924) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176198) (lf 1135020364117213262) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8121032793) (lf 1044959922616074328) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942553) (lf 1008908577555300359) (lf 8191291202118238208026) (lf 14563942553)) (node (lf 12819243169) (lf 1026919677798547508) (lf 12819243169) (lf 12819243169)) (node (lf 6510288929) (lf 9150611998930776129622) (lf 6510288929) (lf 6510288929)) (node (lf 3522845) (lf 990888684440387596) (lf 3522845) (lf 3522845))) (node (node (lf 55528894275619) (lf 125351037140997) (lf 6789194543922755797030) (lf 55528894275619)) (node (lf 6107537483) (lf 1135007169977679926) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899561) (lf 1022418280012775438) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211601) (lf 7305658328797149446158) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384601) (lf 126452897726469) (lf 6789194534027151147028) (lf 1384601)) (node (lf 7583703085) (lf 6863008545114027376684) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 9150666026733141884986) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 1022413883576811558) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 1135006070465789957) (lf 8191210135125922136086) (lf 14161191059)) (node (lf 66524279136309) (lf 8855473077860397006892) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 8855464089352839921742) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 6051198665889813790732) (lf 2072701) (lf 2072701))) (node (node (lf 1812111373) (lf 927853682350473292) (lf 7010555469509138186272) (lf 1812111373)) (node (lf 97926090784102505085681668) (lf 1135006070466101300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 1135032458745249882) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457327) (lf 1044956069225103372) (lf 3457327) (lf 3457327))) (node (node (lf 8486322021408760414342) (lf 1026938369496236037) (lf 8560118009296671146032) (lf 8486322021408760414342)) (node (lf 12249124497688531337228) (lf 9150593966940080570422) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 747678910258659348) (lf 614443) (lf 614443)) (node (lf 3539287) (lf 7674674275065304383502) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 990910674807488526) (lf 1204359)) (node (lf 15637749925) (lf 138546787336197) (lf 8191246182614638837816) (lf 15637749925)) (node (lf 44535523106831) (lf 9150503897146556252218) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 1022425977131155478) (lf 7315693613) (lf 7315693613))) (node (node (lf 5167521805) (lf 94566926204972) (lf 8191291198819703324692) (lf 5167521805)) (node (lf 12550856883) (lf 8855274919476792344620) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 8412679180088710447180) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 1022425979412856888) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838921751) (lf 1035927978779656246) (lf 8560009910810986151962) (lf 5838921751)) (node (lf 12819325083) (lf 7896044232040197341236) (lf 12819325083) (lf 12819325083)) (node (lf 16913268957) (lf 136347495645268) (lf 16913268957) (lf 16913268957)) (node (lf 211114286514272) (lf 6789095450437302304780) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 6375563279) (lf 1135019265209892940) (lf 7674737335355692335136) (lf 6375563279)) (node (lf 7896134315035445444742) (lf 8412553067204515938358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 9150666050922397696102) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 990874390923231246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3457393) (lf 6789095454835348815892) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1117018059967332357) (lf 8191291225207982391364) (lf 11068532859376786292772)) (node (lf 122609439662223) (lf 1080966172667183162) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 1022431474957811738) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 819754091852234757) (lf 6493974572352735019030) (lf 1140973581)) (node (lf 12416622771) (lf 9150512896649229615148) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151126) (lf 8486529206778466173004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 1022431477910601798) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 927843786880041018) (lf 8191183115727181119514) (lf 5972893717)) (node (lf 4228341815) (lf 9150503893848021368884) (lf 4228341815) (lf 4228341815)) (node (lf 15101321431) (lf 1135043453861691476) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 8191075021639542636556) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 1117005965339246597) (lf 7231871364596804927524) (lf 15100813457)) (node (lf 13490512069) (lf 927841584836886582) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 1022431474018287628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 7305631307199385174030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1106053) (lf 3416479) (lf 8560009907512451268628) (lf 1106053)) (node (lf 4228259879) (lf 1135043454465704056) (lf 4228259879) (lf 4228259879)) (node (lf 101553310987325458780586000) (lf 8412724206189379584058) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161873) (lf 124809335013408) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 98964972716084) (lf 7969786155846221561878) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 1008900880974168108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 8486466157483194499150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 5682236762817187397644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 745499) (lf 1026922978682372154) (lf 8560262112390119358490) (lf 745499)) (node (lf 12416589985) (lf 963869282344288308) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212113) (lf 9298194958719975735382) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 7231979437793722482700) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 131948912214021) (lf 8560081975002093977638) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 1022431474152505358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342673) (lf 8191102044336818536462) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1006739467) (lf 810742499852582956) (lf 990888684977258516) (lf 1006739467)) (node (lf 11879686289) (lf 7896026213243641315372) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 7896134317226884448332) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 1022425978204897318) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 837769595309211702) (lf 8191291199919214952470) (lf 12013756563)) (node (lf 12416639157) (lf 9298276000423524368428) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 9150621001731984375886) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980484317) (lf 7010429357724455305228) (lf 16980484317) (lf 16980484317))) (node (node (lf 156132396138508) (lf 963882476215304197) (lf 990888685782564896) (lf 156132396138508)) (node (lf 918844288368394372) (lf 9150593965840568942644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1117024657037197402) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 5903624714399380570126) (lf 3309873) (lf 3309873))) (node (node (lf 2751782949) (lf 1035945570965700694) (lf 7305793455477668479024) (lf 2751782949)) (node (lf 121510062301381) (lf 9150611981338590085174) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 1022424877485293588) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 7305766415188206534670) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3506535) (lf 8560289127390813863950) (lf 1335435)) (node (lf 1400875) (lf 1026943869403299936) (lf 8191327247407931654200) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 927843783860142138) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 124809334931478) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 1026915281966759980) (lf 999920073488187412) (lf 112711552868493)) (node (lf 12550824083) (lf 918828887621337132) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 9298122895628379537484) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566549) (lf 120958628094008) (lf 8389566549) (lf 8389566549))) (node (node (lf 819738705199775878) (lf 1080963975187660854) (lf 7010510430214329516058) (lf 819738705199775878)) (node (lf 1532085) (lf 8486340042399976734772) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 1080987063388209236) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7969687071156861091852) (lf 3449251) (lf 3449251))) (node (node (lf 6375858199) (lf 113255335444487) (lf 8560181050895361425440) (lf 6375858199)) (node (lf 8486466157489704943750) (lf 9297996782744185028662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1022395190134030348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 6051225688587089690638) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122887) (lf 3391859) (lf 7969687075554907602964) (lf 122887)) (node (lf 11068532859376786243596) (lf 1080990361923141637) (lf 8191291226307494019142) (lf 11068532859376786243596)) (node (lf 8781587041621250719886) (lf 8265105217603160948794) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909415) (lf 124809334964250) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 837768495663366196) (lf 7969714098252183502870) (lf 2214731789)) (node (lf 101716973625493) (lf 1008900880974118956) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 9150621000632472748108) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 1044959921408114758) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 963872580610506757) (lf 8191210137324945391642) (lf 10268893333)) (node (lf 1564859) (lf 8412643138097551884340) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 1117010363385856086) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8560027917512914272268) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1135020364855738446) (lf 990893084097576996) (lf 11476967587)) (node (lf 14027399365) (lf 9298086854736732602422) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 1044959917515800588) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 8191075022739054264334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 3539325) (lf 7969732111551181389844) (lf 1646727)) (node (lf 2886000655) (lf 7600869300864496861228) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573325) (lf 9298167921729048674362) (lf 123709085573325) (lf 123709085573325)) (node (lf 111225344864161882050265136) (lf 1022413883442593828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027202705) (lf 1026919677798285317) (lf 7010591492808599076886) (lf 14027202705)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1026933971449757774) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905574121688) (lf 7010402336126691033100) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 102264984453258) (lf 1080966174076698682) (lf 6125057710773940551712) (lf 102264984453258)) (node (lf 13624713411) (lf 8855401024664405458996) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1026943867054456922) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 990899679556829196) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113757855876) (lf 136347495596039) (lf 8191183122324250886182) (lf 8412526040113757855876)) (node (lf 44535388921869) (lf 1026920777310224438) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052578913616040) (lf 1022439170734014478) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473749) (lf 7305703364793423233038) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11476770955) (lf 837764092583575557) (lf 8560117993903508357140) (lf 11476770955)) (node (lf 16174686353) (lf 8486322023603420708908) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 8855365009061525962828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 1022418282294476848) (lf 811059) (lf 811059))) (node (node (lf 3556941843) (lf 100061195714565) (lf 1044956069896192022) (lf 3556941843)) (node (lf 16711622839) (lf 819754093865517108) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 9298276019115222040654) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1949886) (lf 7969660049559096819724) (lf 1949886) (lf 1949886))) (node (node (lf 4228128795) (lf 112159112249420) (lf 7305739403486046912544) (lf 4228128795)) (node (lf 1026932878649892996) (lf 9150611980239078457396) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 8855464099248444571744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 7674512145478718750734) (lf 3473717) (lf 3473717))) (node (node (lf 3288670245) (lf 1135024762163740677) (lf 8560172052492199690288) (lf 3288670245)) (node (lf 130306155323533) (lf 9298194941127789690934) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 120956211978260) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 8191210130727875624974) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 8560172033800502018062) (lf 548883)) (node (lf 7046897705) (lf 125353251864666) (lf 8191291214212866113584) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 918836584202731578) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1022405086409916438) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 927836086473162757) (lf 7969876226739257507860) (lf 11476885643)) (node (lf 3557187619) (lf 7600896322462261133356) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1026932871938080844) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1022431476434206768) (lf 2007219) (lf 2007219))) (node (node (lf 83572884127876) (lf 100064484343862) (lf 6789122479731647971354) (lf 83572884127876)) (node (lf 9150418326558640242840) (lf 8486322028001467220020) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844703002650) (lf 1080981565829988436) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389599329) (lf 5903633720499123699724) (lf 8389599329) (lf 8389599329))) (node (node (lf 4228128783) (lf 1035940071326973957) (lf 990896382364074016) (lf 4228128783)) (node (lf 56630687948871) (lf 9298239976024551850036) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 9150666047623862812768) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473719) (lf 5682272792713718054926) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 352267) (lf 1135030260326170720) (lf 8560262132181328658494) (lf 352267)) (node (lf 114912858300559) (lf 9150512904345811009594) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 1022407285701640218) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 1080958477495304236) (lf 7010456384819777716246) (lf 1171471)) (node (lf 31339638464533) (lf 8855355984270085161004) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1117004865827717196) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 1022425980218163268) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 1135007170716205110) (lf 990888685379911706) (lf 1253401)) (node (lf 1482925) (lf 918833285667848244) (lf 1482925) (lf 1482925)) (node (lf 6510338135) (lf 1117018059967332436) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 6493974566855176880140) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844475918) (lf 1026933971449659397) (lf 990910676015448096) (lf 10551960982613844475918)) (node (lf 7047028807) (lf 8265060179407863906358) (lf 7047028807) (lf 7047028807)) (node (lf 1044962122311188646) (lf 1022405085738827788) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3260741) (lf 7969687072256372719630) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3252619) (lf 6493974571253223391252) (lf 1237127)) (node (lf 97318390243469) (lf 1135033558256893957) (lf 8560262142076933308496) (lf 97318390243469)) (node (lf 53331750412365) (lf 9298122885732774887482) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 1022413883174158368) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 6494001593950499291158) (lf 5436219409)) (node (lf 34638441930791) (lf 963864884297777196) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 1035941170838667342) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147449) (lf 120960775381080) (lf 8121147449) (lf 8121147449))) (node (node (lf 12416393365) (lf 102263641817146) (lf 8560181047596826542106) (lf 12416393365)) (node (lf 1564833) (lf 963869282075836468) (lf 1564833) (lf 1564833)) (node (lf 6510338081) (lf 9150593984532266614870) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 7010555458514021908492) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 123151745449989) (lf 990910676283883556) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1035927976699134006) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1022407284896333838) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457359) (lf 8191093037137563779086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 3342721) (lf 7231871355800711905300) (lf 1253521)) (node (lf 11142328850567661928462) (lf 8486313016404165951532) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 132505178595473) (lf 8855473085556978401338) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587504) (lf 1022435873675477028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 1080962875541815348) (lf 7674701301061115166742) (lf 10134659219)) (node (lf 855785096552431766) (lf 8855464070661142249516) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103972048106303450790821912) (lf 8855446074954330406990) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 8190993956846249820172) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 1135009369000722437) (lf 6789149504627947126816) (lf 102264984453258)) (node (lf 55530505150531) (lf 1035926877187555380) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764448) (lf 1035953265466703962) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359023) (lf 8560226075896518934540) (lf 3359023) (lf 3359023))) (node (node (lf 127005875314855) (lf 117653784674309) (lf 8560172046994641551398) (lf 127005875314855)) (node (lf 12248998395249496195084) (lf 8412724203990356328502) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 1022405086275698708) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 8560081961807954444302) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8560181040999756775438) (lf 1335429)) (node (lf 15637749927) (lf 131950321729626) (lf 990896383974686776) (lf 15637749927)) (node (lf 1695823) (lf 8412634134196832010298) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1022418280549646358) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020005387) (lf 94563637493767) (lf 990900779605344276) (lf 3020005387)) (node (lf 12282405043) (lf 8264979109117012951084) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1135019264605585484) (lf 14430134467) (lf 14430134467)) (node (lf 134155586912434) (lf 1044959919931719728) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1237015) (lf 1026920777309929477) (lf 7969714100451206758426) (lf 1237015)) (node (lf 11585104751532957843482) (lf 7527109350565335220276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218701) (lf 125351037190228) (lf 139103322218701) (lf 139103322218701)) (node (lf 211114555015280) (lf 5903651734897633214476) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 4228079639) (lf 1117004865827602437) (lf 7674728328156437577760) (lf 4228079639)) (node (lf 127007486189767) (lf 7896044233139708969014) (lf 127007486189767) (lf 127007486189767)) (node (lf 8707908163813707907236) (lf 9150666049822886068324) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309881) (lf 7305586271203111387150) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3285391) (lf 6051225691885624573972) (lf 303109)) (node (lf 1417261) (lf 1080989262411497477) (lf 8191246189211708604484) (lf 1417261)) (node (lf 122609573945487) (lf 1008908577555513402) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906480301) (lf 1022418280818081818) (lf 15906480301) (lf 15906480301))) (node (node (lf 113259362508934) (lf 1135001672419213317) (lf 8191048005539336503318) (lf 113259362508934)) (node (lf 93091568007182266614972436) (lf 927836087278747692) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 1022439174357893188) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893719) (lf 918836587625283642) (lf 7674674281662374150170) (lf 5972893719)) (node (lf 138550948823212) (lf 8412634130898297126964) (lf 138550948823212) (lf 138550948823212)) (node (lf 6376087631) (lf 1135033558256894036) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7674566187574735667212) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 1080977167783411717) (lf 1044956070567280672) (lf 6509830169)) (node (lf 5973352521) (lf 9298077847537477845046) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 1022418279878557708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 6125039686479826386958) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 3219847) (lf 7969714097152671875092) (lf 335889)) (node (lf 15906218125) (lf 1135039056419192944) (lf 999920078051590232) (lf 15906218125)) (node (lf 62128917192783) (lf 1080966172667232314) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 1022425977802244128) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456911) (lf 963869282075574277) (lf 8191102048734865047574) (lf 11879456911)) (node (lf 34638307581975) (lf 8855401020266358947884) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 963883575995449422) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121032761) (lf 124809469722718) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 8560226083593100328986) (lf 14564139161)) (node (lf 1515697) (lf 1035926877187506228) (lf 1515697) (lf 1515697)) (node (lf 6510223393) (lf 9298185951520720978006) (lf 6510223393) (lf 6510223393)) (node (lf 3408159) (lf 8191147079233580695564) (lf 3408159) (lf 3408159))) (node (node (lf 55528894341157) (lf 125353251864660) (lf 7305703377987562766374) (lf 55528894341157)) (node (lf 6107553867) (lf 963870381855916086) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 1022424877082640398) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244369) (lf 7674593210272011567118) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646745) (lf 138547525812229) (lf 7010555462912068419604) (lf 1646745)) (node (lf 62125695672361) (lf 7527091331768779194412) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 9298239979323086733370) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 1022418281623388198) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 7674737329858134196246) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 9150620983040286703660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 9150611994532729618510) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065756268) (lf 6124985642184786214924) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214764557) (lf 112155823800325) (lf 7231916398394055458848) (lf 2214764557)) (node (lf 97926681079912863791333380) (lf 8412724202890844700724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1080990361923141722) (lf 827491) (lf 827491)) (node (lf 3506479) (lf 8560289126291302236172) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981128999046) (lf 1026938371710943318) (lf 7674701315354766327856) (lf 1035927981128999046)) (node (lf 121510062301387) (lf 9298167919530025418806) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 1022413882368851988) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 8191183109130111352846) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 8191327224318187470862) (lf 1335431)) (node (lf 12416589993) (lf 138547391594586) (lf 8560181064089500958776) (lf 12416589993)) (node (lf 52232238784527) (lf 9298077849736501100602) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 1022431474689376278) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167751181) (lf 1008900880973791237) (lf 8560226080294565445652) (lf 5167751181)) (node (lf 12282388643) (lf 9150422824656682041388) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 8486466156383682871372) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 1022435875017654328) (lf 8121131093) (lf 8121131093))) (node (node (lf 84023517546404981246148614) (lf 1080963973643681797) (lf 6789140494130157486106) (lf 84023517546404981246148614)) (node (lf 12550824091) (lf 837768492777685044) (lf 12550824091) (lf 12550824091)) (node (lf 138553499295948) (lf 138546787336276) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 7010456379322219577356) (lf 3162371) (lf 3162371))) (node (node (lf 6375858203) (lf 1135019265344110668) (lf 7969885240535582031904) (lf 6375858203)) (node (lf 8486430125394151096454) (lf 8486340043499488362550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 9298240003512342544486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 8191029986742780477454) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3482023) (lf 7010456383720266088468) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1117018060839911524) (lf 8560226106682844512324) (lf 90673421184014633310388236)) (node (lf 131406606491791) (lf 1116994970223018042) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 972862188551864346) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 819754097153851444) (lf 6789122477532624715798) (lf 2214731791)) (node (lf 12148170917) (lf 9298086849239174463532) (lf 12148170917) (lf 12148170917)) (node (lf 103367511405016791359471638) (lf 8855464088253328293964) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 1022435875957178438) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 102260219002885) (lf 7674701303260138422298) (lf 3825475609)) (node (lf 516155) (lf 927840484922605620) (lf 516155) (lf 516155)) (node (lf 15101321423) (lf 1008923970718351446) (lf 15101321423) (lf 15101321423)) (node (lf 3244301) (lf 8560009903114404757516) (lf 3244301) (lf 3244301))) (node (node (lf 123156108083344) (lf 1117005966212005966) (lf 8560036937906308562980) (lf 123156108083344)) (node (lf 14027399367) (lf 8412643139197063512118) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 1022435872064864268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 7674566188674247294990) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3441021) (lf 6125057704176870785044) (lf 1187975)) (node (lf 3288653839) (lf 6715425585324827770924) (lf 3288653839) (lf 3288653839)) (node (lf 101553901283135817486237712) (lf 8486511182484352008250) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161841) (lf 1044959918857977888) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940557) (lf 1008905279020367877) (lf 990888685111476246) (lf 14026940557)) (node (lf 101717107957911) (lf 1026915279752085548) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 8855401038958056620110) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 5903597691702104670220) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107389979) (lf 1035930177802911802) (lf 999920073890840602) (lf 6107389979)) (node (lf 104465954111648) (lf 8265105214304626065460) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212065) (lf 9150666042126304673878) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309861) (lf 7674701295563557027852) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 131950321729620) (lf 7674674288259443916838) (lf 8412490009117514285188)) (node (lf 13893198019) (lf 9150548930943806783542) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 936826796073680910) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 8560036925811680657422) (lf 3375445) (lf 3375445)))) (node (node (node (lf 80396297311661228071944203) (lf 810742499986800684) (lf 8191147083631627206676) (lf 80396297311661228071944203)) (node (lf 16174686381) (lf 819749696221659180) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966728) (lf 8265069198701746569292) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974947) (lf 1022435873809694758) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918834388467810358) (lf 8560226081394077073430) (lf 14161240211)) (node (lf 136901614297269) (lf 6863008549512073887796) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930329) (lf 9298194954321929224270) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597410012) (lf 7231790286609372577804) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 156132798791692) (lf 963882479369502796) (lf 8191147090228696973344) (lf 156132798791692)) (node (lf 8412634141899923931268) (lf 9298167918430513791028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1135039055815114842) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 6124985643284297842702) (lf 3375413) (lf 3375413))) (node (node (lf 3288670247) (lf 1080981565829988357) (lf 7674728336952530599984) (lf 3288670247)) (node (lf 114912724033677) (lf 9298185933928534933558) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 1022425976996937748) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 7674701296663068655630) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3539303) (lf 5682272796012252938260) (lf 1597579)) (node (lf 368683) (lf 1035951066443415557) (lf 1044956072177893432) (lf 368683)) (node (lf 100949364644900102929465358) (lf 8265069188806141919290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517101) (lf 999881587292880918) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 1035922479140667397) (lf 1044956069761974292) (lf 774698310208405636)) (node (lf 6863008549520194945170) (lf 7896125292435443646508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486623764) (lf 1008918473160212556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 1044959920468590648) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 1116992772072472630) (lf 990883187821690906) (lf 963853893275631750)) (node (lf 1532077) (lf 8855274923874838855732) (lf 1532077) (lf 1532077)) (node (lf 53332690034775) (lf 1117015860944044116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 990876589812301836) (lf 3482023) (lf 3482023))) (node (node (lf 6375858191) (lf 963883578881130574) (lf 7969930276531855818784) (lf 6375858191)) (node (lf 1646665) (lf 7600977392753112088630) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022398488668962828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 6125012664882062114830) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3424627) (lf 990876590349172756) (lf 188423)) (node (lf 97318390292621) (lf 1080990363332509798) (lf 8560226107782356140102) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 8412679170193105797178) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909391) (lf 1022439171539320858) (lf 909391) (lf 909391))) (node (node (lf 3288473613) (lf 837768495797583924) (lf 990879889018322966) (lf 3288473613)) (node (lf 12148056213) (lf 1026915279752036396) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748119) (lf 963883575726997582) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1022435876628267088) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 963872583764852794) (lf 8560145018799807512602) (lf 10805780631)) (node (lf 1564855) (lf 8486430114392524308532) (lf 1564855) (lf 1564855)) (node (lf 53332690018385) (lf 1135024762163773526) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 6494001588452941152268) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 117653516222469) (lf 7674728330355460833316) (lf 12013838499)) (node (lf 14564270277) (lf 963870381587464246) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 1022398488803180558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490125) (lf 8560009904213916385294) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 3383707) (lf 990882087907393556) (lf 1187973)) (node (lf 4228177935) (lf 810742496564248620) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595533) (lf 8486529196882861523002) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 1022418281489170468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850316) (lf 1026919680013271092) (lf 7305739397988488773654) (lf 7674638256168252850316)) (node (lf 105015642841239) (lf 8855446056262632734764) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 1035941170838716494) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905574121656) (lf 7305550241306580729868) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10403070090) (lf 1080966174210916410) (lf 6493992592248802672672) (lf 10403070090)) (node (lf 14161584323) (lf 9150548929844295155764) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1035951066443415642) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 8560172032700990390284) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 138546787287045) (lf 8560118003799113007142) (lf 1368103)) (node (lf 42336231399437) (lf 1035927976699183158) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 1044959917650018318) (lf 893027) (lf 893027)) (node (lf 3490133) (lf 7674638246268285353998) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13624254603) (lf 837764097616855084) (lf 7674701299961603538964) (lf 13624254603)) (node (lf 1080961228892078224) (lf 8855256905078282829868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906933904) (lf 9150512914241415659596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 855780692867924016) (lf 679987) (lf 679987))) (node (node (lf 3556974613) (lf 100064484294710) (lf 8560289131788860375062) (lf 3556974613)) (node (lf 16711622837) (lf 7896026217641687826484) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 117653784674388) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1818814) (lf 990873291277369356) (lf 1818814) (lf 1818814))) (node (node (lf 6375612443) (lf 1008918473160097797) (lf 7674674284960909033504) (lf 6375612443)) (node (lf 1630279) (lf 8855473082258443518004) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 9150612004428334268512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 7969660050658608447502) (lf 3506485) (lf 3506485))) (node (node (lf 3825541157) (lf 1135024762768031830) (lf 7674737344151785357360) (lf 3825541157)) (node (lf 121509793800333) (lf 9150666024534118629430) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 124809334915092) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 8560145012202737745934) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p37585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac01c9375147615bc01a80372732248c35e81e30b3a205c42a8795045223bc35582ff05820a44140896926671bac1129332845300cc01b81cf050622c413b8251043a08a44b486eb26654e6601c93751476018402f8033006e0bf41a382e10d0e0a3c37088ef039e22c49cbc27704a217f43348565036d4e46155938f901e20dc3be4f39a70216fc524803500660154007803700c607ac9c89399270216fc5248035006600dc79c803926ea28ec9c085ab05fa4e3c351856f04d609dc4588615043e4e5c2c0539991de1aac9788f399246078c82b8f3902de45729cbc23527272034425875ea7234e042df8a490c7a16ac01c9375147615bc01a8037272223bc35582ff25e20b044918327063a0a0435e81e3116225a42ce821f0dd60ccc9c95391a70216fc524863d0b5600e49ba8a3b0ade00cc01b81cf116209dc128821d045225a437582852722248c35e81e306664e562ce9393a6c20c2a9c8c2fd271f0cfc1ab538d8bfa19a29b7d2cf0f3149f693e8680a5e300d401b828f26dd099e31e86bd03c64bc4133476790be1d9a9c5c1f51cf54e2632284650cc94e1e17e833b05c14e1632186fca0cf00d401c90672106165c8455383806600dc33385fd04a14e06321866726ff0d1437e537d8c8216929bdc2fd0dbd4dd62b99374a6f3206442587c4a6ef0a5417053758d5217242c5537385fe0b029b8c837101d4dbe17e82c08e57211c3958052a6db11649a8d35100a54dae406884b10ad4d6e9ae935b0dc11cf6426873ca6d313dc039535b82964d6a9b3c855107a1a023fbc8550fed2c36142828b16194d964258784a6c71a8c41fc84b107e1a023bcc8550ef14d8699b8798a6bf1aec25992e50b351f363e68735909e1cd29aec14d26b703640395359842e0bfc13b81d4a6af0f0c36e535581b601ca948c15b25214d4e3eb849e943b286c50e80728e5b498c3c144eb89d6014c39687f0a6a31cac42387cea69f0d3c333534d81a201ca9a5c14f00e5058e1a2866882c3058c00d8160a69309f413d8072a68f0c3c3ce850ca68b0ba417080ef0282047a9a1c6e90516056c93285070f3b1e743d087fea683191c37e53298d7e4ca23f3c84b0fcd1f2640387c8a67f053c10b933d81ba01ca942c6eb02ae4a1299dc7a10f394ce63c39337906e206a970c5ef25c21e6299ac6eb05164cce19a830aa66311f4428532f8912147c282532d8dd6056c2918508a5cf15c4973532b819e02b2994c11505a94c9e1c3859aa4e3186c04b9270a64b025c1b583eaa647117c21e530587a2100a412c3c100e51fde3fb882526094c860f18268a63f1cb4029478b908e1e2a3c7c8010f1d4c7624484b48e4b1c943ad531b8c42199298cc34f05c14c3e321930e905320a42f753178c861bea429c69d16a51c6e38d88528feb217c3fa531580d601bc0db53138c8a1992402c6430e011c863908804a62303bc09244fd89b212d227cc4f900de13f2987c33d0e014c360f191e4a61715c42cf5309841e08242c653078aea15e40f552ffa5fe17ba982c5050cf617ba411c725104617ba981c6ef260317bc428885f10454bfe415850525fb1c843fe52fb90aa1fda97cc3d507a6009a97bc02302bd4bd62bb8579004d1ef641b87bca5e7183c22483cb012e0fa23b8c6270c091c7e2b986ad0c4a163220cc5710f2a1e6438d871f0ed2205c41482690b3e10642f747238e461dc2978c59d25df1dac976c84b10314bae1128260a5d3087c1368260a4b349642f752e7870e167a972c81b106e1fa2971c5ef0ff64b8641b8828a5bf02a408a81a8a5bb08941458312a5b7050c08e52d9890a12ca96bc50507d24b563fa885f0f714b4e32d865524154b463fa885f10a14b3e41b876ca59b02c4057801b00ce047a965c0cd019e0d5a964c04903d14b1e17880530f1a1cb6417872ca58b0a6434780f305c54b0e1ad8396a58300dc10481bb03b14afe024820b03d1027e0198249013d4af607680eb0d1d4aee14782e2a57300d4355810ca56f12f434752b58a92196c22c5195874a0ebc8ca52b3806a051c03952b18376075a957d2af233a0e848c952af874e0eb48c652ad876a0edc20152ab87a21812082c0e902094aa607481470209131e263868ea54f0edc214847ea54b012c1dd8072a547195c32d91a4a54315d4347529f84964a6a94ec31502b94a6e019809e8eab213c3aa5299841201240dd81eca52f012410581ee8f5b21343d65295862606a4949c79510aa1d3a948c6e72516142418687f50cea4a3e392928d90a21bba945c6e70f261e6c392872110a21ff428385090ce617843775289866e4a1e05481a4a50b0c4433f850a8e3b073c38e528386060c140395281a5021bbc42887250f2620ec18585eb0d014a062ef85e324ff1a04185927d907e212c3cb527b81ce042a38ec36b0d42025c2b78585101a1c7493cc75f0f7649842f683eaa4ef019c27d52758f7e17bc390882aa4e7121426c84b288fb217c3c9447788ee01ac23e5271888e0f2c1f452618c36498292ec56f0d46185492e526f8206127a936c7f5090e0dac39287d7093549ae2b9858aa4d308841875267877e1b72932c15b0625498e42a8794a4c3025c11d525f850a0c2a92ec1cf0b09496e0ad82250a0e19fc189525990aa209292bc28b0621495637484870a091756374815b061d174e2e980710ba9) (ReplayFast.packedGroup 6 0x142a2c0c56f0b01160e2b785828b0b15bc2c2471d8c361c729dec04527794b6e02392da85231aac148532b808a4caa9d3c45f274d119e3108466a70318849c053d984124b2204fc0d5013d4c262b99308a587012c9615311808e4c42958c20925614aa601a92a8820b00d4082529f80f64a7a0f5c04903d507b602481ec83e301240f8439980960e621cec04b07390e5e0258396872b012c1ca439b80960e6a0f7c04903dd075e01b81d6814700cc05140a1806602820e3c579038d0d8e2bb8362821700d40854107806a041a058c045016116a62ba85a8a4f700d493d411f808e047a090c0470241049602381248247011c09140af808a02ba055c045015502b602280ac814b00cc0524109806a042208ec0470239043601a810c8b1b15cc2c645918ae616422d3c5750b4d16962ba85a48b4715d42d141d5806e07520eec03703b9076601b81d883b700dc0ed437780720dda1bac03906e90dee01c837a86f300e41bc437d80720df22c7c5730b1d164e2b98592a7771b9c9dd53758c3a4dd2983c049260d4f460ad928b0ba948563c782f0903330049ef92150d822fe45ea86bb0c7a15c4091864b177202a429883870f8e16ac993881910961f1421185e127ae2fcc2eb869b00d207cc9ed93d0a7af15c435486e109ae4f5a3e3cbd50dca135c5e4848509661fa441b87c708460f3c5f0521597fe2fe431e857117aa192c5dc8531070e485436793d8a42b2f545fc864b17720e1c29880a9073648547f587f70df203341ab53dfa7be30029f0c33d02c14f7e5ea86fd06620cf45cc82250df61bf43fec51d0dce2f84244833d1732056c28387fd100e1e6c2ea53dd844a087c5cc831f14fd4f6e5fc8bd50d7618f42b8891b122e0e6c5dc87f7015e0e1c99390091f1e2054063811110be4b1c40483a90afd4f6636893d7a6be4f562448be0a7a714dc37d53d197aa2fe41cd8bb9015e02a41c38fdc8e2f1c5c00453cf818e4f229e6c6e50df614dc27d47f797aa2fe41cd8bb9015e02a41c38fea84a716ac5fc859717aa1aec31e82530dca135c3738bd50df61b7c28e86a917e613ec5e486110a6e12145dc8be109660f3c3fb87e4a7974dbc13453c987464db29e3c0ab0106021430250c7822a078c86353c5873215dc1b0868e9e0f3c1c810816d2141022e34780f901154f0e2478491004d022e30085ff01164bd29e0c4250aaa11e29dfc6830db94ef604280aca7771ba43758c52a7731aa42e486dca76f18540e78234a76b0f2c223841e8b171aa4933858aa767133c9d8c6850dc14ebe8c8857d22c54eb67ac908102de461a9b4c4f526d14eae0b4816f1e3d4ea60a181410dc14e9e32293a587a210fa9d1d395004203bc0f582e8a73342740b78f6aa72b011c02482e89eeb3e6c76b816d1ee94a3e1b584969f83444485f818d1f751db6009801502bd125e844914102da3d72233c64508be19a2114c64508ce19a20f4c6450b9e118c3324055845200e49ba8055001e018c9cf84970d560bfc148880f050207a419386df218a16ac3b6881b86624e123c9c879066621fa3b6c6e70b3e18643b6822106161e4c3cc885f106e214440d86ef122228ac450c57111411bbe373869b0ddd228631e86bd1f811db630c86e712a623cc4ab856f0d36078c31e86bd0b3a4a3c40a459f914221e443f85710c7a1af40f182252729125e9c28229273e1b9c01c937500aa003c0318331092e0b0c0f490c50b3e237c45e88e30ade1844112828b0616078c35e863d0f32106441b88c70eda206c3228261273216722cfc229273e125c2cf90c9845e0cba2cfc05500c6003c16181e9218a0cc49cf86e700724dd42cf8953113a28ac8da82770ae2078c35e863d0f324e0c41b85ab103616727e0c1e30b39167e02a8063001e0b0c0f490c5273e017c00580ab0b3d1e560f190c88b3f184434f83310dce1e54161800d00c2015408e86110d3e0cc4373803712ae078c35e863d0b3e3f023c2c79310be1e12392c7250f25125e9cf8496a7431a1425f86e0892f125c19f88b6892f0cc4373803926ea1a7c19f88f3122246d43088496a73f0cf49c2539da5de09822cfc59f0ddd4e6e30c928d8d3e4572833c56f10121ddc2c082ab0b560bac36f47858dce4a322cfc2830ade216442b88371096206c3c2859f0b3a0b441bf85ab0afa0a9c83351b38d3618448aec6e70ddd43162ba91b29f8343147e08347030245729ccc5ab04d6199a9cbc77d0ec320dc3b05381806600e4236840ca6fb0f3c92a537382da389292fd105208e05b479351b5844a497a792d1031e4a05b482250c9822a0e1c86451b38b7e4df282bc64508ca19a279cc5bf0c82199a72dc341270920f641b87c68f2b0894142830b092f4a3c3c94291806a00dc9b942299e724e042df8a490b5600e49ba8a3b0ade00d402a800f006e018c0f5863d04521e5449186bd03c6396c8da90570b3a205c42a883d092e1aac17f82c105220d1c4b483332365125e2df8a4912461af401c9375147615bc47786a305061a0424b89e0a5e30a7c34747958f2a23bc407c6ab25e11e5617e806300aa4e042df800f03d608a42d5803926ea28ec2b786a3068e0b843438281052a1b844b486eb044a1e5445886150b022024406880f10be212c41b87930ebe1df4188823b02da0ac23cac06100be00cc01b939684534e042df8a490c7a)) (q (ReplayFast.packedGroup 6 0x4e8c2f093d58ff64f3e41e841e822304449e6c51d0df6192c9e4cbb90a5e2f829d1c53927462ee29e0c203258d4bfe35386de8b3308642eb4111822216646008bf90ae24f045ff86b517922f8424392fea78f0ca41908b0917320cdc42181ad02a61e6c3a5817102062f229e0cbf90c7a491c5e48beb1f061bec37f864b06622ee4054938727474df45f05395879e14129c3c7ff0ea62f840d68fc782aa06927c1c53917722f840548487079e14143fd87ff107a1d343a9841f0a9e05540b8928902062e641918b088b333e0c2cc47318dce1cc213ac27504e601ca7c1c11117f21b043838beb0a6a1bec3258bb901523e0c2e98bf30b5e407405780b1019a006c04091b1023a456c0bc90fe9f072f24088870717d614d437f833d17320cc437d864b0be21a4c5fc86b50dce15c47c18fc70d622c2414288430f2e20fc2438be09f8f2ee493583652586246c26b8be1090e0f3c9c34f8382221c1c5f585350df6192c5dc80a90be21a4c36085db00d2085405790111fde3f1c36893950d622c24153810d1f054e565dc859306ca4b0c806841117c2121c9c3d25523b3126c53fc7db0ff11666373811117f218f42b88bff17921a748ec85730d521b849ac8539256e2ee45f082810152121c1e792550ff61fe497e92cf107a20fc211859926be178c30c826914fe0cdc18f8b98a6bf216c8ae53598df61bfc3258331067a2ee45cc822517c2121c9a3c3cf25d3056c94a51d982222ffc5e4869d17e618448ec86df0d562c2497486ff0a722ee45f0915d079e21443fa9254a5d30cc419e8b9925af45749988842a3b32fcc308811117fe491c5fc863d0ae247642eb52478a6a13bc37d891b2766192c1cb9217804604728eccbc90dce4f748ec87318a722ee45f083cf0e624bf492a51d997d601a437d864b177202bc05490110a9e06dc7de51ab81de04723bac7290eea09c248dc4d3099a124408e481984321fde35485d6870b0dac2bf4111923604446008bf90c7a0e14303862b0c5a4b5a1c2c81912360444600811307022ffc94b8bf9070a16bc3678bf30fee4d1c356853724d614048ec43859032246c0888c0102260e045ff8bd517f218f41c283c917d6140426e92470a9e46ac06c81b6870b246c0888c0102260e1248dd2e917a9044640c811117fe1c1c5f5891b0d9e1fdc29b93468fef2f545fc891d07362ee43fb83870152033c7f5491b97d620641c08bff17f218f41c283c997aa2fe429b839b17722f841c38489242e1b44433438590320e045ff92210da213fc92943818432176a088cbd525d20442111c64b0df50446373881917f22f5435d863d0ae2247448b891b12324d1c9ac8bb90c964f3429b85ab0432175c5f08beb00e61aa424480b3019e1b8426b886706fe0e041c2843d07920f4441b8bab0ff61fe497e8617266e1f9c398859d263a089c11181e102214d665fc8bd50d7618f41c380a926b21f1e2d587c6a6b32fe45ea83870d761f1c10c93d70bad4d1e5ea8bf90df6192c1cd8bb9070e02a48069345819e02ba9a1c21f105110ee2fd843aa5af2eac53f821f17aa15c496b51d9a65e1b3436791d90b2e484a997c35b0731206648e881902262ffc5fc8bd50d7615c45f0848925fd4c9e3fc8506a5ff1ba41958321065229fc5cc8b09043e055419b8285061e1a6493e411397aa1a9c37086df02264ba628e853125bb1bec3258bb8822716ac5ea8bf90c7a15c408986070c5618b45d58a7f043e4b5e5f086e909120f3497f411389ae2f5431e86f727aa219c1c38bb90c961bec2a984fa8223044408992cd8e2e1c62833c3cd24a91e4e35190668b3f1e4c2cf44198c7e106295ac043279d4a7602193c8a52b1bac9a352858dd24b5a940c6eb2529496e19b925aa4d31b9c940526584424f4292bc045278d46d614c93a290cf15c49af4865879a4a1242fc335268521569ca93448b1715cc2c542678ae2099a427c03726b1213635d932690970ebc95a48478dd64992422c3ef2781210e37591b490830a549c3483b8dd649a241bc6e9265d20d631c92e8905f011c966482d86664b7240ac07b25390c3e375830e8aff15bc2bf459b8ae2166a0e8c02f03a10dbe018836e86db00c41b6437180620dc204cc02b0131045e01f811683cb01040f2480b8dd6495a1c5c04307150e36021838c8713010c1c4459d8ae216723aec8550eb91f6642a87d8900f2154405473390be1cca3f1c85f10291f4642f87e28f4f20bc3d34773905e1dca3d9c82f0fa11ec641787b28f4b211c3d247a1908e1ec203bc7a100ed1e263d087888f031e843c047658f421d923a9c7a10ea51d363d0874c8fd7201c3f547df900e1f7a3dfc8070f7d1d4640387508e97201c3a54829906e20a2406c83710691dee425877a8fb7212c3ed47ab909620323cfc79f0f551fce3cf87f28fab1e7c3ea48218f3e219a3dbc79f0f6d200640088208eeb20043ba475990021d623abc8010ead20ae40088648013213c00447a3909e1e8a38bc84d0e2d1a064228680904f210c340473b90821a02399c83b0d0117be41685ee8e6320ac2f7472f904e17ba064c73b019101de399807680a71cc402947298e5e014a393c72900a51c66393805280131c64004430b8dd60c2a189c6eb06250c36375830c86231bac18845098dd21422286c6e90a19141637485048a0f1ba4283450b8dd2) (q (ReplayFast.packedGroup 6 0x6943a987fea84f034c2035425a51620b2a11c4892843089442f541f841a07baa0ec06900da06daa0dd2d10a1150660338480a82f054c186424d849a1812a0ac13f0239074e0e994138c52164aa08c62706f14d46142831088af4d4422b4083810602c2a07c07d2535044e0a5807282230444089940aa81b1d2c0b9435f86be0dd2a05c6470df51e863d087cea8134dc42bf540786fe12ca9fdc5ab0db92f5600e829e822704445ea8112a61316f42d3500b82aa141a5eac51d268214e419e833117aa2f845cc84892015169e2d185a70be24c249fd54058d4e16f431292ff0b1a0cac1948303037e0752a01c5bd0dba1b7c26b830309660dfc2d185a70be24fee96481bb0b194fd61bf85a8977317145dc4bf982a64b725e4c69b17912ee68ec86dc82270444089934117c22f542448bb90a3a2fe29f7c7eb104d4fb634a848909b63faa9afc50f27c9476632383b9202f0f1c2d14fd58c8e16a42d1820f0bb92fe619883cf067a2e6411292e8822714d40894bc98c22494a089c11317711cc610792c8822704449a08beb17c21474089425b86861b82089c331079e0cf431f80a91732056c99687fb0ffe20f43a9841f0a9e0692088cbe10e622fe45dc852f1faa2ee45e48bff0a5e044c08884ed1772096c037806b015e246c05483bb202e1b3480e4bc98a5e2fe45e48fd5a7ea2f525e4c113022213d4297825b00de246c5e483bb0dba1a44353937d18024bf48ec935e8227044c398c25b0445044e3988bff17722fac089825b022201c40358bf9015e07bc0548bc91faa138480b83b9078e40342cb901c8e632f843988bea8f3f0db43cf80528e632ee408993ed17aa096c37f83430e614fb61e78bf90c76044c12d811100de13c45e4891b06fe4fba9f5c6250d5a1bda9d1c3b907761b72937d25708794766303861117e6162e2e5858a84b72fe412d853527f62f527f7d2fd104d2c2631293ea84b7096c5ea8b090a753fae1b58fee9fc302040554fd18d4e4bfc7c1c3c70dc12c265f084890c961bf428e93ec8e632fe45dc83870c7604440358bc909b2121443385ab25fe300405780a90dce0e1c31d86bb0ae21364242869d10ce12cc2d587e50dca1b7c3ec936707721aac24f8feb05462c2212dcbeb0a3a2fe429c8bb90c76096c5ff870718023e0c5e4425b97f214e45dc863b17d6096c8ec8c0084b70444278853917722f841e78bf90c761474038806f00d615c405781ef0152096c398841f0f864bec93747318a9e15247dc8fd106aa0d2c7f082551ff1096e29c8bb901522f8428e89190dc21b9434286a917924a945f993a3278e134430887ff0a9e152408787310ea63f4412d81a6a80303bc9ffc141023945f60118396822345f408893fd86861bfa9fdc51d0a6e2f849fa8bb8a7f3086c2eb53f78436176a9fad3f117914fce1e78489102e207497d87c90fd61434211818d09754fc61c3863b079e4fbe92a87fb107a02a4211517da2fa14d45ea8bf90a6e2f845dc8489070e14dc5dc8bf9015214dc5dc863b17c20f3c28e84230f864bec28253e78912136c92a93c989664d663f387f8a4e717848ae526f82aa1422910d2530a1145f6088917d060a4d628bed17d0222192c8cbc3430df945f628e917d232d48760e78792a32f2fe45dc8bd5070e1aec1cd863b17d6044405484fb06a2465c21087c50fce49cc5e451978a9e15248cb5213810202c28bed35917f22fac8be8c01177218ec8eccbc917d614747c1517d9772147408880a917c20bfc5848bf917921a7c31d848726fa4f1c3fc85490fb649ba1e4c5af070b184c1c241118792088c08850df8da21b34910505da0ba48727f7d1d920cd3ed697d906682234f24088806d1f6a0f249f385db17fe019c7f78bb887933ed4088806d27de2ffc2ed8537177214d41cd8bf917aa0e1c31d86b50a3a0f245f086cd0d9e12241e784b324261fa40a68143107a45f486f818108454fbe7da811127cf01b427b93e6a4a74b448ae51558c324572898d1310d9e45527dac11124a63ed45ea8beb0226192c5f086fd09124fb6198833d1732402e112815b0a0e40263ff933b061d3ed65ea8beb00ce2fe45dc839b08fe02bc1c380a92012153c2a48fb5029a402a39ec1170e7a1c629f5c6ad24d53fbe05780a91fde1b3c80e525397d6044492993e980da13cc9f3c6e50fee1b829f2c62b0ded4cae040932aa7c7020405653df88ba0f4421c53dd89ae1b929edc3cd106d4f5e2bf849b279b1f7c4084111a79a044296ec22527ad044e28e852925b9044608987fd02214f5e8ae9331061d04465dc8bf90c7a044422280a917924f1c5f053d581a202ba9e9c2250ba94f1e1e793d524a94e1e41e87fa8227044c9accbeb24a72ffc38393c71801417636792528f8f138408181cf20b9044e3e3811126b2044c129c5390445044e129811318014d665f5847f177201a406d80dd01a202a40f78bc917c206b49be8fb11f5e09549c342538f8e094a923c489079a14123e3c11117f2491c3e38bb90ffb192c9e947c797aa1aec222863d01520e1c21087c525da1f1c2cd425384a6192c37d86fd0a720cc419e8bd5173208943fe4253822211145fc863d0ae211fc5dc806901b6037406880a903de0d5c9ac8bd507360e1c8068fcd1fba108437c82530f8a4bb4426535986ae0cf45cc8225015211145e493590e62) (ReplayFast.packedGroup 6 0xdd431392aa8cc30f1424086610cbe1812a88c61d0bb1543e2af8668aa1b1ac42c947438f6e1d0a220c0fb054e12641608b4c887710ec220550b8c8e1c0aa84c06d0a01541e1fd8480aa0b035c23f53a58c964e92a81c5f10bf61022a80c5ad1aa553fe038806908fd53f62d6836e87fb0a3c17043f187e20ff430254fb898213eaa7cc01900e503d607a807b062e0592a7bd3370e7553d607a868ea9e7034421580aca9e306fc0ec54ef894e13eaa76c0e9020d53ae16b868ea9d316241bc54e780f60282a72c2cb03720792a71c079019602b2a70c68b05c9209601c8824800f4c7c02987410f6e045c0038388a9bf1a84351869516a5537624484851a2d12ce35b84dd0a3e12caa6dc28b24d153661d78ec4a9af3adc73b85971d9953569e184cea9a71ad493454d1844a0992997c3b5265d091e12381d6a99f0de420154cd866e08949449293061d532e1bf84baa993052408654c7829a13ec03581b6a98b105425d54c3812e05daa60c0d3014952fe09f8122a97b033405754bb8102057aa5cc0cb014952de0c68fb2a96b0a0c33cc1030559068619081a10a2a14d429b8ce11aee19e418e94b5063e2da440b8ad90e364e6aa5acd3b052a0d04a4d949d268221543198d6f03be1aec97354b3890a5122a58c69d22a9526e14a834129365272a57c3cd07d552b608184a289cf4c7c27354ab8fea1d12a54c68f01ee124c00f815e89cf1fc427354a78d4e1b723e6c0c108b61f3404c54a581de047aa51d1b503d600740af54a185060b4aa4fc21f289552761a086fca93717f418d549983920d942c9549780ce041aa3ec09707d50e4e32483930b45518e0e786a30b0150a6141883ea01717b418941a1a016068296fc3310df9402e161867906424b7ca3e85392016056ca1b8506a017310c244900aa5bf1ffc99d92df27e30cd41459488a5bf1fe43f39365058619e419092df0a7214dc3258c43022a1afc24484b509ae518c35386e128c21bf4175943906620b4a96fc7ff0ea61fe43f382c30cf20c8461293f10a6a05546219437022a1afc25d838718ce4d0419892dea7e30b0c33c83210ffe1d4c62c833902aa06b4a144acf8ffe4cec9e941a182220cfc37e864b27e22b3ca3e87ff26764f4c0d0549585fa1a9c3705493850a522aa2ac6b5107d4f4e19b93d283430cfc37e864b28fa1ffc3a987f90fb61fec41e863326821ba46378c3518ce30942438571079e02a4a2a853518b205540d681a1021e524c636869709c21ad424f883f02060a0458f82f505c5524e35382fd26f6524617182e7041e523e14b81eaa9170cdca44c225108d51566128c4328aa319aa2fc5e322b94fc65678111067e4d0437e864b27e251f497e885b0ffe4cec37685150aae14d4a47945f22ba178ca458c3518ce5224612548f85ea0c9c17182e106ae082c13f81eb00ce008408f53f1a8fa4bf442d87ff26761bb40888281051e517c8ae85e3291a30d46338c2527e2310c29a8514a91b056c188548b866e1752a3ed47d02b630d49be8c24a9134fc46214acf82222b3c1a0829526821bf42fe86330c960c6c0a8947d0ff620f41908d9719f614541e780a90a6a108c1c38d58a90f073c1554acf82220d049a086fd0bfa192ca438535159d5156054838708452bb630b9454959f044414a831b02a251f497e885b063a0c7ca2f915d0c322b0c5598aed27e22b3aa43c6ed0a2952160aa9483890e141aa40c71b22b951fe1e7863f084551f62838509090e0f3c664547b862e1a3aa3cc1e326511a063c48680a8ef02a41e5826928eb1c8c2f754738e364a32a38c4ef28c151be0ad942ea8db1ac493553098d524c22a35c5e90a0951a63ec87e4a8cf01e401354658d7a1ae46ca546398b2137463654038d52500aa2fc69f0d3a2d4233cc5150aa6044429a85370cf235dc6ac8cfb022a1afc24483cf0a0a1fe49b287e709760dfc1c38d972682191c2d48331067a077c637828b05a919e608886791a76338408a945f189e0a2c19a8153061a1e6c3a880a90351517e35f811519c20cf49a08d6f0c760e1ca2f930b103a1fac25d84851a25517e19e934103c635ba33cc6790221512608a943d89b612d2a1cc28b2879509626d849a8cf319e4a129438a5bf309496f8c42a873517c3739449286e402c3fc87e7287231b461a8c43022a136c98e545f8d7e1ae46ab5425a86e517c8054679a8c250dc33c4b5d8c2e494a33cc6e720161ffc97e933b10b6517c0aa8b5d26820cc433c94250506517634f945d104d5096a128b1e8cf319e435f830d1885518635582ff0dc1517e19e9341063a2d76a2c86e70ff24bf43f3885b16ba0a0c34f883f28bb177c8ae4b5da8b22d045ae8b7f28b704541c384baa8b31af435f8d50a8af04f408e54558c322a9aa29c6bd28a3078c4509339a6720b429a1c63f2685513e1e783cd18f951361109334a89702a431f8264a873056c1459438a1d305e40be90e8a8931a4c34e8d30a88f1ccc42854258dce055ca12544585164ca2a21c07100da140aa15d42b18b14ed6054863f276951069f784b4a87f045435f84fd890a13f2a1ec283163d50ee08a931ca873217c28385eb1fdd50de24484871a0d50d608a86bf263950ce1e780a90c7e107aa14d4290346309408a8539188550c6145830ca85f4a2c186542d8286048aa15c70718d950a61e780a90a12)))) (q (q (ReplayFast.packedGroup 6 0x5a8e06a9674ad43033c7f0569f81b606dab4ec0d707f6539ab4dc14d036d3f567ea85d2811310bc9ea40878112021c302569981ba0864331827ead2f198c1c05695885e034423c56938c8a0f443108604a6ab04fc9aa569185160b54396830a8f4f1e9c1b645e78bda179c41e9337083a19542cd568f819e495ab46c3cb07c95a2e353935ea88f4a341419446a743134c9d084ccad130edc1cb42658c720992b43c5710c6a208ab42cbbd0a6e2fbab41c5bf0dc959c6b388402a82350442044405880a1024313956ead030a5419d9672acff15dc2b9967d80de0de2b3dc2f5257559e634382e2acef034cb3ac07b253559ce17e82e2ace318bc94d840cacdf19042d1566d870e16b4433566b870e16bc43344cb8996047a3f8d31f0fe213a2b34c07100da13eaa7ac0f729e9599e1f880a0accb0ee40395663881e538ab30c53d036d578e06b95e2acbf10bc06880acacbb006c055565b8ac20534281560f878e583a3a1c1170e860e32b07c14d2c1d596600d929a8f4f1e9c2725657829e1b6c183565587820de2b29c3bb073155de0ea957703b1594632a845aac9f0ffc050564d829e1b6c1e384feac97034c94d564986b60ed41ba5647877e13eab22c5392c15590e10d8072ac8314ecb1fc64b0df958f62fa8442ac77172430e8666ac73547c08f563787720e52b1ac07901960282b19c0e7023d58c61e185650a0158be07495f8ac5b003400a8072ac57002c0098072ac534af408356278746104c22a562580ce01ac2815623aa3e581ab10c3c301b611e2b0fd367102e4c2ab0ec10925724af23cfc04306b21e7ab0dc21b0bb1586615d92a880fb01f403f8604ac2f130cb0956158786050c26184faa9d30f04a74556b841255aa1c5c3590b2e0e2a13cc62304f1584e0a194a4ac23032c94d560f8066034c0394427884e10c4302560d87420d641c4836d0f461ebab05c64b0e0508f630e9388846708cc2f1823cac13155c0db56078286130c08f560580821e3e394878f05dd580e3ac81e4ac031324079811eabff07fc16482eeabfb0e6c1ce806b2bf7007c05655f98292041a93bc43507291ec6035927683a307d40dc81d080071ec498f8003071157de2578e22900f201c40b52f581024bd2aface390a9638d2af9c0b71ba957866f381351ca5348e2d98d22997b16b465e55ddabba3ac41d48ec4a71757849c58e6aabe304e40988dfaabdf01e405555eda63e1b4c3c682f2abd7052428155e9818e02e46ea55e7877e0de2a80c5730aea355ca808d4cabcb04f40738106abc70fec05055e1840207ec72c55df806200bc73155dd87620eb475455db817a03146da55d987fe0dea765c01300ae028215ec2bd1d9539b67368e8f03ee39ea736c20503f639b2accc3b92b31575e6fd854b1bf1575672681691c61574e72881691c6933b66768c7d06d63322ae8cdf7095e3782ae7c8290f320c426a8c5730aea35246a985b51aa157360a2810cab970c34ae4c1712b8f1d2c3cd4d2d9a4e16b469655c5991a32242d78c86ab8703a408555c196f616bc5bf4ecb8ae615e476555bf9d361b4c7644d7bab7e35ec2da8d80ab7f16bc2d98d7cab7b11f43bb55bb80360282adcc57d1c9956de0618774ab6b010c01f8e14ab6715cc2ba8d050b5e340aad8c6890aea15dc26884cf08520e5aacdd59b0d9a1b3c74b559b9d3e1b447665597ab2e566aad7c3112b5b17b428555ab8ae615e410a81d8ab5329fc24f53d78c260dac9eb55a7ab3e3932ad2c42f29c5568e28f95a18912141a13cc2790cd1567e2a78ea8ab3b15cc2bb8378ab3739442a48e52ab3315d42bb84c10731565e2a6854f1d7d56561fa83bd06ed564e1658e06ab2339ac70182a71d3d563e0a3810cab1b0ef406b83f70901562e6dc816f1bfd562672f857d1d25541e06b9506ab0f3b1432d8e8ea6af1a0c1e29356a7471a0c9d14ecb84260762710cebb1d9612bc7105585841607aa95ac4152569560e2b985752b0301bc03685d6aaff1a0c37b557d8ffe4cec186557b879e1422abcc0dd08fd1e863d08454aaef18a4935557587761762ab9c143098a0482ab8c3b909fd55be1ad83788f4f1e9c3f8556d841a07b2ab5c1bb03a955a606a929a8967122425955678b521cc42d155658b26085493555298d2a54a2ab1c0d501ba101aa13c0db284d55860668fe0aabf12242865547aa8e4572aaec66b06aa1b92aadd28300e617443725559823a134aaabc1430a05555632085bf0cc92d765ae9246aaa70cf49a05551aaa21b9427a84f70cdb4d24335c66d0be219aaaa8c4750ab211cc94186e4aa9f18842368664909b15c4426554d8caa1072aa5c33d0df955260a08122aa8f1f8c4285545867a1bfaaa1c1eb05c155061f284450cc954fe29a940aaa7b14dca05553ba6e21fea933c7bf10210df61be83c124cd54e610a81dcaa6f0a0c39955358cea19bc339869126ca1f9c16984b52a670bac26b86e0aa630e1c433552f851e1a3aa96c22106154c1622e9304aa5704543a881a2aa5316d42bf55279142078c3c4c81f0f120b52a92d5230286047c96d84bf05be5352a91c0f101e6535636b868e8233008400d811929a95486090951f81e603c4347551d80f2032c055551b803a033405555198be217ec203440d881a17d4202551788020fcc3025515828a041aa89c141041a0b6c18352ab86f2) (ReplayFast.packedGroup 6 0x1f92980c5710c764c0215bc2b70d1d5f5638e8d5caa83184c1b583cd0c86187c98b851d20ce1fec9b887bd070a16acaa057a18dd6498cbd057d3841207aabe8c26b08cd5f3e03a80b501315f361dd84d2891f133c269848f072d5dbe2b883cf2edd5f2e3568592af9356f442154cd82a65332be3cc492f0a307abd0d7a126cd5f16055843caf873fec8758181230d5f0622f83d1080d5efe33f849eae73021cb9c57bd8ff64cdcbbf575dad620f1cbae55378d7254dabddc6470b454f369e6849ea4eb49d4b4657b98c4a164abdbc039006e164abdac51d0a095ece290937c9fd7121c7f557b1870e57faba4c4852e9150f6242943caf5f15c431d83cf1051046e08d849101f151562b89454af5b1e0442e57ab80fa028abc5c28b0d3a5e2abd4c3b30fe15cdeb9b8310af4f055c28557a58d3a1b9cbd1c4852e995e862f5867d06155e2e242978aaf3f043c0ef82e8895712ac41f579d8d560bdc371579b8afa0dbabccc11f05c55e5e35496e4a98b045435f94c503515e560b68f32af270eac3f857918a564df2bc7c18d20315e3631f8828af171afc934576b88fa1fd424381572ed55e260b4849eaf0f012402585a8a9b71ae4a6d57858a5e4df2bc1c3cd07d15e060f18834aeff18d42d986b50b395df6016803109455dee140831aaef3056cb9457778eee15c435d8732ae9b15c4ba6577580ce56eabb9d2bd0215193e3ef877e87cb0dac350856f079a18349b887bd10520e1432783e4aee3126c3ef8826aedf18ec411576d804a0dccb72576b8a1617b41875425890a5092bb4c7bf0efd5d9e2f68310aa530daca94576582ae5c5aad7c7f508fa56babb1c01b020d5d863a68170aebf01bcbaec06d0bb952aeb8b94ab02e95d6eb5b9716aeb308e40b997578e961d8abaac7f50a155d4e0b49132aea31e5c285974f8bd220faba6c6bb107d5d2e32385a4ae93136c24f571f8c965c7aba3c6eb0ff21ffc41f933b2e8b17ac1895743877e0dd2ba0c6bb0b5a4fce1c393f310995cfe29b960aae7b46c47df819b21855c7e1e8971eadd35ba40b356bb890e056c1e696bb0ba95cee00f973aa87b1adca1e573b8046059ab9cd4f502cd5cde33e8828a8531ae4a145735812e186c11c573387960faa7a3d06f224605b47a35731a2ee44140c890b4ae5f512cb9492fb0ed15cb630d8828ae573eec85f819b23595ca6243852f2e4f0f3c28657258a5e419ab91c1891f155c863079342ae3f117421f571d9b2216bc6cb571ba0ea5c66893816d1e995c5e2439712ae2b44cc8c0816b1ea53fbe1418feeae270f34285571180fa0282b87c73310115c3606a80a4ae1717c42fd8402ae1318ac98256f1adca5bc41ba52f7803e4bdab83c15522215c1602987d508a94c260bc9174876b1aa42de930906b716342c883b506b6189c1ba570382aa449ab80d17520ea05a489356ffa0f644cc0b68f52adfb052408456fb841a07aaab8c07109fd405e27f9571202d5be614196e6adef136c928526f81ae59d274ec5fd0c02180c9374e999d3a3a6439956f5890e142ab79c29b2d9a0c6aab2d5650bb649aab78d6e500e20f040ea858caddf183c11c56ed8c765bae1c393f326155ba600f8492adcf1ba42439366adcb164cab281d4adc74cdc98553a78c4219141e893a708725844ab784068bdf0f342f7882926761fec43256e180f6028ab6fc2772dbb188c33456dba59e1e1ab6cc28b02b6122493e9430adaf323404b8ac4ad8f09ac3354361804a0d84b61539d83c64e74b6356d5844a18f4ae7c6eb2b9d5b4e10f93b6a673078c99c96d18b5e2282b67c3bb07295b3600e802102bd48861e69220ad9717c437e56c98d7a078c99c96c78b5a22829fac83d259e18e4054944b04d2196c0ef93f508415b1668883cf198d54b6142952cac3f1a8c3cc879726e21dec2c086cf0555348e2da8d22a947528c0f754778c7e51daaffc5712c3d000601f800080070e940014475807211d23d3c3ab0f4d1e7e1d0879ea7e714bc9f953e78d6e4f9aa24c6bf28914f1602593c4a50b0f34942525b8dd6496aa93c12b2bfd04660308118a9671af4a9350df8d7e52ca7f5c6a11fd5417686f905ca7d301bc9f456c38c8e559a9aac04726a90e2e1d6838a834314740d053b58a524ed2b60c3bf09fd212e063884a8b430eec2d054f9842a53e2b4bc3c52d2d58c60a69630ac6704f4b1956158ab25852b2bc21b2cad58862b29620aa531824a9443fd85ee0ff2426c63b1099091e108824695db182c576482d8dd620b2b08c0792c215afe0a294ecaadf0ed4ab756bd877e56720e9c6b103a54f660dd93d8a5870ed496152b1806e4ac2b5dc79b25fa142aa19c52f28654b7e2f085e325be2af430c860f1a42347419483211a1a2d2c617828502ae0c443cd92fd0a12147498b52dfa5be5ae618f8c2ea5bf5aec3cc832b1a42182c68e86430bc65ae496f830aad770cac690860b1a3a181c13b86430c2e32142338cc30cd2111441e93170a3a50cc68656b9850a0c9c5a556b78f3a0c42b5ac5c90d524deab59c3291a415ac61e38502a697085c9a556af84220752b56c3c50cc608642ee56aba6ce1e0c168400781ae0292001c043095e0006003800300021d0408b56a9807e04bc395546d83aa51b40eb56a78d5216322d0c5a1072d5a96068842f27c553e62c481d888eb11b423a94f906e9)) (q (ReplayFast.packedGroup 6 0x312236ac28b0dd61ae456483310d2e1b54176983086275d1c18956ab844a1e12990d2cf264108de10f826d046d52d634b8329296a2c6236ac28b16c6121c36a543b88fa210a93fd81518a9491e112828b0d721a5c242927e900f5b4440383c89b0b1ae426d852d28750a1e14584870dd21ae434b948b050e1e5c28e945528163612424c28b0dd21b560ad81e106275d4418945058d722b241988c5d0e0a31642828c0d0daa30f426d852d248e4d64a1d46d58dd2094cb558c1f2f8e188c30e863f0ff62a3c62a821f0ade138a282cac90c86121c35c83310d2e1884b558c3d09b614b4a1d87e90fca1f4496792fb10925f1c282845f08ce17b42f285e90cca09acb7385ab04c20b1436a56ab8c86094c37d8c1f2f8e147431f80a90ff64f1c96784452dbe19a4547826b293d56b631186668f0b1e1418553538f0a5132968c52d050d2b8e3bd82aa959301dc5718ac930020c845f74dfda9620554bf888509a8702a42104b578d2e5d22564cae30d2e1ae4190831d15922ddc176828302060ab43bb85151aca1ba42438dfc95931bfc9a08ae30a3a1b9c18f831d0d2e1c14968982f1592215c42887db0fce350c2b8953721be2d5a564c6e70d721a5c8ae94b10bbe2994564828326a555d62b881e306725aaa968d645270a4b42752c3390ae23a9274ec5fd0bee119c22f827b04fa1994aba8e9c9d33019c13f4dfdaa6e3a64ac78dfca96b0bb4a5a4be9829606da571c07715c65be437595ad26822fa435a8bdb0d920ca458155adae1e2b8cb7c95ad0ae61ab4194977316c60584081833502a640da2d3d26b2c92169aad6d5ad2e1f1ae4b7c86970dfe147414355adab5a4e14b7c86c11aba4d042da85d302c20cd40a9913eaa535c3ca94535382064d4ac18c84330621e5ac19c5af0c2a6062c18c77b0cf10b460f1879726ca0b42c17c487090a34dac12c22d2e5b00840ae494d82061ccc4a656f995c601dc34b8b930d724d0462b938518b216cc9a08c570ae231244508329102e5be4c124ae395c60cdcb9657ef879e5fbaa35c85710a220fc3fa946ab05b117c98d582baa3e0492b71d6e30fd160a635c81e311421b3c1685827a4c61c6ca2f830ab04716ccc07c82d29a74d844505477878a11e2752c1e328ed2b8e9dd8ae32e5a145475280770d2e534c5f78d650d72121c0ab883f2e8e1e5c18954d38e0a1a5c9a094d32b5a121ca6d54d380ee1a5c5ed8be9090e534abb5c6450cd156b69c28d6095c701dc57195ad05165cb662e8705270a3162ad6cbef17260a14bb58b0310a20c9ca588a78862756b41894ae398920a2c5ed494d8eee0ab2413c1150a5a055498e93590a0d1c66375822109c70f2cb96445185da19e21e4c6970791113697782688513078cbbf4287866a0a2c375848702b6078428685ed0bd249f442341e1866a0a2c0ad974680ef0cfcc11980f090e2b8c03b83212fba30f437f93410dfa316426d851d18ae18cc32585b32a62307a03bcae306422b8cc118329304a040cc0784870dd21a5c4a4894d2fba591437f93410dfa316460f851d18ae17c42fd8633079e4e5405481550ae21ad43fd87f90ffe4bf4413883d266e1f6c14382892866108cbbf849f094611142288449089a0d640f084e306ca303438c84070e2e02341138076b04b0c8458c5823867e603c0ab84870dfe14745678506b04309dc233581f828a06da9d3c45f274d5cde110860f2e6d5f4e0dd97d2b03b130c17158178c1209b4a319393a7264edac09c2850561603e571981315c60cacc0798171aba16d43048ae30d2e2b541948b633037040c1429819839e518c9c7d38f0561605e57186ad0ae60c8419f8c4906522d8c081816102a60cdcbb99036b02b2a3c38e8c0cab7b0a1411081cf062256f415856c7812e0dac30a93710f7a1d841c283ed2e6a16ac22296c6b0270c8462455c7ab8e05d2c08c6b726a5603ebee8d60b01b021c0ae53538d2e121426d873326a5602e30a980a94ff127c53f8504b0170a14a9681cf2c3d4f3e3fd8449279d602623e8808afdb0a3c17a82e0ae9f056c375948b2e8e1e5cba7850caf7b20f4334844528652b8ec04833f268236142b886fd0c9633ac31997dd1b12359437483cf2f7a317418f949b15c6054410f860f25c74b8cb9457bdb012359419f86fd0c9633ac9a08d852fba3624bf6828f05ea0b840ef97bd2ef15fb618497ec904718fc1e58822b0130cfcc005807844a5bd2c02d78d0ff55bd60ad85d50f364cec97e885d2de95e361e7978cb0031c14c0093850dfa1bfc62c864b0a3a0c7c18e92d0b007193c15658018e0a4e1437f8d610a3a5faabffc6fd0dfe192c29d56f5a2ba1784b7a46c9890e040c34b828502ae1b2428585ed0bd249f4188579f85025e7abfec5af28c55e6603682f92f314b466b08b7319ce2b7c9be92d12735350e34b8b711a86040cba457fb850a5fe61128310afef182c19b92dc8d930a1434b87f90ffe4bf43ed877b2676127c15683110d9217ac41357f5866e5fce0548ff8afe31fd4a4157ef870e4f9abf6d3bb0d2e359462e8b7719d6361424382852ef251543fc57eb82b65fa694593d2afcf15c4b6a57e5841609fabf1d3430ff55f86136944aafbf4b8cbbc57dd867e4e12659ccb319d611246c457db800e5c3433457d982a64542bebc61f0ded4cc6998883aaf430a2c86f84852f42) (q (ReplayFast.packedGroup 6 0x187c3108c16a80f082c0e0c1c125910f5e2dd861d0ae6191423290572d1e10ec21f83d72ca54f9e5e487fd17152f2624284db0d6e4df41e787f927ce1f9c1c38b97280e16ec5e48b94b0af20f421157fd848a55aabe0c61f2f431a9c37b579b8db212fc34756a384925a8abc1c29d06355dbe05180a52dc25c34a60801b00ce0424b805279812e186c93c576d8036019c0844f458b5e078c7a25769891214ac9ca47c1aad221420b9c3cd02ae5da43dc87c10fea1d34284854702e55da61e681572ed214243ff874d267605cc405854f0bc65e0abb4c1570a8e15140b997830e8a178c23e880aaaf7055c290957aae8b07242d5871eade75da415656e78a562d72b6ac6212e895a3638f956b0b49581630a97fcaad31ba4bb7546b875a5e6aa31c6272ed9515611596f28233016408c54498c425f021c2c6a10709511e30a946288830bac22054098d3e511a9ccc02f2c094e4603485dca5f31854a3181cf27214b763108666a52720f49da4ec78c265a32228d39923590b4614582d126650a1eab48697050e1c1c382807730ae3b1cc1a8451248e3242763cca508a3185c8ae983b10a10a1ec2b82871d8e55a4143851925ba615c18482c3306a34fc26d81612f8e054c856942d22a10a1ec2b832925f20a1c2289292a5f34b741949857306a4be4242845116a94be6228828b25ba60d419498570d2e1bac5aa93332f421e5c28e945528162d9a96ed8572ad20a2c96e8d7719521c2c306807725f219ec2428d3f04a614d4672940b0796054cb6a8d72a5f34b74ab485190d2e1ae414586eb061205840a993331c7649f296ed85725ba0a1c194870b28114b7696e84850cf6615cab4828b08a24be4a24860d06522d54129853502a62ce4a0583cb2daa2d9aa24c32916d14be61948b2aa5bb512497c845128921bac14586b928d64b74c2b95690d2e0ca45b286ad0c4a4ccc19587990f2e1ef43b094552dce54f45b3546bb0ae55a4194845116555126c2b8329281311445b452e1844a4b8499952f98e160a1a763c6c10d7255a414384e125f213e434b828b0dd634fc28884851d8e4d9c3f29448a5f3094c6728ca9276a61743e143918c3a16ec1c844798f921e6a1c9c69725f10e4632083930cce19942d1827d072211e297cc56f25f20dac30994088bbf121ca35915d0bbe178441f87f924a96186310864308da617e9bf8668b0bb498c999556988a255a2c2dc777307711f49994451866a1142becc6eb0d9155a634b86b906265f64383870500ee615cab4924716a95f6618998572fb20a1c949c70b16d20cd40a981ad30762d5412993171672147494957d9b0ae0c4c5b698570626143c19593eb2fb2147429a97a116a95f66a0593170dfe1bec5b38b690662298c5b2863304da08849ce43138d820c4c14384e10e0e615c194985b09f20c240b085152fb1616e1298ce530b306b40a98529252720b49499288b0771214a2481150a4e1fb43a981a2b04f14a494443138d2e1ae4189870530ae55a419a93532f162b1cc288d3aae8b11b43345569851660d429a82530df65d14a058ce10c66178c1998d6f0152609c0f1876904d14f6633496df2ad1491e19a978a86276134c2b983b0626121469f4313b09a615cc1d86970d720a2c37583130a3a34fc19a815327b10c4ec2698573076502c18986eb1ae60cd4923583bb06a14d412986fb281618cc19a983ab0af1a5c35c9855890e60da2f5c7f90ffe20fc99d85eb06215e8619a86970d725e82ba2c6eb306a14d41298ce128160cd411293331ade078c20c4e1b9d8e50b470d53538c324d4aab8c14f2ae20c1a923c571248d4f6686f87e524c65d121add3d906b5614e0e081f0b0a311b4c27c6432dbd0c4e35c828b06660c4c69f584d8d5e4d7aa03d40b2f761474a03584b8b6616bc5bd584982ae520aa24c5272891611e31297b6b08b498c416568d86d65a32c21c0a91ff561062dd858eb07f1c949305275879649d2b46c4472d1960f61998ae2889b078c22696d0b07735dc6b98ce501520a2411281e3089960e6a8f811cb06f0cd4424533385164ccac1ac535262d60c62b584d3305b0edc2475745ae8a4d9ac0ac023020d402e93192fb20161432c03c5fb08152b8e34a828b05da073ca968ae30f2d6006a4c9260afe31bac110860f10510c4e0ab86eb0d2e121c18957c9822a2b4abe3c1151a7d5dc628c8568aea344e4368912cae9316cc42657138c3e415aa3ec3cd0c3651f2b87c1572e25502639d86cd28115be60e786152c3d5bbe322982cadcf298c59c8b2b0442025c30d9261079652641f54451af921a5c1458450a81b50343cd553780d2019c18355298ae253dc450549fa66e228297cc56f06d65dc2564c26d293d0dce31392f9004e0dcc20140778d2e01dc5648331050e54a4190832b06522e4c53c8b032a5a040c14287970fb61dec15881c9039e2f9c35686250b260d94251848717b554a603b828715920cc434b8bef17b60cf4c038b92a9b7087c1369734a96b02a4a3f54a185da52827dacd850a5a3ed43f252dd8d2e15bca9446d5890e1ae426d88268a0b089404b826d06161c94b77428795920cf4564869702c20a1c19483430daa3124a5a8b1902aa1ba4243877705da38b4a9b428795921a5c19885050daa0a1c6b28153064e4b7430c8ad4850f2b241988697090e536c14345058a0a) (ReplayFast.packedGroup 6 0x356a70fc6bb27e520a631b88289b271abc3558d351b23192c24382230dfa147419e833f18e250846014d8f8b5a48da62bcc572e4935fe4168bca9a9f037423d4d2d8ffa31fa681c33717f1318ec3d838490531ba41e797b30ff620a418e822518e1308613f835690931aac61086b1109235aa611d4b102a64cc2424cc230d561ac46108d27090e1a446318cef0c961ff412986fd1afe353419887091b1e5f7419e884898c7308c35586b11842349c6818d8f262e14749be87ff267634b2424cbf518c61afc4244d2da70a5f7419e8bf527e2318a681c3cf0e1218dc6bf97850a5e02a43fd93c7259e20f499b86550cb6108c1bf8d030a6a35344268d8d0c8e4d042d4954b0662077c9758c629a071bfc18e833129a2318a610cc210d6234b45e28c230e0a1c1c6928d19270a4c5cc1a853706620cf428e8d03198a30c468781150152056c1458225250134b66108c230d621c14694d7dd1a49079e2d485a32ace079c2ee4c698ff620f4a3f4c5f888a5b7a610cc230e0e01dc62f86b10d224d04a058331067a0cfc28e853518420a1c11296f517b9308638380770ffa312c6108b9526fa4d646344c5f8d62317c03b87fd1a9e1bf437d833d067e147429a8d29050e31a4625862d0fd220f46964d4f863a190c61186b10d221c146308d69044a0cdcb7a4d2d987e30841c394b49a532fc45ee8bb72fde2f42634c28721be30fa62fc707184530ce26184f898471ac435586af1a52364c619807718464e143858d9098af4e1ca194c4d878655e2611c33d067e308a619c6af0d6230cc18e8c6498671abc3588d290d56364c1438bf70ffa33c46198c41867e1bfa619c225066e147429a8d4f1ada12149a34c2397ee0a1c6324c119a4a34c42d78d2a972f348c6964b1d9a6634d42da8d28952716cc2d68d928c5b18b46358c11047a319c384870518ae31a416283d7172e0bf419f89570dfe1a1c29a85570aa60b8417183570dca083c0f58599004201bc08f43d7858a317c2b7862d18d608f4633870518d21c2462b87fd184602a46088c330d3a1b9c16183d71526310424285310d7e045470f90cf0aa651846268b1d1fde4e52867cf9727aa4d1487a865b21b1387e091814300de01b42eb86e495270f5c161862d18d608f4633870918ae1c1463487fd1822618c29a93b327d24e84372811d077645f21ebc62d18d608f4633870918ae0f5c62089598a6a4ff2162c62d18d608f4633870518d21c2462b8c110ae61aa44ab8b97058a0c141eb9839188214d4c18834b0dfd0b16608862d18d608f4633870918ae1c1463486a912ae2e5c37086df09de17341628c4092af0bf419f86e10aa61bfa162c62d18d608f4633870918ae1c1463487fd184614c46198485094e304434e86e705861afc08a81ef07ae1b8426b855309ee12d409187e521ca387c86782c526cd0f5e3168c6b047a319c3828c690672045435f870918ae1ff46118c3305d60bfc58e828305a61e0c97d9868847b18b4635895712b22a4c62f823d18ae1c1c70d8c68847b08f45498c5f1866255c4ac98351882386c63497dd172e437c3f292fb267d08f6c368c57047a60d4620423db0da315c28e8a9318be129c2988c2307ae08f2549cc4d2aa21ff461183cf262e147499f87fb18221554321862d18d618442b786e72dbe4d0c54955518c5a1454608533f986660d43fe8c41189a308c24293949c371aa499f4c118c5a31ac6198c1118d21c1c3828c5718ce60d4bee8c41172e386c6c28c4c9c371f9438d862d18d63044634870518ce5f745cb870718ae60d462081151866136c35b84850dce386cc338b1d064e52c45494c118c5a31ac6088c570e12319c9c283312fba2e5cc378c4ca7b31eac1c24c11b0f22c74a388c411822319c31c87fd184614c461180a9186631340b08155278e3ea432d93452e05304698b987f30f22c7417f895712b255442d585c918be30449ec855928c130463168c6b186618843118c1115260e149b594b0a7b318b46358c330d3a4f64c3dc7ab10ae45729eccc330c5a31ac34e857f070a0d94608840d080617ec1ea93d8b0f361e4c3d8c66b0ff18b463586170c3218446088a9318be11b4c3ec2770b9219aac3dcc330c5a31ac34e86e7262e60d4bee851d18822e5c62682830d7e177ac3ccc330c5a31ac305928d10a21fd43fe8c2330d35e14626462db0f20ca458e986918d21a9c31686f6b0d361a4633987927d6317c36085b50ba631340b0815522b161a6c3c8329163a61a462b93eb18be30cc1958a930e3a6184608586986522c74c3c81ad0c5a1bdc3538c690e16319c9c297dd068e0d0c5cb82ed230118b6c3c93eb18be30cc315862d30d161e6619987918ae3134a4287ff0e9a05540d6817102060ca458e533f8c864cfac3cc50f182231340aa8c3306520cac58e8a9330ef040c04b94aab0db14a4293986ca90b148ca425875887261ce1dc8398b0e30cfcbff533f8c3a1724b1d93b90b16199499f86deb0df148c0d6815530de1ffc3a981a5034602a408a986cb0df142428383cf091261b2b21c3c52c8561b6620825318454a1630d8097250961ae17e86e0b0d32a4c38e8c10ab535ecc08184872b51619e14186a526cd618ec1a855f0aa613bc6348c6730c630441118c4d02c2308c0aa9865889214bc8a6586398ce143c3828c6ab06313bc1119830b0bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc29a851d270a5cfc424856f0d5e34fc6ac8cdb0dd2182458e831d188d278e4f1833f26fa056435793850e1635da528c6432635278e19f81590e161c1c42486af270a1bf45268a510c960c7467d81af18dd11369f9844d13c60564b9287071a395c96b92844d1092278c30886e7063a05642b786912fba4e1498b83310a3a5e6435c8707185e0a2c58e974f198612241298d00af331c1c5e1578bafba2f02ba0c5af10995c962268d0d26fa278a9f9d72513c54ece0ad948d0cfe141a940c15b0a19113618e81590d221ff42269385306a4c5cbee83310a3a4a0460c8cc1197e4ecc5d85281889a4c5c28e938506625f74c1a831d27e630b45e08cff044a02a4145811502a64a029f9c3cf089a4c5c28e938506625f74c1a884913c61844373831d0ade2c740548c2b171a122408a933182aa2f36ba0850c889b1ff44f18159089a1c14664444d8c7e0c740ac8849089a0cc419b86ff268230d429a862d0b6a30ac61686b527e511364f1831d02b211343828c34889b02a431f884913c6184437381590ade08945e686ff28160cfc22692278a5e2c725e6c84913c6184437381590ade1474ba38b1d82b60f3c6bf87990ff6112e225948a889b34442268bc093c70c7435886ab0d5e30e44f19227179a0cdc9ac87fd067e5f74b3d85d30dfe333458e853501524cc2913c6af063a30e4145833302b21ae411289e310921a443fe8ccd0c7e02a42268d2f2816147429a8d171a165374ba749e38d5e489c4f182231999278e357831d1872212469089df13c6345c0d7c529035d489e3578d170d5e1474690831d1872277c4f18159109215bc35886ab0d221a1c0ad8337035e333429c84f91a16537426e8fef179a0cfcbee967b22722c7407794a5244e5e6403785dc835f0cdc0ad83cf251206bc3cc87fb2f15112e33f850c835f06bc054863f079e0cdc11286eb0ade4b3c41e8d7f24aa512c13494330c1207dc22595b6a513056c1e792890e9e4bec931978b8a1a19fc18657478e0a344aba0c7ff0ea606a2b92c70502b1439637390e4ae0718446314c6981525e142978c68adc70eec1cb52558ade4952aa8c1ad0aa1553e0a99441866e089418747cb843e054c3e553f186621e129d3c1bd04594d9e0a98310a5d70c740b052e3811a546280ad2cf25d52f261e792e2925b3eec2ad901481cb0c740ac93f101ca302c1439359174903960ac93a727e201dc9b3831d10921a44382940b26821ff428e85350662433c604892d180a24a460984db067e03945e450cf9092184434890cea843494ca4153f1a74e0c740ac8691180e3214a0593411906147429a8331067e32045d093b38d6e1224145974ea74f4d9c9bec70702b14d9e0ac86af191e0c7460b8287175e4d6619f9340a687191421c533f847602fc11a526589c201da92ac615268548a6320954ea27f09acb6a4bf9a452061c80c4829835a05da3e5c337061d0e0e04b8f5c82b32fe41848159105221241c186110d561a449c283310f952fe6414939f02b21aac6284ad1a9021f920acc6ab109215bc41483830dce1844568815917f205643558383109220a49c2939f262e14741e792550ff620f419886430c221b9c2b7913f268650cc62f8a96a27f0f3c9484d7f844a5e325fcc3cf1a3e4e7c61b8225300a4cb20acc6ab15a220a45fc815904a6332c67484870a46089442f97dd177505665fc86ab02b2094c6134bf9905235fc89f8bf924c944fe24386ab15a244fc1c188490c221a440ad92530a0d49966bf86ab15a244fc414884924ca056462d8c27188a1364c108feb182949969cf8a969aff1aac568913f10523424244933f02b6141c3ff933b2fba35fa5fcc81b0d562b4489f838324ca1aac568913f10522fe499fd39f186d44fe291852d1a8d2fe66fe838295a320a41c186ab262e1ff428e832715a2332c6718dfd15692b4619386910d5621244148383262e14749c28331306a18442b78bf915a24e7c1e786e7186e2a5cbf1937c95a349945628ad125a25f745404bf98d5620a41c19385066260d4bee939f17f13646ba3850c97f334f468a8c512f162f8a3e5cbf918a11c5e1b58613227d0e0e35786ab1a6a20a46bc815918e2056cbee8d91180633f4416879d2ef10a3641e943282b34e7c41440e58152045435f852d090e1ba42b78feb286a1fa43f287ed107a4bec9b38753286651fcb9480e5051a069c06283a30706056438b87cb08b54b4635f92d0a4eb60849d3513f888e49d287ad6e30975433e929984890531aac87a90cf105221243088691227e0cc419e8bf9184d44fe35590f5219e338c67c88490d624d042e98cf5063a16b4613815b066e058489f50cfa19e1aac99f87fd1a3e121c32582230dfa147419e833f18b650845f6533fa19e1aac3fe8d62a19f43d441486ab219e1c2467c50cf90521aac86788490ade1aac348933f04a6355c242852709b258fc19e833f18da3fbc08850f5a1ea212441486ab063a30dc30886e70ade3144bc283cf0ff64d0c1938a96a67f1c244145331905e3ffa87ac84910520cdc308869117f14396c029784a1bf494cbc250cf8e1234c2414c6ab0d5e366c4148d789fdf1bac14581150d7e51026c9c115250120a642486090d561abc69a856f0dd2364c67e8637079e20a419e8c71044a5f7a414c6370c1215bc4148d8b0dfe4d0429a8d992e82) (ReplayFast.packedGroup 6 0x362c6368bed17fe14360ad84890a1a1ffc99d882c97db0cfc5f64d8b87da35d419e8d8b0dfe4d045ff85350a6e3654a328d5719f218ec0f196ea9b170d045f647898f124c2a492c63d1249253637484870d4a25326c3c21704fd3616081908897db2fb43fd883d1b06355cb9f8cf90dfe1bf49a0851d0c6636546ba838701520f3c2114d838a6a1bfa6b1c3352889351e1e79769270e108a68fd53706ad33a60bd8ffc99630c8418e831f1b362e149cd8af297db1bfc5f681551ae931ae283850909120f3c62dcd572c8a33e25f6c51d0a6a5cfc6ab8d7519f22dd6244972695c30a1408189e3ab8e0c42424c3b7073120fe142869f0f091cbe08a96908d631aec35843ed87da358a2f0c6bd05a117560ab935089671224b8744ab8a5e1422226c22528964dbc2ea43ed889a2b841f6832b1b15113622683ed1b161cbc62d822106522dd414284ab096620fc67485e10f2e523241fc72f18b6278c97e97791a3d17863978c5b0dd6192c1298d47091220fc35f86fd067e2fb2255c72f18b60a1437589e30fbe4bf42f483cf19d2094c68f8d4702ae040c2438311093e520c25587968967278c97e85710cf6360cbda940a889b0fb46c5832916ea1a9468f43ed8e5e316c259832716ea0a144f192fd02b60fb4428847d291a0c342f68331089a14221f6c72f18b6056c259832716ea1a7c4f192fd22ba178430b860b0a1232c46c3852f07d912ce57089e325fa21245f6833f096521263978c5b02ae21246c3822110161e6494592cf266e147419b940b04c2360a424c72f18b6190cbee8bed05162124a37851d0df5319e33d850c87db608467443e787da17841f34bb38aea15cc2ec4ad1a68207aa130c6391142078c32b826093c7278c3cd872f18b60cdca0b49e38cea278c6c3885b15a2362c305915c95a31cbc62d828506522dd2377c6130ddd278e3cd872f18b65f749998bec924b0ccc99981e326de0982424c72f066e316a14dc21503ad08ae14d822b06351f6603e809e8e5f358c18f8ae10642362c18e8b75273621443fa833d09651ac631d92e68d5f1a94355c1030561138e30b928c8967055422685090a0e0f3c2448ce92c8a351a226c51d0a5e582c674435b80f6009a133c63b070e15c4397925925da1f0caa6884c834f039401b80350581056632397bb06b61692072c159089a039427180770e16069c13384a70d5e0c74259987126f912ce18e884901ca099c0ac844d09c601dc28f93ed034e121425386ab0d621abc34186432fba4c5c29d87d9173a2ebc0ad84672d26141ca038e9d0ff216a43f3837f09651f6613380e502b21b5422640e5889a056435780e5034e33943fe80770e1635dc9cf97dd13c5069e22681a702b1149619f967a81cb056422680e5034f1c1c0d3807681cb0564226826709b6121442486af1766039449280770a4a1c2c3ec8c6f067a2b42072cbb3089a05643578c6700ee039472d8c5298cf099c2539317081e14f429d4bb3881e0564226826709b6121425388490d5e0a1c49280770a4a1c2c3ec8ad1176614ec98b4bb3867e3002568d341270a365a492c159089a099c26d848510921abc07289250fb214746204925a6b235ca271c1a709c603923ecc63b2cd5138e3fe844d04ce12140ac86b709b62124357831d2fba0cfcbf6967b26b21bfc37e81df021e1474319931d0fd21f9499b92fb09c60f3cb3592810c59138e67d977f19ed069e07287fd02b2099c35b844d09b61c140d3831d2fba0cfcb3d86ff021e147498e87e525f65e44a41815b1849069e2268267090a056426d88490ffa5f7419f93590dfe1bf428e863319c259ac6b740e58ffa11340ac81a70dce1c143ec828715a2249418e844d02b20a1c6278267089a14c40ac8115287a1fa499b92cf050e21242b78643270a0cc431f96d1064e2a3410f84e3289644fc0724ad1834e11340ac87d910921844133869115a236123ecc159034e1c14088939f034e212430886910fb2340c5c847ed8eba08e23ecc159034e1c1408893170a3a099c22693e7089a044498b851d219d069e3fe844d04ce1214357831d034e2ef45ce8531044a0cdc9a38be4834f0c743fe844d04ce12140ac84db0d5e1a441438c29067204540548531287a1f943f687d90ea606a4bc481a693c7314c1438be481cb0394651492599c24e7c60e47178ade1c5a133c9e3089a05643578267124a0c7498d492584ce278c2268159109215bc30887070e0a01dc18e87fd124a0a1c1128bb321ca2f3a492c7fd1886306c32193170c7e02a428e8c3b278e4394222821f2dbe2a2a133c9e3089a0564424825304ce1c1c3828077306a14d4a05831d02220a1c6128c672da2205c97d9785189d099e18e8159089a278c3578849124a4fcc38580770a6a1bfc198870b00ee14d4a0585b504a649541438c2918d602a41448267103a196c3e4943318a5495630482530ade2e745de8b1d17c924961298643306a01dc9cf9255050e24944908be5035e2ef292ad3bb1852314cbd983cf0ff620f492a943318be2a629f9c44d02b21abc18e937ca6374c6c5ec537d98020a1c637531b850e311a4f1c33f13c52c76375922693c7056422689e300ee4e1437f853526362c743828d3a963b212498d86110dce056422689e300ee1bfc29a851d270a5cfc2b7870519ae0c7458e8c42a637056422689e300ee)) (q (ReplayFast.packedGroup 6 0x58ac04f50f18ae615d434190f10dbd5b6e2ba8579041607b2ac9d5931c9159ee703818d1b8959ae01a85790aee02040748026a85f056c291942eaccb11f43c9563d84421e12717ce0b1c46165c70a4e059c5238141658e2eab27564c722560b8a9a3aaaacac5730aee1a0c9af837a9d4f3a9c72754d9a9b20ecc1d88ebea9b35364766556d8ae615dcaca4ea79c8a165c72b4e678aea15e4ab64e659d4e15f47324de99cce12646f455b99b6236dc24c8d9eab6f0aecac755aba642395aaa6c6a12e054c2e9858e88a6b737bc72381691c554d4610d85730aea1a0c9fc935b26a153863b2823aa94f511cc04952ca91b0354b15929aa6e74dcca44c16f02d63792a3ac1571269519610d895ea8af08645d941d78ae615e40eb4e439b4e391c1188e42a88b38146e181811c494dce9b98de6a81b0f1c5d9540784164c1a9f9c06b00d22eca9f6ce8b1cd208c46dc53e79cfa397c1188dae9cbb07fc1018e5ca6df15d42bc936ea7cb083c0f5536f84f607aa9a8c5f90be619a2255c3cf09550a6e14d95aa86ef0fdc1bb534f8aea15dc2628398a69b39642be8e72a68f17e42f9934ea64715d42bc958529c14c86adc8e42902b03bc40a429b864e0a6a98ec6e10ba54c6e2038518a61737bc24c8e80a5eb083c98352e78ae615d4940c06b00d2175a92ac5750aee5b8a122c5730af209140ebc21103ad4916ba68796a48339a42be8eaca47b17fc2b985f30aee0ef4204837aa33739346d8816b1c6143c637083c70b314396acd8af2a02303bc97a4ffd84160d5a7c1c3c70bad366e7c185d69b2758945e4c3c308fd2a4e1a08d829393087cc0b495f878a2eca4a0c9410a9e1534922495592aa2bcc3848a931b312556383870b2e3925068d38549234124ee27794a6926b15c431d8bc8925f0f0c9a6492d80ee0fb23aec75d0ed110ee03b89c8865b10ec1968a8688772a34296825315150cb62978a8c856b173c2e88072803324b44a780190ffa24d200cc94712be24b44a782b508760cb49af893b0a5e0062196c6851b25006649784870032259434b895f056a005400984d720ce1fe43ed849f1d96059408188bf065a055444080971e4110ee7fe801992be24b44a782b500960064022805d09ae13bcb45843b127625044978375126a366c4a390671fd61fec4aa9337161216ac2de884d0c59366e295894688771a9c21d855f0dee17c4b1e495f925a253c15a896b1b3613bc4b28705262e257a6cdc04500960ad4496894f1b36404449a894712825da43fc87db091214ac4b584d712761a7424f90e5070e502c31650e5925a253c15a804b002a004c9208561233605940b49144a023117421d4d9b92d6366c4af892f125a253c15a8057009601743828965219e13bc111862d128224d423d8387089214c491e4d9b856a4c5a496c2b500ae012c022805d0a7a366c21d892d262e1202496c04b008a24b26cdc9351b3614f415a8057008a017498b895f08fe113c05490109b3714844a3492d8c960f44221484f80ba016427d44118c8a012c02283d126450ad615a8935125a016402e853909f50ad6496805900ba140c208892d129e213c4b590cf0c5a15c415a85c912be24ec4a3832b0dd20f3cbd988812e421fea15ac411125a253c427896b0c4a1ab42b984d71b364bfc95b82b51276251c45f8fcd8d4a56a2427c0170e0e1c244b2895f0d52190c2e4861d2c76163442786de882310444b5892d12aa253c26b893b0d4243944a34411881e015c496805d082211fc222894f0a3a01243838965218a18b431d80a9128e4f1c49d4411925a253c878896b08221c1c4b2441192aa43c44b586110dce15bc0258049008a4954862862d0c76190c9c283312fba5b7c47a88810152078c10f8fcf1f9a09a42089474a4ab43c44b5892d129e1c244af50f192aa24b44a7804b002a005c02d805d219e18b487886a7227e257c2eb844f0b5a1b7c762923f070e25049bd82ff053e4ada89fc61f0c86617a878c05900ba140a872d7b3090e1fe43ed849f02060ca445f50cf8c8e5e1a844c6a727c93ff602c805d09fd24b64968537126924b62ac85531ffa156c02580150026011426b9089125a05e40b38fa8a11306048cc841523413ff60258045008e43c487984151f293a762df85a29b37162c35392ff0dba36560a784fa9b27011c02584d4936726cc4d880268fef1fdc3724d85914218b21c1c36b070535d61b58d84852f0a5c34741598d5216f40ac4d5781420294311807c9a63039ca2b4cf980965992636c097281a20ea635c2032b6d316e99496db04d12ffe1458d9295e735d45ff832118da055c67c8c5b18d61ffc99d833715e533e65ff832118da055c416833115e61e6c2918d30996318fc0f192e697ff366c5ff87ff267632c49e98c6c9963366c5ff92fd10b632c262dcc5b10592ffe4168bff18da0cf467c8c5b8a42147c62d4cf997fe31b419e815518d52ffe41681572af633e45ff96452b46355a5ffc157105a0cfc5ff93330a464a2a5c2c2eb12992bce0ab883b15e60cb45c28d8b850a5222698d2fd290634c25f6c141294920b61f68d751b1631b40ad8bed17fe0cd4145882d19f2094ca9e8d571b2a122429681e320161e0c6b1482d9b1631b41f68bed17fe0cd46ba815b1d3a355c29a86fb281618cc11280a9105a365499087989d3b0fb46ba852f079e) (q (ReplayFast.packedGroup 6 0x39be09c8e21826e3a5a709c0c52be5383e72081791c45354676695f71d79352e7378e0f1d210ddea808d510b6616bc6a5420d87b60dea045c08b03ea0ddc718820c9c03195c3678af286ef07d470981f51c420ddc2fc85570df50ddeb5e85730aee0ddcb2a8e0086ef0334af783769d631954ac343778be617fc1bb4eaf8be617e433293bf1d823b446fa8ec89d5315241f64d7b9af60fb2739c4cf1cc704fc0db4e219c6207d270ad59b07d938066ef85f30bf219949df8dd91baa37d632a8dcf8d9a2bca331c5730aea1a0c23685650ba64fe437045b18ae615d433185988aff0b6c733453f8a6a06da1bbc4091c410bce76484af1c39076624284a2811707d46fa808b03b20ddc106d6bd05e5076601e80a70bf217fc2b985770d06369c0159373016a5af472a8e532ada38fcadb91951ca210f4727837b2caa3924371841507b6395c09d86d30b61022e6fa80a703ea17e42ff81d91c2a5af4ab68e3f087a39cc045959d2bca4c5429e855719aa08342bf408b83ea029c70a8e3f1b9e39cc2ff956d0bf210f401c86890d161a0c731853f0aae3aa4045805d2b3914fe0fa956d2d7a38040b68db71b6a14fc6dd4e0183ea55b4b5e8df91c0237ec29fc4150a7d3aa670a8e73027e1a2ca0e812306a20d1c98382e09ce738fcb5e8689099a155c7094e639b6605b46fb4e3f8ae655ba6e7c1f51c2a55b471a80a71c6610546e7959c8a7f12a429f857e9b9f38cc2ff81f52ada17e421e96bd1c721a24035806f2cc258242668e3f095215fa0f6c68909a23ae46e78ec883b3029c0fa85f90bfe15d4069837703b24b0c997843f0a6659fc0db41d983ea398c6fa81f50ae615dcaec96bd0ae615dcb2a8e731c423aa476483a301760f6c01e85730af23b440f68eaf03b239a401782012b3a573498a8dff0a7a04d4b8241ed9ce617fc1bb85f9014e10f40f68eaf80e256720f6ce3d02aa3b442b985750af2337466f85af0b2e338c73c979d03d93ab60fa8eab8ae615dcaec4e738ae615dc739837b1d530ddc1ff8ec09d271b847264e8186a63a1a739c575081e4b0c20a8e639c420ffc75c4e4d8bf215cc2f985750ba6515c3344e218ae615dc1bd43778ae615dc1de83769c2b48f4ace420d841a3b0c20a8eba99a317e437d457f83ea55b4b5e8cd12b2a15fa66ace2119aa12a42568e1499ab3adc2588e1899a704fca52457f8bf215cc2f9857519a6335466d86110d36457442c93710afe16ac2d685af0cca4efc416435b808e03bc1ad4e31877a5672709d3152b3937d62fc8db1aa960582677c5730aee5952179c2f32b3916c62b9857519ea33bc2d685b108ad0bce1e08e571ca639442fc85f30d06565c6d840e981d20bca6e7ced11c3a1b34257950085e756740378106841b105c20d8eb483eb3ab41068df52bca373c71881f505e639342ab8eaf0322384a6e7c2f31c9a0834b5f8df49b631b7433286cd0caa20b2410c04528cd1e2e06981b685e708346fa95e505e51c361fd851a88b318b46228387184d0bce709820d1bea05e40c08e312b3e373a0fac1f51b6208346fa870d1c9a582c37695e52b6e384c749812b08b20bcc2a695d51d550bce34183ed0e221b8443094c90f160a84179470d828a5a7a0fac1f50d0636c47548eab0a920fb4370820d2b6e37d20fad60b065607d46d8820d1bea17fc2f986830dee57e474085130036569c20383ed25364b9cb3541f5841a37d42fc85f30d0607d475581492c165f5c3328669078e0864ab1851283eb3aa41d784d70c9a36c41068df50bf217cc2ba85790d061bf433485491d6256141f68e730dc20af41a58e632bbe39340fa8139018a014c3ea882108b61c341ed86ed0a2e3ab26bdc5730aea35ea6d8cdb1041a37d40aa8e312c5e3aac1068df50da258647495763aec64a6ab35d5b725fd582e28a8eac9b633ab428a8ead2cd636c4726820d1bea0ca4ae64db1865606acb058db12b4e5e1e1fd8006ac1708346fa816b2c155c9e00d9514acd708346fa86831a1a56dc03b83ed0dc2575619494c8aaff17ccabf559f808a59aa424c5750aee21228cdc3290a293a8606681b69d0317fc2f995150a2a144c00d832b080e509c94d420d9d0208348cd83571d024f84aea4e819d42466c740820d1d2617e42f986832b3e3ab2750d19b1d020d1c750941d260e0954739571d868e17e437e55dd86420582acfc5630ac23aa475586e10cd2196c3688af2a337466c6d8816f06a639328cdc3532d465752758c0411d610d6e2bc857700660d6a758d4071ce511662b9857503e6081c1018eb11d02198c1e285d6853715cc2bc829a841b083422c8e4c841b083406d834b1d422fa42fc855d2e39116622c820d02de36c4b4e8eac88b338c422c816d1b6111661a88e4d1c6211640bd8dce88b33934718820d2b4a05fc757420d841a39cc1a78e8104ae373ca8e845906a2466a22cc34f1d020834739802d00825c9c0fb83511c9a04c475495dd04ae373c32d872b0f9e484c207959f08b15c9e75480c7017603047408dcf2e4236c2aeec39f2bb908361069306abbb15cc2ba8ea9075e577475586db2c355c9603c80b301555c8603c809eac1738c4b17960aae3b0cc4381536f816e030c6e552f58bf217cc9b792f50ccd5c0e107895eadd70bf4733567bacf605e40bd8dc09c1f0b3c70755638bfe17ccab184072dc7) (ReplayFast.packedGroup 6 0x1a0c37185730aea13946f4846329ae110c76644e58d161a0c16085730aea2f145e38afd0fe25642231c08b09324994ae88bd688c306e405f80c11d0e04f41a98e50871706e4060838b027a394405f8e80888715f45f8438b83ea02ccb4d838a8883022c1b2857d269a56241658e0887170f0c0dc80bf016a04f4059808b06ca15cc2ba8dc51c8e0114677835b280e3914753838b269600dcad58a2a8717395c70385750d06392499186df05961b3c5fd41f5837204f40fa838b0aca157c72a438b818204f42fc8e5106e3156c37d41f58d1207d429a84ce83eb06e409e81f506e21104221838b1c0e11562b18e1c8887394c2b18ec88883022c1b285f90bfe17cc205839d8aaa1bea1c5c53d017e04f40268051011615cc2ba838b1c8e393c1ad940706b212bc753838d192e35243d6836b0fde13921c5c5f90aba1bea1b8c1f5037202d4060813d0bf217fc7288e171baa3b042ab8ec3087202cc0c893e31c6907d60dc80b50182022c2ba85771092594c1ce8e171baa3afc76284351d8612b40c88e352b3e37e424c8eae83cb159442481d1876e56c20dcc13d2e3a369a09ec0bd016e04f4aed8d9d037236840e881791b490746b5281851b7506e605e813d03ea576c1ad8dbd016e3674a038dab19de36cc2cb81d1008a40440dc41d1811615cc2ba8037145615f46d441b9817a04f405b8d9d2bb63694044817f1b7504f691e857903ea15d4ac280b72e4a04f46ec84551ba2022c0fa835b1bbe15e42b982471b8e15f42ba86831b92165c0dc86dd1b1906e61ad86cd1bbd06c63698d8c827b02dcb9284551ba2022c0fa835b1bbe15e42b982471b8e15f401980b30aea0f0c09e8dc11b5a37242cb8a2d26964c8c6e682cb17e104f61e1813d011602dcb9284551ba20d640fa835b1bbe15e42b982471b8e15f401980b3008e050c9a580731b9a082c6e4859703621ea4a3583db08f6585498b41b18372014402787590eae20040f281d105da16e209ec0b72e4a11540fa85790ae6091c6e380330bf217fc22189f12c2a00ccb92857903ea15cc12380b71b8e11544f88047081e3744045835b1bbe15f402880b30d161a0c6ec81b106e23724105857f00e6373409e84411b7d0dc604583590afa0e2c3d787550f4607441b882a1093249ec6df41b183ea1184231834f016e5c940fa835b1bbe1a0c37181b11af527c620780b71ba2022c0fa835b1bbe15f434485731b8227c41e184611bb2134425781b11a8127c605b8dc101160d640fa835b1bbe15f402880b30ae615d46d78dd92b6212bc1c48d4913e21ebc2cb87a31b920dc4b6d820b09324c8c03981471b7d36be05b8dc1011615f40fa804f016615cc2ba8dad1b920e2c2cb87b5145a1d649a594e51b9936b602496db26964c8a22ac0b72e4a11542148dad016e07d4b92808b06b6377c2bc8573048e371c2be83b708aa10a46ee934f1bb2150c6ec8ddf011636bc24c95e51b7d36be2b985751a32119469293bf172d36b66ee81851b8133be21584548fe3022c1b28e650b2e4d3222ac5750aee5a221adc3c50b610b6e1ac838883eb030c9b78dad018a3a1c0fa818529c610bc74641f59c1a0d6cad28e2b02fe3a32045c1f52d7a07d42b985772caa022a106c6831d25022e0fa8cef0ae615dcaec808a81d315cc2bc8e6d048e4e2a045c20d01d207ec16d87f10116115410681f3260d115622a8e6d1c1605e471481812d42372222ac57f1bd605bc6d542db841a1fc404582bd028e4e2ca768e6705b6383c15e938b1cce0b6c1008e0902f2389a106c7f103ea33bc04585730aee083422a95d9028e36dca76816b1c71115610681f519de15cc2bb8dfb06f60ffca338db6841b07d4677956d011606acacb81f50ae615dc10681f519de55b40458daf19de07d4ab694d90fe203a471f84551c06022c09c82eb1c623ab47098db500a61f540b58e411bee58647194e41aada39040a396512a0139062078df91bca116c20a86591b7e4cac6f74db59c06022c09c82eb1c26014c3ea8db49c6333bc0fa956d29b21fc40748e3f1c06022c09c85730aee00b402987d528ce57646dac1f52ada59446da44559c06022c09c82eb03ea55b42b985772b3a0dec03783ff2bb6384c02987d508aa36d40b5816f2a01384e016802f00564cbc6cf4e039d7615fcada4daf8166384caed80792c9d03a66d780e91b7936be0fa8eab19dd1fc60fa8cef0ae615dc7188e030fe257646de47f183ea33bc7188e030d061b8c0458e6f2ada53642b9857706f655bc1ed83ff1b6636dc6da8daf00861b4c2a580c50fe257946cf802d2ac51fc66d980431b6e1a242688da1095e27ec3f84e319c62081410382011cfa091472f4e319d3e080c0ff8e8f048a39aa701ce3101d3022c0fa816f02d6380c0748e409c6338c40458e6f03ea33bcab694d928ce022c05e802b03ea15cc0b5956f2ada15cc2bb959d06f601bc1ed95012ac6010cada95e51bed558e02987d52ca154066fc94ed1c69519e0b7808a9c63022c0fa8cef2ada38c40b795d69c7f38fc0fa4e31811607d4677956d2b3a01bca76816b2be933be0fa8e3119dd209610d8824a65f36a415e8daea47b03140618e132e423a1a8cace3d02d237fa757c6832b661b746844cef9d5e33bc0fa4ebd8d4660626d6c0c3017a36b275dc043008239d275bc2f31d713ad668e87051a41)))) (q (q (ReplayFast.packedGroup 6 0x1942ee836b00c200d401c84ff02ca079c2da8db71c2627e20f3c36b006a00dc01c92392116470475984950d8a0a941c941658072353446884db24710486220806100c6019436485dd02ca13fc0908d4d1186234428796f682cb018c03284410bba017c01a800b04a614d405686fb02ca26346dd896d0b6a02a47c241658bf617c401980390a1e102a090c06300ca110436485dd006a04844fc89770b6a040c287909e8243019403084ff00c6110436485dd0066003c00880390d6e136c70b862b0a1e5c2420583950bf6079c31580390066143c20585fb0dfa019403084ff0d2a0034005832102ca0cac19f81210dd60a1c1428895122a3704c194e17806a26346dd85b521351b266fa9835118625f44bb83210dd21adc364892a93d32714030803500720194c1a88d509fe27a40818e1389b6421a2f7c6e90bdd383630f86430ccd3826220800f00220194a9e8647281614d42aa839503ce381e30f86689c07502c29a83949bf7380c1948dfa9c07073cc1f952c9bf7025c01a80330072233447386a106d65b1c77b8f550f320d1c41d81691e5937d628793809bdf0a2c2824dbb9b7625c26f5c8e704da21d26f4c31f12d1377e0b590329bbb040c5ab4dd98c823a726e8c61d1ba1375601b80390c3a163c6e885ab114229126e8c037007261026e6c03926ea43145154dcb864e0c7443f4dc9850635226e3c69d0c2e494c8334dc1820622da6dec10311c536ee08188c29b430dac6d04db78206239a6daca31131a36ce3548da89b5f1a8430a981a9b5b1c744c64dab9162110444e4da9806e00e431385928f5300dc01c87a89b434e6c9b5925c9b3b186c9924d8f83be43126c6c5bf0db935d64e78911050e254a44ac8950d9221fa1c1c033007235d443a838311bd35d601a80391aea00d4019889d1af7025c0818efe9aa31b4436792509a9b237c2da88e69a970bb414182aa8e7b00fc39e47438e86102a6a4c56f26c5350624493ef286933be8278f3102da443a66ad32d0bda4eca5e3c617244128b60ca818d218127c67de81911f1125562a986fa90434424a5b90b8900345848d2857d231d1fc6abe85068fdf124c97847b5a0a25e5488847ad82ae56f23d4c6a928251d661b580971e911d5e9d791ae8eab102c206874387a211fa090c061001a048401a803311e624fc26d811520523c2c0b690aa8e1b248c14389688dc7254c22089688cc7244422089228b73184430c889c8b63248c47782ed14a9139630c963c88c71a849eb4455806e00e4313845488c34e4ca234455af6e163c35485da888711246c744418d5a611a21cc28f05ea069a20bc4ef29290e3e1ac80530f6e53bc1c440cf819e5f921c5c31f02b90bce04280b0857b01c41c781ea847f088ca05839a83cb53240729628837308fca0740b38d7a54a2028c33f1b05013e0279235082a48ba027c41b082e48b2002c13d009e381c00280510166370402296352c2206e470680c71c2e0fec70e41b98ae615d4341821906aa09dcb07931c8167013c05d80b91c2e0d6c706405180a204f40278e07000a02cc70b80bb018e370470696110656388c2b985750d060d5413b86df036325546bd40b380a204f40278e07000a02cc1fd94c10656146a059c04f1c39014609e804f1c0e11540278005027a381c0288e2301160d942fc85ff0be61a0c70b80bb1b8258d420185611c321b743328df480a304f40278e0700a2158470e4051827a013c703800501160d942fc85ff0d1217cc2ba857708aa385c05d8dc12c6a100c2ab84cf2ca610e4a71404f800a013c0d88051016607942ae85630aca33540dc83c50b62198cb1a81f48373022c34186890dc213442b9959b1a1235341b581ed08da326a059c005036206e400383fb2c2207d400281b10372001c1fd80b32536006c028804f0ae615e4123835b26465b6cb4d81d12a2a212422184631d3506e602780b32d3606c40e88849057a022c027800504923a2c7648eb901720bcc6ed963507b60e2c24c81b91bfd0e2e04596632c190af619581b10e1a00120face8b0172376a0d8c04f06a6001405995ef0361075e00d929b03730c9cae641b1abd2372c05d8e8680a30d44027c13d000a013c02880b3003606c472380b9015637120d8c01b013d014609e8e25000a0134b3d404f827a00140278e512d3a3952027c005027a02ecb928dc4809b00cc2bc8577104100160dc80bf03ea0e2c23081d1109200147418e0d017e3a24257813d1c8e02ccc0f80bf016a372c059808b06ca37bc985816d012a38acb06840f27c50016230838b03a221240dc80b5027a02cc04583650ae615d41ad81b1000a0b0cb6d83551c0e37147298e571d4e393c2578d4926423f8415e9372800b501c0d8846106b60e2c0e88849027a0134028804f0116075c1aa8e531c8a3a9c7278359095e0e343a187b5000a580a0ebc1b1027a0d5470341b188c20e2c0fa813d03624c8cb6d835b0d061b8c0e88849048a566c2b9857517ea2fec5eb87f11aa106c699196db06b61a0c37181d11092564c2dc81b103ae566c1f6844105960b241a68e7088830cac2b985751c4609dc4aa41b18d061b8c2b9857508c638647118e2f088206c2231c6830dc6139423145b9a6465b6c1a68d4a89cb022c1b28573059639d473d934d095e1b4c6a641d18d12074426844639d2e0b2c73b44438116) (q (ReplayFast.packedGroup 6 0x1c2447588d90ffa02b446380a9058a238c1cb82a5119a0b444688531070e403c32a93c711a90b463fe806500220b141cb8061001a014429a84ef2ab10b16007801100ca4d6470196c2854b0484477821d11ce1c14475870911b21ff446380a90016017c056806300ca175c3d4845504fe37ac461847b08923f7a146c34126ed08f6a9681cf2cc9087610e812100aa188c2f8954b065d08769cf97dd043a1254090823d05060b1434c828d054a2782162c963146e4ccc9b08dd4854b1a7c14182ed0d720a3401b8039139e24e430e8dd10b1e0ccc4e985ab28a10a3635c8121277600dc01c82871aea251430e8dd10b1e0b1424385ab2a5108f64888663123e23cc4838dd10d3e0a1447f8915090e1ad49c2833124d1087624a8121047a5f7410e8922847b0b0c24a8121047a295410ec21d065d08f635c82ed058604840078643047a25a4999833305a21e645718a49107a22c4ab3940b2dbe0dfc28e8445085226ec31f8d42847b0bb4031800f05864b2414186a30c22087414681cf25f216ac2d7961f2e964ccc11e428d850615ec43f9333050e0a9210ec6110c861a8c2bd8033001e00dc03180650c465b7c13b8445270609442ec821d2682559ca0583310852457441f885912660a344a24495afba15f424a88ea8afb5f7445b8643024223bc01c93752a96015446f88bd0c461a6c9a98874892b4e7c45b88bd050e2332221c4430a9215348264443a122153c8274441867e1bf2090c329024110ee0b781691e250f761128924872725745798919050e275a16ec0350066497a0f3c6a3290d0486090805f006a00cc006800b001e018c190832b03ce1a9c16e833106860d1419f83470156057437086df25920a7c2d5839311b20f7445e439380c2003408e800b00be02ac09086ed006a00cc01b83930dc6252c43f81ad039e3dd4783818d22010e4e031800f2592002c02f80ab024211040308035006601941c98a1d07bb06b40a98f75220a095c8814393850a1bac26b856f0d46529c2cf88790aea502c95092b70a3a120c7f7889085bb1a9c190812108820184006800f00c601949c286ff26821bf42eb85f926f61b7414f92b709f5079e090806100ca0cac28183210dda00d401b81e70dc6252c49c8963117a1f1c43f41e783ce2354190800d0016054c0ae82dc870716d44e442dd850a0cac112812100c201942818441006a0c443cd874b054a040c0b8903d24ca15341f642a5939e276cb7c888c83cf0cac11281e7024211040ab8513054a0a14188879b25fa0e0c21d957b05b90e0e51b89db1156537c08187ac85bb0c84220803300721a6438582dd2fba51246ba88fb307a222216ec9d7146236dc3d688a6854b048447588d905ba23320f3c32b06420484220806100ca140c15286f10706079cbee8643270a0cc41a286670b560e4c51b8963294e22aa1c9c121088200d421d8d75072623fc4468ae312710e4e08184e12131079e090805f006600e4032875503cd0e0e090832111d6236446688bd05bb0a1c45b870b2fba239a152c44100be018c03286f72fae18ac2ee827f03ce23ac6f58d4d2411079e02f80650242120403184410bba079c51889d71b5a229a0f3c12100c2019428182a503ce16d44ed89910e3a22aa0f3c035006600dc01c81e72382418479e91c507c236ea152c1210882018402f806300ca28dc3858a1c83cf073c455888d03ce22120b2cec725aa5eca027c04f200640142099000824304840b2825d8c3e5e843539385262e190c2aa85530cd20d24370416582ca0484b4586a70882017c008806300ca09744b889d70ffa0b744cd847b13a60e5c2eb84490b5a24ec91f8387138109760b281212d161a9c220806300ca1ff416e85d70dba135c12e851d054a25b47f589a2854b018c220806502421a9c16e85d700be5a2c3fe847b02ca00e431f82a512fa283c505836b08850b763fe800d001e0044032864728164d0429a8493072a4a84ab382dd0b510a96243812102ca5a2c353844100c601942eb86dd1276135c12e851d1fd626344bb966d131109769fe92fe82cb0484b458441139e261450387fd13520594518844918ad059622081210ffa26a44e78a070d4e4c5c30f98352fae15544f7955518d20e1c515412188821bb4030800d002201940908a3702ca37d4c1a8985139e27bc24984ff09b6097404b832b1b55097622089cf006a00cc01c95b91dfa040c46f80e5064654bc6ba4165888204844e784410242018c02f806502ca26142ee8a31146e00cc12e832b04fe2274704826d012e28ac2d98f5084bb0cac22083290705059609084411462018c02f80350a1e613419589cf11be09fc44e810304da41d2090c121142605946fa899113b61a84aa041658656048429e882d13b6018c03284410bba017c01b803904fe22ac13681651322143c90491f90afa46ea0b2c03300721d62090c12102ca0974c2689d7065623342da89c911190976195812112e20484446861306420594090856f043e275c4e289390c7217ba0b2c1210c9a37d44b8832106565f7449c888d11fe08941998dfa82430ca434a844102420dac0b2954113d105961b5861307b6017c01a80330016003c01c806300ca17740b282530a6a02b423d940b03d60a941c2908b1d663d7c803923723ce20246db8dbd07ba0974b4342a58b6a16bc51f416580c6) (ReplayFast.packedGroup 6 0x17c055804f132a00cc1368a4f270a0d1c0ae809702a63c3c154cf0503023b52152c439002101560908054809f048400880e51b52013c5278621063a5f744b480551246295418989e0809f0484008804f04da0c9c458404f824228ec326806300ca013c2ee81210c7200440078063063a10e44b492c912460894199974b273a2922027c64d0022017c031804f064e09fa027c1210022203c4918a3b0c9a0034005800f00c6019402785d70c8e559c18e946112d255cc37d84c102ba27fc10ec11502a64292027c1211246018c00792c92e9629242d681e323a90046008821d054a0aa402742a5806e00e4b65858e809f087402782a4843b00449a0821d001e00e403180650bae176c1ca86fd0be25e5a027c3df009e1254054896c855300449a082a9009e0f8c1efc011092a08741ef43e3931216b44c242a58022002c02f8495015a3ffc007806300224d040f5800b00be125405682a5006a00dc7eb8fc91f0a09541538fe7069e3fc2014c0a9066e3ffa008c121067e0cf4008802914aa1c344f0402980220cf415480290e0a258a014c2a900220f8c1988495054a104c384870507da0b14522401180220aa402781210052265438489808053125400882a507c60a0c19e8331055204840148db3083221c44dd8a2712d2285c0d78a3a88330a9430582d10e12252a168c69f2d5500461f1833f00c2003408e833d06620aa424a82c505a212540328011072e0a94141804f083218b44e9898913ea1bac42184851b661afc3cb8d4914551066005805f092a02b40908419137627fc0548387022a3e3a20cc1e30d7a18e41528283092a1b9c34f8413126624e449f84852f61104e42183dd0f32195ca4f43e3867a0cfc19882a9092a0a94090892311e60a1442187090e0a1e5c485891f058a0b4447f89152f4a240a154c21d07c60cfc154891887c70874027898d092a0f7e02f80330072019437f86fd0be217eca8c840b0aaa11fa154c21d07be16ac1f18a3f03c61af40908a4f055228c430886e7001e002c0068495002226cc1528331067a2574112841910850f8e007806326825d2c19f92c887bf08740908a4f055228c4308800f0016003424a801113660a94030806307be0b140f58a3f07c62bcc20989f90a6a01445078919060e14bc0f182ed23b9104e152869f2a8e21321f1c21d092a0f7c1628a3f00c60aa403285d700220e5c007800b001a26cc02f80ad05a227e41c380a9201d0f7e10e8121149e0aa45188611054a1a7c24a804f131a017c019803900ca11fca8c86fd2a960cc420942a9809e08744c6806300ca36cc22a9341067e0cf41c9404f892a013c10e89b10552114c4d2812113760b141ef83e30e0a26da1f1c2a5024212544dd821d058a0e544d685710d3e1b9c00780392f2e0b442f8899f0dfa552c35d8331067e24cc4d196d911f50f7e24a804f135a08744d881211376185c152869f135216b4631899a872b00dc01c806300ca1ea431485db0b1d0aa60908495009e26ec30b82a50d3e087402f806507b611ec00580ad001e018c1548889072a0c7c4998285044a1e14198825904aa4d04362439580be019410e849507b611ec1528035006e00e41ca83df237e4214153834f24210f7e02784950552222410e89b1024226ec38289b70f52266c1b589a8872b013c24a821d136218e409089bb0c2e0a9434f805f00ca0f6c23d800f0022018c3848705134a26dc1f182d1058a20c41ca81eb135a19748ff859723a10aa624a804f043a26c431c81211376185c152869f0dce017c03283db08f600cc01c8063045e087c136827f1e9647dc74283df2605013e02f8065043a12541ed847b001602b40908061001a013c154841f114e22c422487090e0a226445586ff05a20cfc08f889110f202a408a8f90883f0aa402f821d00c6013c13f8065092a0f6c23d800b015a087ca05841f015200cc01b8ee11f8a08c47ef441f8c360f2c152821d024211245278a3f0dce1a7c980915c85530aa4152821d024211242238a4f14461a7c29a89f92dce283a154c51d01520aa21f1c61729010aa602f821d00c6013c13f863f0796019424a83db08f6002c05682a5024200d401980370072400c7708fc51efa3f7c20f83e304620aa43e194811161013e31f83cb00be019410e849507b611ec00580ad054a048401a8033006e00e402780a91bae400c7708fc51efa374c1f182a705523fb49fe851d083e1f0c38d925922ba08946f4404f8152013c10e81210892293c30b82a50d3e1b24209d2d712b9013e224821d088e288c31f833101524d040278a3f0a3a14d44fc8a0f070e351a027c05f00ca087424a83db08f6002c0568033002200e4a858397009e0f8477384131dbd1b26005805f092a02b419e803300723fcc1f08edc8d8b07ac7e7466384da5b4a24ac21d092a58fc1988663067e0cf448c895d28721ff4511942f141d198eb1f8331054a125434f864b0ffa1c2412986fb13d614745018489067e0cf4485894b05061afcba745b18e121c143fe83ec8afb1c243838af2892b192c24a86fd02420a94198833f067a248c2d889690506088c11282530a3a285c4ff8489108e1afc08a974f2a6a1e5a24ac1210c960a9412989ff0dfa0cc419f833d124625a414186bf022a0b4c3c192632916285a152c21d11ce18e409088ef00be002c00880650e0a))) (q (ReplayFast.packedGroup 6 0x182c3828a430ece238c44f4767815218dc10f826d046e1d6c3b38ac904c60ce419b81df1226210431648e391be0c7c31648df805600b40a995c72a9d235601580312e6521b64368617130e11b430c984f113d21b601888d510b2215c9b887db11a228a44368a43306a27cc3cf89d090db21b445b48d5a2ba1a744e848c7805600c44638a3d11aa261c30b8a09079a0fac3dd87bd0f562164468915d11be28a43498a1f0c3a290c2e4938891bf231c51e886d23661c1c51488b71485235646a8a0891b3553c31648d591aa2742119d7d1046523564638a3d0d3a121cbbe87db10ae52c4c10889e91a300bc01888cd8d36161211bc02b005e08da463c7090ffa287a005c00b125d230e0059350856b002c15a48bd801633e245bc00b1c3519b6005866c86e7002c1b948b180164d52455c00b2ab5229e00593c284eb002c13a489d80164da244cc00b26b9225600593489123002c95240278016009a039c00b00e5223608a83cf091202a45e6438f87420e3a444c1ef283e083c37248858d121a14c15487f8c8e07aa43cc00b07864cf243ac33517fd177e37385de90e30ce4a3c4393829a0e4a3d6c6a30f590b4614282d090a701dc75a483f8a56351a226c337089920c619b9288905b1a7486f48278dd235fa407c69d30a91f1e34e8d028d931afc36447c38c2a3af2230c22108c11ea62228eb0852f15e414b479f8d2e50923b2c63b1c3d178629694348b3f0ccc2f042db8d4a167a14cc3a105b5046e14c811a8d670394359475d828e052437247598a6253123aac6eb2db11c6619b974e8e1b1bacb9b46f18dce5022371c1fd27311b2624488268d8b1a74b7a46798c6a4e72318c6bd26711776ace92aa8b731a8c97c459f850a19e22cdc6a50cf1164635195bc8b1f1ba4bc643e58d3250a2097c6e907c9000e097800288eb11cc23a44a580621e7a24ec2bf2ff9125624484bb28fe20f43f4445582f63e5221cc36b246510de0c38199217510ce79991a108470f848c84385a0ce54ec1c242df85be1a3a20fc43708661812160c0e505811076261942c82830504b0094eb307110669a284372d1d0f8e2058409077a034423f43df815218e421184210bda196ca2543d780164a0a1cac00b2c850e4e98a8500862718243058bf685df04cc15382ee85bb087c13688350eba5cd2162c06b00d2176a152c6b70c6e0e1c2d982918b364de420e411380161b749d8821b022508d6173948f05c50796349869d1a29074e349869f10a5069e1d483b124610486016802b1dd501960a481e480c7096412b91e480c33f8c7e982551ff5017e307821f04da08d202ac81308fa1d94188816d0475013e7ad970d23ed00e635393fa806f1294339849c806b002c039934b04321b7a019c61d0b925a9a008d433270e5ca2007c6210c8211ac2e086648017004401c8281034e0d3c1a18063001e10e4964800b006a15ec1528033006e01949a085d9009e0a2c4b18dcb0c5a16bc0f18f45236e08c48ea404f806a004421c82a511e60c9c43c804f0d3618448ae885108fa1f2a01cc0110872002c02780350d361844152803911e6258c8ae8859266e5b441eb82c50e0e252a01cc04f006a1a6c30882250f0a004421c83310016013c1999385123e1c1448c400b80220bfc005864d101e00d42bd80e500c2003c031806528c21b7c2eb96c3058a53eca05400b80160894031800f0022203c964804f006a1a6c30880e505fe0a4414086df0072431448c83330f0900e601a857b00c601942eb800b044a004414882810016013c01a869b0c224fc49c2400b80c6003c008880f2592013c01a869b0c220a9407288f305fe1b7c2d5800b12ba4314006c62d2a8e2282005c011054a372c19380350af6017c006800b00c60194326826d04fe175c9a082c5068e252c0ae81ad05b900d6152801101ca017c019800f006e00e4031803512a610e4a868da90b22074c30e92c911e624ac43f827f12ba09b402a89630b7a18b404b81e31e7d01561528035007200444a980372a1a18744ae8705009d00d60088327009e0044072806100be00dc01c806300ca00d4a86843912224ccc14583330f321e5c99b9365024228dc02a82ff14621b7c2eb82c50e122872090c0110872244402787073052286c1628a2a806b013c01a889d0c3a229c090870511550486008843910f20a2c01b803901ca16442d582a5009e1b9c2de859e806b00d4027801101ca00dc01c806300ca10e4090864d0e0a1c2451b83ed0b22176c162d53d0589048615281211aea28da090c2a50c3a0e4a01ac5f10dfa0cc4008880f009e0e5415280e5001a002c17f82910dbe0a040ae8345068e16aca0b879926761d8499b885d006a04841ef88a10e122444189915c806b018c0078011101e4b24112803500660f8c4508dcd1b6a09b411c82dd0876377a1f1c01101ca24446d488f687bf00441488281282e1e6499b85ab101e04842b8863d11421c6448587fd11f504861ed8063001e004440792c90242373431885bd0a0a28fa1cac04f002200dc01c86072a1a16e2189c0370072004407285910b56543430e804f0cea1a4ca0b8af30f32203c2de93371232228451f42a5863a0042027c011063a0484027899512d20894152892326661e643b0839511625cd40908395062622c21cac32700210c4e0908969054a0184006811d0016) (q (ReplayFast.packedGroup 6 0x1eac3df885707ce23548d984452ed626e21f5c3eb12a10fde25086130b0a23b21f5ca3911ba0ace34f84e32f5a204a119c97f132621ac46089290d3e204c384877d13164dc445b84a1130505de015802f005a0cac194832104660acc1f597c12f424fac30388e307ee088411d875f0ec61eac3a587bf02ee160c28f896e8b0700c446b925d1431147e018802b0b050fde494894912b608dc4a843eb8dea00ac0178031138e25bc44588cb126e49e430d82210f56161493089cd0ec61efc3b383e724e22754222863513310ace195802f00620acc49488bb10fa1a9423a927885670cac0178031005a0fac352828508ea0ac43bf87df006e1eec3a3802b006200b40bb83f7112e0acc44143f7805a00ac3a38177005e00c493c854d12fd0fae015802f006200b4460887311ae49e411087db24c200dc3b1874b0f7e05dc159c54b07cd08ce19586a70466234c46583eb117508ce3bc802b005e00b411982b307ee275444589370c1e08840ab823b2eae05d21fbc6a508ea1fe4a4242b3805600bc44989431386283430782210d4a08ec23a875e84671de415983f70dd208cc49b89bf02ae19cc142851f09125d349934233805600bc018802d090e1a9425184750fc21d7c3fc87812f660ac41428931046621f23bcc949138e0fac50042b387ee0acc4a483eb138d0fde0178031005a224c4a189c3050a1a94158877d0efe4dc43ef925d006e0fdc50242b3805600b4159888b126e08840ab828513c50ace018808b005e00b424386a508ea128c3fc87e12f661e0415882b305020a1414182eb0d1e24c447886e1097a5ad493a4237846e499c3b3c02b0062238231ac5c92625172e0bb85838a9e0f9a250c02f006218444664475805e00b443643f789ae4ee21f5c02b005a055c339876702e908de304858283b30c8c1f588a903b208dc51c86a90ffa26e41fb94610dba1b8447685ab05d60bf44908339101d0fde31d84d709de277c4fe84850d760e1c298886725b216ac3f4937b266e32c4490430381aa09fa157c6a513bd08de0ec88a9060608dc1918031011600b43fe82af0d524dec36e86df09ae13d427782ff283e0e6c47583f712020ce40f188cf067a41921fbc02d07ee266447e838703c641a21fbc6bb0dce15c4018808b005a1a7424284a10fba1f5c99b873305021a3c1fb88f9050623121fbc02b006200b41c3884d21063be41af865507ee4232157c7fd0dce11d44d389cd13da1a7424286bb070e14c446894610dca237417582fd121e0a0caba423786060c8c2d5823708ea0abc4f64475a8e201446c188dd121e0cc419e841312a10abe3fe8475134d08de2e586a90c160c8c31a803101161ff43ca839b11d2147415789a113321a7446387dd0fae1d843fa847d046e496c443831f12610abe35485ab0dce23bca3086e105fa0bac473884d0eca205c4828779055d239e480833911cd23be28e87fd0b9a172c35485ab0062022c015802d09ae13dc36d855b11de02a419e8357063a0c7c9a2948d11d63b4a477c57111de0e1c3b28867090a270a477c93d244e279a474c7fd0d5216ac37f833d11d2182c47788f3070e24c43e3899891e724f43e389be91df00c40458065005e00c4016905b0b12420a467c901119e104c49e48eba57a5bf2474c6ff067e0cc43fe94610dc20bac1a5856b27aa23a447c880f118923a605488e7070e14c480648e79202233c407c28328a51e563fe88e686070c8c018808b0ffa0c0c2d587950d52172c2e4880f11cf13bc0288535091e4ea4c1c480f8ffa26bc19189f70eca28323cac9a7145e60d44f684758eca2812181c323060628bc4e69835273e5f744f68a0512a2243c35d880e86071ff419186a926f61b7436f84f709ea13bca168303283e0e6c3ca93750c3a190c23a86648f2b26bc088879513ed0abe017802d05d60bfc15788d291a300c401684d709de27b424292d928d21282157c69f055d076619181d913f60fac52986e70ae2094cc1a8d83136a2bcc19e860b12c2489c50841d98ffa26d44ec83eb14a607643eb87f52f2228420ecc69d006200b40ec48a986460fac3dc8a1511521ff429a89b913fa1aec3b296ed0b5a078c52697dd124122a650a86e90ae21ff437f931713720cf452689670c12489a157c283055d204e017802d30251ee630888d10c9f1eac42b91b287d700ac01780310c9e0fac51a8329065623a419088a924ba258430a8813044253821f5c6ad06524d7c19588e9131e27641f58a108c9f00bc018802d0656193c3dc889306520c8446989c324f2250c352877b30251ee6327832b0f720ca4015802d11960c84a55815711751ee61f5802b0062222c30d94af06421ee449b87f508fa088443243eb879a00ac01886a5118e1f743eb87bd0fea0fac30d83212eca21f2327d68b005e00b44bd8329064223044b78929050a193a471c02f005a21cc44d887d0d460a149c785848b0700bc01885ad0b050c8e1918a0891c3114c1f3464f890e1a94bbe864f0561161601780310d4616123b3c747090e1f6cbbe43238ece291c47189d10ce618b4352832311c119ce33a8673005600b40ab81752b5e1d12471c02b005a05540ba87470fb62744463c4872ef9227e1589397047521b63ed877b2efa19fc1584767918e26ac3b38a1f0e1228f4bee86431226552cc2c862c8ecf231c4d5886d147a) (ReplayFast.packedGroup 6 0x17ba23acb0516ca11d459740b3afba0ca441d85c9064202cc58d876302060cac01485d107d618b4353874918aa06b49c281ef10d20d1c722977320891d269af8c0f1896025c0aa94aa816702cc1908329107616ac1f5862d2f821a9cbee9317270a190c57b851d06860d1445086e11c0e207426b8553088a1c84aa88b18816720ec2d5876306420cac35380b310d6511c40487f510da1c745c4935f0e9121b641d85ab06560c84059886b288e20443ef87630d42525426b81032f7e1f0a435d7dd14d902ce41d85ab0ec60c841f5862d065602cc54694470fc720243f188a081670a0c35086e9090e02ca355c7330eee1aaa434c1e317291d8e3b1885f8b9220ea3b1c76310773834414c3452709204e5c48283161d202e58b828317211efe589828317191d8ebee87628ef30a0c53647638ec60c84194877905062c4a3bcc32117191d9e0f18af68ec70c842d583eb0c5a0ca419586a72fba2c4c5c68a891862228430a81cf0fc61e4a3a6c1030f591d265c9948517211d1e1948a5e8cdb498c97d8cd488eb5d943ce847488e706d40d98473056a13d42b2866c88e706d40d988ab056a11ccaae46758516358c0ad874c80532b5c3bc8ae50ec619d41298ab10c7e02a43a4802914f60ce45488747044a0a2c42381df279519d63b387490cea2a423bcc02914f60ce40f1877915962b5c3a48a91044a0a2c423872d1ac51de60148a7b04a62ac456b80a90ef21ee60f1863d0672089414593cb108d1d1e548802914f60a2c19982250ece147432393410b520dfc3a38acb04a62ac456b80a9108e11e4a3f47478ece129c3a38ab10a6e19d23a3c74715ad1e5605880af003a01a496442f781ca0bdc36f402980521de63a48a9080530cfc37e864b0bf217c49a08ae52fba2b9c3b3877915d2174c2d98ab1066e00a49ea8419244a196c8f94779867e1bf42fc876705fa1de40ef82e105ce1a1cb1186e08ef30cfc37e864b156218cc1128337015209a43b492fb15ae5de455f47678ece310453d4767a8162b9431e81e30dfe088c198833d15622a440548225051609a43b49263108e2b5a3b1d53d28164d04558851d0a6a0cc41e78acb09124d6453d81150ebb02a4998474da0161e0a3a4cad7067a0c84575874915ba4d04572874515961aec3a68ae90e0a2b9cbee930f14f614dc0f196ed15611d3635d87fd15625bb40ef81e3108229ea3a4c709270a2b9a3a3c52b044a0cfc53d80a902b621d23a2c33d1b0519d65658ad709122b74293822510be29ec19f96408ce7009401084928cdf1f5c3fa94848c9f4e149a08d9b0dbd18d603794188c53085410d82c08c3b0ccc1684607850a35222e5d4df16fa1a94693430f82ae0c3a2cec2b903a90af609f951b00e60af4057459780fa599a2c6c02b017e4c7a152c44905491626b22811e861f0884bf88799061d16162b986a90d1d160e5b3864b167e2d3c2a1cacf2ef1147e30587c689fb045427e44e38b7a128635486de88eb0a2c423446182ae20ea1fecb1f152a511c63043eb8c3e0faa1fbc32106522c7a1f5c5bf1e720d3c97f43238fae1ddc352810305b654cc24f42b3a0125ca2157c26d08c108de04b87bd0ec260041f34233893e520c2a1817082ef187433440338146029400d9496805f0c8c0ec8177005e00b4019831f063a08cc47688af046e0acc4908283055e28e42c286a3271d0ace018802b005e00b417e829510820cecab582e324f6417c776905907fe146a157c8af055e2934017954b0c96017c10f89b90eb655a450a42af90de22da11bc86f0c2a183c51c88b7149908ce3dc82330c161864434889b116e2292119c23311ae1a7c946885708ea271a119c2330e9a2174946915d0d3a232a119c02b005a20a2019c32302ee00cc1198327055e08dc45d869f05664a3442b8475126d0ace191802b0c22182c4a882b312b508de191817704660c9c1578153046d0acec10987d26ea17241fa84e2846f00ac01681750e921d1c3a2874d26e21dec23e885d09420acc46e8225046e202c33a88b522ba5ad430588e4855f00ac017802d12ce23b4142815302ea1d1c3bd82af056108de015802d13c508ce0bb832f0466237c4b3423387d6087c30c82ff01ca00ac017823b0ebe1d6c3b087ab25da11f442c84a122ba19bc33a8233046e0c2c19886fd0dbe18cc2d5859d03be0ff41fb8709066624221fbc333122d08ce9c286df06621724185895080670c8c0bb802b005e00b40198327046625fc4c9888312521864110823b0ec61d2c4144233805600bc018802d046628944b388af0442186c11d87630e961efc2e54233805600bc30b83eb04662524110823b0ec22164a5889c68467185c015802f0466087c11d4233805600c401687630e961efc11983e687d7237c43e423792921c244ad42338a9e530a019c32302ee08cc11b851b00650ace34f8812846f289446b82b3129100ce1918177046600cc197851f07d608dc1fb864f1499147e018808b005600b435486290a3e16341258eff0eba587228fc6290d5200bc2e6851f1d96092c2c9958d2386153c2a491632c1e471a28fc02b005e00c479d85891eb9138e31486a924d616349bd92c32532092c7b08f430b2e3db2019c32f064600ac13b862309c60fac9ba80330b925ad4b1d9299049619147a18f6d2586165c7b044e3805600c430983f71022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c353832b005e0c8401b8417292a135c19494c9037e0bf44498ad915aa094c19f8aaf0c9e113c19b94ff20fd06fe3528a8f020606fc24f8487151906fe3eb87f5290a2a3201bc88306560c8401b81030d4a2a343748487037e0d9425187d70fc21e040e4841704c22a3a0e4c6a514da0a0c35781c9076a18b42b886bd0e6506fe24386e906560c8401b862511061a9419486a724d65e5c2c985bd039206ec0df862d0b0a15c414b8a6d05061af43554297a92a0bf425f82e484c3121c1b2866f094500de312888306520cac3538261292a0bf426b8457052e5e5c1b28103006e1f5c23e954e88af135c35284830d1a12fc17282e32ad60cc42c98365093650ec3eb42618d4e0984b45862511060cac142810308ae135c40d983b0eee1f5c4364893850a121c0ab95af0645206e3528a7714f256a41298a7088af040c14286a50dc20bac2cd87770efe1fd43a587df111629dc53c848702ae08ca130c883050a0cac353826110362a942b88457082e13bc53786e115421af45c2445788ae00e240dd3eb1036220c19586a70a26105c53b84872eca1fd4191481ba7d61a9c28984ef11261b821bac0b32de20dd440d489391060bac445c28530b6166a441c32906561a9c4418a65110f13bc4ac86e091070ca4195832114b2094c52e887d8a5221ce0d694cc90df1c7461a486b96521b2457c4591820616423f7c6a124da5c5a11ec2850479059e37e833f0df61fbca7a853b02ce2f5495b480d95b235a4a538c4e8fdf094ca7a8167003e00743f747c3865600e452d47938912121c55c476f81a23f8238fcb1714c62cac5808def16d11a8e1458221108d19e6035807104fd198e0aa8a8c8c93192432d8657229d19268928655225517be32b92068b4f0e1c41f445faf9a1b7202ac1cf0f26511c02a87c288af0cdc195845e84c31a9c31284e30b7a0bf42d3403985420cac22b85ef06421c7c33c86490ede0984607822304a64d042b786a30a3a302c604833f0dd212244098b890d7e350439d84d726e200e4a23426186560a84324876f005e1a9c142952d08fa198c65b9341067e088c28e82532a5a1e6c3a892fd0f2e1f9c23e82850d4e183c90e880d1942325408a85e10c7209840ad854b034519e62f784570cf20a144354679864200bc609862d0c961bf4136821f067e21a45c48679181d21ae22b802f0d4e54b423e886b1976183c90e8869196921ae22b952d0f2e4d942f7802f10d6192c12986fd19320cfc4388baa90d7115ca96879b25fa1e5c9b2847d0bde183c325886b0dfa0cfc406486d8d5e526401b486b8d4e094c90e886910e23252434c51327d5206e0df8592901b088c129851d174a2e8c0ad95a08e3f0c842f78457005e0cac6578c0d0c1e0a14a96864b08fa1bf438f826d067e32b41ee8ba68e3f0a843538649243a1dbc65546638c2a48722f7c5ef18ee115c0178caf06423034110952d0f3209b4967944a8bdf00bc22b86a70bde0a14110952d0f3211f43b092cf0cc631f4307921d04da20d402f8c7903be07242b9871f0b7a31ec4928b9f292a0bf419f82e70dfe4b14b03466388ae17bca96879b25fa198c0178ca5289e4cb23e4c2eb03921b842c984d706ca00da331c44f0c6e183ca968799101a1a9c331937b0b5609b432e476f8b7a5a32331c44f0c6e0986307952d0f32203499b92cf0ec20884136883500be198c32e81df039216acba5871f196a09845d445ef8bde0c840178c13089e2b243b787c92866302a2f7c3211809115e1958aa308ae117e1908a8488af0a1419584571536505c3cd875102a606b4c1344578446192c129851d0dfa2a8454f9417067e12243cb8a6f022a1afca9a871884b7096c9c2425d83fa1dd2017c25d005d08362b786eb14b629bc5528a9d15420a1435186bd090e49f46c5402f805e144cbe041e981fe4b3201dc09714bd00be2f7857b10361b041f5802f06420ca430f864d06560f6c01d840f03d21044233845f2dde49d41a78353068a2254a9c812710d2022c7488e611c96501c1068ea3027a566475d81ff0752115a434c6452d261f64a249655003e0094116485f90be15342a7922290bf46142a49182807700ec40ec343270902ce0118025053d00ee2f7857b06560ca441d95390b9e1744be0968b0d820fac01783210c3e1934353931710d6043432f938501660d1440e853b0c861b8470384c107de0fec23880732c56005c01d822d0c0a022c7248df11cfa3a540028e5f27ce04c40fe83a10ee9197e1a3938481674c5c32f86a72d1621ac41d85cf0ba202cc1949385068a217c15397dd0c86381c238807311722324c2c88da90bf187cb4597c110761a9c4358345103a0ca408685cf0ba20c8419581610c86381c1f7847100e658ac00b822d0c0a37846f381791bc9207602382b508e2207232fc5ef0af60cac194883b2a725f04b4583210c3e1a9c42f865f227d217e13e847110bd197e43585cf0ba201cc00b865f07de21a2435c53b09e61b82434c5cf0ba20584057853b2fba4e14370834709e61074b15822d0c0a59ec713485f8c3e207632186688ec742bc0c08faa8e9346248768179227917be42f832b005202cc40d85ef02ae11843cd92fd262e4e1428e8345290614241e683cf190e119c66245ef865600a4059881b06520fac6b38b652fba20eca968bdd0b56534a2e4c2210c36) (ReplayFast.packedGroup 6 0x1f441ba8c490bc22e4a1bac527052e13f45c8430fa7d60a7c28942b1a04e41340c08f7c853f4fac3128573009e3f44004832906420cac353895706ea1a3c1af86732f2d072e224928480ab0884142861500a9013e194802f05d60bf41a1829f009e4d04088859f1a56222c5bf404f853e1bac1a182fd05d6002419586a7009e072c15886a5050a4d041878a7514fa0b6c2429776861f0c3c242983b06450ac60e5834305fa0bac194832106564d0415841cb809e0a7c375834305fa0bac194860f04421bf49a0864b0b7a072c5838afb28ea2c02130c4850d7e516a0e5d3410b3e160a027c29f06860bf4175832b009e29cc9a0859f1581013e14f834f06860bf41758329005e1bf49a0864b009e5a2c0e58afd17862f045d8828504c1072e110860f04da0ccc2cf93331cfe3444663858f0f31013e0278ba10b3e3222027c1cb050a013a0e5cafd0516072a245d037221205bc78b429f89361bd41a7834300120ca4190802f06561a9c14f848b151114862f3826689170bf45c68c2b162630d417586fd2682507c325862d0916078c1368c190b160e1c05991ce853f56dc1a8834f06860bf40048329064200bc19586fd2682507c319864b0c5a1484352862d02060a7c5cc8c432872516461281e3090a16e214fc1030c5a0a7c5c78a8b03c609b4831429f82061a9431684850d7615141368a6d053e2a1c0f185b9870e37b4aff45458c5a41bc831825f03c63de45c595fd070e41c2290ca59162a2c7c58887670c1e087c13686b122ca418c40b816f0fd914168c3908102d244ea24dc3430d4e5b2c37b448b8c5a1efc6188c350b5a16e21ccc10f1f8205e40c08fa881674f14059839888a715142a3910c888f44d482082a7223500e6194802f0072111cb80826d1665111e19487c288730a14bf343e7804204221eec1572d6e5c3a187c59f15990ac65338a570b3e296214fc2850ef108f657c828b161d072e2cf83330a0a2dfa0e2c26d07b906fe0b6816b2095068e0c790c0811f054c0aa8c48806f3dac8ab816d2139002600483db0d4e00dc37e8d830a2617c437b404f866e141201bc009006e0ca4190802f06561a9c198834506860d1c37084ef011e013c52f8abd1086094c3cc92931555013e195802f064200dc0048345068e1a9c1a186e109de023c198804f02a606b4636404f865600bc190803700120d141a386a706861b84277808f0652013c5a5408f87b62a246178c3508a606b4129847704da45ca027c00906620a1435383430dc213bc01b802f0a0a3472004c6a7110e013c004803700720c8419b8c0680bf0714116801b053d002612981bf2d1600dc017832b0012343455e8cc309363472004c1bf006e00bc0048d13199206b42918830801300dc00485230a523302004c1bf006e00244398cc0801306fc33687690e9e055c14286a7006e129c1958261155626644ce82210c1e18e41368337106a06b43e581c92eb208f43f881a30f3203f407f808f198a120c33d848b0ec21614187805f280a5b140e581e300121cfc08b426182ae55ec3ff933b2ff106feb458037064200bc6178c35185a094c60c844f079e14840aa9433270e1422027c03706520c840278b12825f0ca4593404f806e094c194802f06561d1c5a48b5109362cda01bc32906420ac40978261006e2c3c129887d164900de130812f056200dc194802f06561a9c0df837d0cc6094c29e84770872114c04b836b07ce013c3dd865727b110e629e847706d6022c1fb8b41012e1bac11084470e2e3d6c21c863301461bd403e466384c200dc1948321005e2dec58d841716c90986130812e8cbb040c0e441bf825e14f41588868825f0ac41948321065604bc0df8b1910d249fa097c6a7110e04ba2dec2db0eee11f422bc221050a4d9a20bc0970c1e08841e6976502ae1fec3ff87bd0ec24cec1f497350ca21c32097c03704420ac4194841708ae2cb42898b6327d65d945b7812f0ff5115e15880370d4e144c9f588932faa327a20bc329005e1a9c5b988931ac10ac61948321005e1a9cb458457056235845b9889318b10ac622b86a70652105cb45803706420ac458c8c49020616f40b08155206e0d1413690328b7b0cc4190968b08ae0ac462486e9006e183c0aa82532682307c316821f12690ac601b860f08ae18ac353968b065216f45b18337050a040c352952d047a1e5c6ae87db0ef60b6c3e482b08b7b115cb45803706521a9c449825309362cea251c049041e01ca24dc26d0899115e1948037064200bc130849b08ae0d441a781ad02c215440a984a28aa306b458b8155094709b4882449b84c21a9c1948037064200bc22b849b162e094c43e8b3889371b8426b8523290a1ffc3fa933b1006554422782530f962c4222bcb69163e52143ff933b0f95105ea6483b5ab6e1b82140c103052d09860818261076a0a5c14083290642202ca4a82fd067e607437f43b584c2040c35286a7006e0c8401781ad052e313c3078253183a18e4136844f0a520ed42d5865d106620e43bd8721055a54cc2a843b586421a9c9bd92ff17220d0c1a78351067245b214bc1ad290a0554bb087fe84c3040c01b8285044207260d681532b924d9a01bc32b0d4e220c01b81bf0392224c56a8a7704a6616455741c9837e0c84017832b152a2a3c1298a87089e2a343318010837f1a9c44340379106)) (q (ReplayFast.packedGroup 6 0xb3e16482cf23ad21ae16482cf23b510f616482cf22cd0f7621e83dc8f771eec7db48698e1a3eb241cc1891f0d20862ed85d3042a5ee21eec82107ba3e6c0cc90a0906b0b1c8594833a14a05fc86c481b82f2060c0c2913c8ef304c43bc4817902e47f41d09202902f0eb41d391f4901b15e43474803a37a080490f47ed891260da3f0d173224a05e486947dd8fba448c0cc90a48fbb064c0c690d08bdb081c2f647d1a156060c89c47cb8dfe1bf42f88418825304cc0988129216d10f61ee843d030e060c7c347c98caa436a3e1cfdf0caa3f9a3aacf510caa3d2a062c755017a03147a547559e4e03048b940bb8eaa3ec405a8f26816f02dc05d87c2886f10dc7db40bb818202ec76b47c39e5e02d47db40b7817a031405b8ee08e6700e439947bba176066c8d14437886e460a3c0c181030a3f923bcc1370256408a065c045019601ca3bbc039053d19be8b9865522f1179e83c865520e5085e33785e71ee10846108821705811d9e7d890b5033645da3aac0bd016e3b6a3a3c6bf0ea91d0e382870907d91cfe3a184808e673dcc8168181203d1c862ed90cf00e51c7e7d28181215116b62da85ad15dd1c5e01e8f8e817302e405f8ed68e1b06240c090fe8cdf06040c3902480eb3e1403a8f028cc715e42f9868b28da0b022f6c3b32bd9179e0c18f7a8b9b095412c8f768b7b196c7b345b987da15f4601458b8cb6425a2c1c6a924d515460a69646840b17cc2ff840683f715440fd820503ee477a0fdc551239a07ec8f6455183f2081c10191d48a8b45ac0fc91808a0f13244424493925a347223accc717620a246654463879a4ba2230c6572161114e32b8fac887b429c88481811f450f761ee819302fa063c7c443dd904205ec0bc8f8c85bf12fc16f4039872a00e40bc817f1f2d0e561ca803913e10e567cd90a10336444a1c2cc7d191632bcbd98ca486fb376431641d583c614c41c381d486c332041298c72864712249e49768861f1a94a5642b781ca15d4a9742978296036c1ca423d891214b4283420d81ca0ada0eac0a90c7e4ca462d87870bda615a005c045001507260de81d4838b17fc2fc843c82cf0334059d277086a57ea02fc14d09f501561b58028809f04441768af2807305ec516402f80da3a62004c039009e138c0598297067e0d1c19881670d4e1b8426b8fd100120ca4190802f0656058402a968b0f62017c0e28a6315aa0a140818225039107164498a570d92298202fc22100be055c230889305661e6c97e94830a3a088c23f84531675017e02f8b67160207145b4405f84420a14081952d08fa0c8c0e4982e80ab0c3c01cc0b3052e0cfc1a383450662059c02792ff0b561a9c37084d700120ca4190802f0656058401c935f0ffa08f4106822100be0154a9688930f32337440692cf15910836014820d06fa121c231423da992135c323940b12aa14742ac970106c200a41be848702ae0e14449823d0fe10df65638aa1090a118a1b0c22100be040c44990930cb6203202fc71f2d7621aa01cc6a7005e0c84004804f0dc24bfc7e88297067e0584195832902ce0cc41a28347016653243d884fb00da5604323940b00be1bdc315837d014a00e49478029044235ec23a429f9f4244140c090a481670a5c19f8347068a0cc40b3804f25fe16ac19486a70dc253247e88009064200bc19583dd053e01a403685cd09f64d7c05281610166054c819843b22090a7e1b08297067e013c7e892ff0d4e1b840048329064200bc195829f00be1bea1eec1111a0e2d44561811505160154a598d2509c634aa1b0c297067e0d1c1a28167009e4bfc2d583290d4e1b84a6484d700120c84017832b0dee4fac31581612e0202cc68981110d92341a059c0b3050a0d8454e8055190d0d861368abb044a1e4c1ee40b384da297a02fc6a70dea25543d884fb2b06495c29d851307a2181402f868f01660d8424984fd8042006c11640b387a202cc2eb843d28c60fd424980212f2d126e347837580be181214fc04f0d4e0a5c004833f02ce4bfc2d58fd1005e0cac323864b0bae0ff41ba935f053d0ff655c8d07177e0714682437586ea4ccc3cc93371142346cc2c8cc686eb2f0c5d8852710e50a5e0278fd10d4e1b84004802f06561bf437f85f12f42154c3d884fb00da05346104167809e4bfc2d58fd10d4e1b840048329064200bc1958167186a2c4c6158a89139209b4618857327d6138c2e6862d052e1bf437f864b0aa630641cd8c2f0f62113c1c3827f08fe47fa14bc62d068a0cfca928b8d03de431a0b3c04f25fe16ac19486a70dc2135c0048321005e0a5c58f8b150c7212140b384e30c5a0ff41ba8b1687fb1bf437f864b0a3a54c45884375867e1b2457b4167864200241948297162a12141958a59005e2c7c02792ff0b561a9c37084d71fa22c6c2318b0f2d161ec427d8b1900da560c0a6958104fe191c0b38550852f013c97f85ab06520024190802f06560dd424d848502061a9497f85ab0d4e1b8426b829709fa4f341fe4297890a2a340148463150a5a2c14b8a8e89fb4bfc2d586a70dc2135c24281030d4a2724625849f0fba1d84a6d8c0f2d160a5c62a449b98862a2c4e48c3e86eb1a9402786a70dc2135c7e892ff00120c84017832b09c61734316830f2d161ec427d827f029a0d5c19f810306ea30f414b8c3a86eb121435d849f0fae) (q (ReplayFast.packedGroup 6 0xc5e27c80f584ea03d40b041a78b0a579a07ac275069215642a981a700f65a8c18a80f502be1bf407b85f929aa241a0d3c27502c2069c13a86d9062a0c5c37e85f92951069e13a81a702c107664368655086d069e13a9617069214dc49d8647049a484c38b855b0ab202dc36081d90aa617c4a8186f909ea19341ab831f063a5b3497b96af2e865e5c2cc880302524eb444381a7263e1e3432a921f239246bc87e88cf213d24ee6d8827492731a0cac186de91e34d04a484419ad460d5a1a4c27527c25ffa0eac33903a909d613a83490ab2154c20c88f100c92416b60840c909f453c7d68415228d10ee2fc806488330d2429b890529c615642ad8419067e50b421d4419909e09d41a485370ab615642a9890511be236ca718418926f006cb03441987ba581c0a1962d077e1062488c43b07b9213e13a8349120a154c2ac855b12060d1406a84f709ea1bf4b85884f04325b8a427c09f069e007c42786de920b0d242a9855b0f690f4e206862b27d610241e98378909f1aa41bc443b868a0ada1a4c349078619343d88bc9085e13e402f96150012145422a4419ae161bf21a4c3490f6259a43268419049209fa20cd4c709f20d24a8e966912220ada1eac62f048618121a4c4f92cd224443d8884f04ea531c1ea964d07ae0efca8c86fd06921d521ead4c709f259a448887b104ea19341ea90f104fe18bc20c890487ab13e400483d504e9101621d925e87ab1ec429d89010a2a192c1e883c7080a0f54be249018a2a241a475c66f0c9223ac0b489008bbf1a742ef4933acf6511205cc0c3017124c6849865b20e924be2f89806925b171c8548fa5033244da2e3c92d0b8e3e42496c193031a439a488d607285a008407882fd067e2442495cfbf222a0634861492980be00241e389258a22241a491cc5d0e1631c22dcc74317de19342dc492189121c6248bcfe321ae06348934903ae02196c47f403581aa00d23f0c01f30e51d56337864902f21d543e4c65b0f911d5633787e10cae240a2dec7550cae16f2390c65721ed09d613a87210aa613e22dcc70b0b71244656882e08e4309d427c85370e424d1427c855b11b61154b038143285a008407884ff23b207ac1a29318920b0d141ee47218c9a09d428084f90ab61c82470c90523411c8646f88db0c9a241c1e3872102862382280c3c30ab218d428045e7a6824fdc1ab458b8bce195c2c5490f8142093c03e490b990631cc64087651911242607282bb0dbd241e488890e920b196c8ba471f9d16196c7604275801209d215bc29f122e2414485871e84eb241c27b84f50aa6156c29b864d12124d1422a80472c0e50b4b0080f12936161413a82f7056e166213ac275065d247e124970c9213241c2a985590ab614dc484882f11c1242648385530ab2156c484833f285a1152484c6fd06ae17e4b2686d90cde19244688908920f5ffc1a28513120d244632d8910920f19343d8891f298e61c4a1688e1920e23848d0491f87861202481c9030c912466004851a922f196c14f49159fbe195c809490992162422489c65b1fb1244632a9208921f481432b924a921705ec0bc865b1f21241632d8904853f0a7c484c90902f605e47c549099f62063485a49078cb6435c9849126920b42ec7db818d2219240e0bc90f69203179c32c858a8f6b23543da48ffa296424c0b491a090ff574c6fc445590fe0e6422a8fc091fb196cb8048eb8c9219bc47e81690cae425a2e3c18f1fed018e2e3807280c3018c03088eb23e11ea6ac387a90cae3a1a47ed12520e605a48b948fba1263d8c0b6914a8cdf4a8c33748f9a2ae05e487d48f7a75a23cc9d68183118123ce85f81991f7523868a5817921e50f66b08864b087e4e941ec80a28e1b1c344708f9891e35af420143d5881a007c1ea941091db427c0b78f6c919b23b48ba48c7918e23c4821443b919a10ec0b58ef091e305bc79141c38b525b0c0e192a091df05a40b78f1a915f22bc7c048ed9e9a05bc83a44038be617fc201440b8be617fc20548eb84be474a474d0c32362064488a48e78d6e1ae435a8bd291cb49240c290f291c7192cc3a4717807e1c5a470c1852039236e03888da85270a4c16048df80d6019c27f48dd878e176c46dc06d09fd21fe1cc90ac837706ec43f4833906606140bc912891af2f2420348d5a75640fc0b58efe91a7053c18348d1828658e2467c2a72a4d233621d903291973c540b79034919301c4a8448c782d205ac78148c5a6e6369ca448d9f02d23692460cf0d02de40aa399c39527561cca452d0bf230e063c888406380c601820e2d5990389085e10b8187115d221e443924b21e6486445282c9258d22ee9038fdf0336434a45cd67101411de62da85b319690ee68ac8169213d04a63bc81288737415479b816d222909361dc839a8483090412648b582da3cba457c16f1dc922ae11095ce837b06f40ed48a98c9a612c2da8b78914b0eb41d3922c913741348bf82a722c1225e00e972c91172c241e38820910b00b4018802b1ded2036abb94f11019031606288848e2f010c38b4129825240840969048910f010c01f90ee818b030c0624885818a031c05f8f2e9107220c0bc817f21fd220e858818522b521cead58e43005121b67df90c30332462a0d3c3a3034d200e40181ff040e4722167c2cf241a439c16591e0859f0b3c87082c72195) (ReplayFast.packedGroup 6 0xc5e32684530cde154432b829f125e0c5a2a8c551125e24aa230c6571e6d114e10b84f10c9a1d54419846102f2060422988dd01a210c424083f924ad1186326883308c205ec32b890890670a7c4978832921315444978f988f932424a6444378f9210da480c4bd0a2a1a9c4924217842e1c7c10b864d0786094c04583652a0a102c23b42178c9a085c4808935029a0d1c9a082c5036d24d649a8901078e085c32696b100da053c2ed8357062a502c19f889709825b0a49ac21712021934b1296b10286094c6c980af122124c6069969a925f10bc46e491790a60fb2480c907042e1de6326849184a6364a10bc92f042e12fc02389010db60d5c36b8491283a5794b0789250ef1085e248892f12021b6c1ab84f3036e033410b86d7124a12f437f4217922e196c10b49018922002448047558cde19243aa817f098617ba497c347092201949f0890285bf050ca8f82df0239104e19984128073054401c48e98dd25eba465c52f29691a8e19a86a285df07fc17748318d765bb221fc52f106110ee069843a838b071421f478b8a6e5c7a0a2c1450f151676109859c837708240dd41eda77e07b2148c63b05211dbe3748934892313c4326849104a611dca8288e8892313cc24888cb2bca5a7c3b789289197124426184f311fa5794b4f83572a4a4f84b808657235e232c8ac45c79fb23e2c0c78fa08923171c279969f126210bc21584d5092224ba498c4f32d3e115448281610db20c541ab490588aa05844928315097a2412497d4bb0f7524a6a8e87b4920b2414b95818b030a43aa2e3c64d08ee2384278950511ba13cc2e386fb0dfe24bc19f833d077260e496d86a90046579a2e3c4bd0986171c36c8455124b51ec0b045c78986171c1ab490597f246b247ec6d909e65e6c16b983891f305ac6dc48ef82fe06247d443d580fa0f52476d5372ce923a6b5e840a91cb423c8a1816d1ec10d7e1af964909a923861e183e381b611fa1aec8dd07c610341ae95e691bb03445e4443f8bfe17e421f48d785920b1c86648d184ae3d023bcc93111f6196cb8c43d587aa4a6a2f7d2d30bde49323b3c7790ecd19668a591270cb24562211c4231e65233e8d0909302de3d8a460c6090c1e00a245acf811dca05b47d447bb8f7623e40bf818521591eee88890bf032246b23c0c15302aa314a3b3ccbd1971114680d922b0326456221dd5bb2a2903d61e395650ba503ce07980f508761bea079c0f301ea1e02079c0f5056203ca1c0c3c7070103ce3dd80f308a2547407a940b0c9a1d9a3f0c31f2ce9114607a822301e6538c37d85f90f7619343f08451116a02ec03d86d729ea057a228c3fb08a122d607a822301e6538c3dd82b68fc303d43dd822301e6538c2f3c6ff0b8f0cf41dcc16108a90d361dc91ae842f171c8a541a78cb64b4c3e1819b21b503ce07a864d01e6179c10b81430df6088c27f83bf034d085e2f380f301ea502c27c88df042e02bc055864b0fc24f7a10bc34d01e613e42af856101ea193410b434d81ea03cc2f384f9118222d41a648c1829a58c448248b58ad211749ea488383362452434c8ed235d179e07a85e70f033104a16476791ba02ea386c251065d179e07a822301e61d9c3c0864d0bce03d49a28217a81623743868655042d1e061a9876781ea502c079864d11be237405780bb01ea03cc27c864d28162374b1888688e6746c47df841b233902ee05d86570e1b1c34b9e45e78786353a2d6c5ad0051154644188e888c311848524275a02643dc0c6914e81e703d437f86fb0bf203cc07288d10446193413a8551034e0c741a281610bce0fd49ea87328bcf058439081610bcd03ce07a80f305630d1437f42a982de0aa2079c0f50c9a088c37d8275034e03cc2a886ff06860cf400486fb0bfa17c4111832f04a2128400f80252e7653e405882b08943579ca7484a0834f17ec2f8892f080e157c0d340bb8f021d9a05cc0b90175069e3d88bc881e7050c08f802301e603c40d345518bf617c445a87b10aa2235a45ac5610aca540a13ac27510db002428c44518abe11da13ac0f504ea584c11187bb08a11e063c0972321b11146909834d88a25cac0c288c084eb03d4111864d04ea1a9c1a6886d116a13d46a79770919705fc0bd901c916b0d3413a86a70a221ed2436c34d04ea03d436b86a704461bfc436833f285a14642b48887a7aa1152436c64d08ee24921a6c0f504ea1b5c37f834d01ea088cb10892910d31584483447b919605ac0b48ef284eb09d423d855f0ac203d437f834510071c8432d840488f703d437d827509ee13d42fc82230dfe19343dd856908f6034419f952108a91eee07a8777868e1bfa13ac91904e91c86390903b11de4432390c72111de05ac77d4721916a413213ac0f50df617e411186ff11a209d2158c039072a1ddc32b8868842f0ac43dd816f042d179e32d831790665cc213ac64d08ee0d1c1a288e111fa239207ac0f52c5e09d20ecc1c90c0903d60ec80f504ea0c5c46f9674862f09d418f8160842f3c240c08ee083b30c5c13a855903b2154c20683bf02c203d410b84ff029e0cf446f88db0c9a0d5c18f827e8a030d2433744378e42434a0ecc1d902c209d21a4c5bd02de162a10bc55b0725076632680f5062e156c19e82170a6e154c28082752c2e484c0ec4217a6820f1c1c085e683b30cf40ec82172759)))) (q (q (ReplayFast.packedGroup 6 0x31646b0869d0c22121c8ae88570fb6127c68e8d610ae635f4045836b195e1454201840b0206055c5b98e3d064e49ba1a4c0990a2a5c740d68e5485531db41ee40998012145404c82a909e613c41a484c306a62254022876d08a90d2615480990a2a13cc2788353112a011c02285e6830b121c53f4137a03205ec8ab40998012026415484f106a60d1409b954b04a61bfc3e595790986061204cc099270a0d1415443198a4614a467043178d3e2d2a154c00904a60aa409b8643262e4e1426183470a2201949f083172dbe1154b0887b4862f144444342df85160a14580426f98162a346258da1162d04de129800900ea135c28d80992a960c7c19e86470dfe515428e84c32d0204440f8826f026e34ac13ac339261904de576869d026e457442c8851107a1fd41c28dc7276a3382137c2751a650266129800900ea09bc04c8d1d199221f461a42b3866e0b42137c26f1a650aa6129800905520acc129807505be34746648529035a533461a954b063a0c7c3238b51158634ac9cd8619043e1f0468942df8566094c00484f30132552c18f833d0be21bfca2a84c30a2a0b7c1ab86db0db2167448296a72c220d7216fc53f11c2034ca81409980ea002428a809918b2358411283370d8902660b0825300120b7c1938099062e044417e833f26f61bfc343981c862f0d24a1c8523062e177c9a086bd05022dfa04cc25300120b7c19381610dae1b6c04c831902220cfc478431986320d26627985919c10c66a1c85230bbe1af418b934116fe224c3164317868e06b4b8342df84a60cbc07280990a4a044416f8a9530b22aca16fc69d0c324d4c612882d189d04de56f8ce7026e3582159c00909e601d41598d3313ca190c31092dd0cd211c415a42b384a6002403a84d704ea0aa63219317270a188496e866909860d1c36b93d50a2a241213ac2531b1233ec0d68529299a31bc18e8b871f9a35da137cc6f19f6150c6bb421782b60aca0d3c6110f8d04de30c882c81eb383c72b407580ea03d4080c5f926fd03d608080750c9a0cac00480f48203094c08040f58cf203d2080c075068a1f2c03a8101123e0d141a986ff0986146c03288f6820301d41a2834f02024b2c057410180ea0d141a98101026e130c37e818587ba17ec2f896a30a2a102209bc2b100e904c63538502820301d41e1864d04a655e207ac02f0a0502060ca8fb280eb01d410b96bd01ea19343d483c32a0e04c409b832b001215cc2bc832903b606140d381010102140a0d3c3c32cb504062b988730202383a0c2c3c32aad04c63e495ea809b013449940f58c9a085c03a96bd0d0617cc2ba813101e901d603a8185029a069cb584241a26e3d5c0b6907e841b1f742e34185834e01d40c296b10103053c04041858c9a01d41e38217030a541c0d396b10286547448841fb87da01dc642418580ea0f1c0d3864d03f65d742c381852d6201b42ed81432c4a191c92b82b683f7061403a81a72d6219340a1975d2c4a085c2898627080e07ec4884185834e1de201cc039072a1d8c0c288388403547415b41fb87a24ef20dec1690551069e00481378a2a085a098c0090a29026626180988203195c202409985be1bfa040d3e106ad01d6326808100ea1242040c099020224c403a96250eaa03bc04096748203026403a95e52c4a5a6c28040bb82da192204cc099042e12f403a96252d361d5428a86f31249026603a85ef086e5894b4d81850cdd020603d838a80eb13cc03a969f00ea020404c84c30bde02ec3e18347033e47cc32a91ee8177195c32d8915033e0d1c9124099886e085c03a8081013202ec3e18901031a192205dc21700ea020404c86570cb6240413a4099886e17bc04c88bb0caa069a04cc65b110502062798ea080eb13cc2788217094e020425f84c3098a01d448c87c90c9a19bca83812107b60fe41f783f50b064abc04c80b9017645e4823917722e245bc7d8835908360e24b0687af0f460dbc08085b7069102ee2308657233a464c7df873305321ebc39a826d2f9d0266337864d11ba002c218840f013245e48b8916f084e0d6414c87af0f4651ac8af820d048206f204cc1f30242118405f865720aa46748c9960d02020d2203ac2171232193427882170176541c04084c509861f2425383db07f20fd42c1888500ea205c04c826f017223f436f80e5040204c409b920b03123f9a09bc1fb062d04c6098813720d90c5e021872700a61e8c3db8316840347ec0c48fda83f7080410381fb258246e2137c64d06310266900818906323f7203ac8850b06131426184bf09e613c4360864d094e030c32b8653071a0e3c18c845307420d6404c84d5094a09bc0fb81fd00ea1cdc39c87a510560db41b786a10b021eac42b915d0e2214a48e591e9041a4b02252c09906b20e8402180c3094a4c7c395872710c61cdc3d1807506de08c435085810f56215c8ae81ad0e211356061829906921ebc137873500e902667b781891dd101d604c816f00e9114e91d8189200d0e3e098813711fa41f21c6d24303120c64807434980860e3a18cc8dd01a210c492b431786b253f41c640bb8102130c3e485ef0eaa06240c583492a3a205448989148103085c32683170176020433740bb862e085c32684530103246448080bb07f223742188081084e53cc18c84d50d0a5ce2229c317042e10dc0c289010bdd) (q (ReplayFast.packedGroup 6 0x61c97388c6830f58940b085290b261544475809a82e75e1cb0884010aea15cc2e988eb15e6566c6198932804f0cac013409b95e6226c04d809d82aa054c627409ba2621524368912e804f05140b0809d06a20d0c01385172c6a14140c38832804f02741a183510486092c0a285150dfa0584245951d270a0f740a09513008e026c9a085fb0c965ffc0b9811b05ae071c01386b282e7507c030409d813a034c1a38e632a3a133a04ec24f028a02340b08357067e1be404e85172e02202c245971101ae09e447f865b0222013c5998b6916e605cc58f409d8486093c0b0809d114e5c04405848b07aa0fc421883d111fe196c02784c516e5229e0b088a72a2d1dc60698be8877335444838af2828b165c195951d0a2a051493d83b883bb006c08541c983921dc40ee48a78a2a122a078c11f024600840789542899f058428a85ec88bf10b42c34113809e044419a8b1e8097134c45384cf0096117c08948e1820652aa38ecb6b1a2a1c7456d4217844a085a46ed3a111221b92463d5971c2905be78c903902de442a449c89319dd0f9e0f781f100da0f9a1cdc8c7073521a6367886891af469c36691ae91a317dc9c648bb82d63da2457c6f303a25dca273c54d09ce0e941d5918c90d7153c2a681692291165e086810b00ce5962263c86b11ae438a252c0d70b2d0dd692a8375098d07060e085a8840b0814a3d84a4910f221c79248a78d0a133a452d13b230e05ac7ac489b80ee347244ad44311a51b4e36997a8900320048bf489391263bf40b5903c912705bc0b48f1c910f221c777816b2061221e0b781691e212006400889b16fa467c36991a486e70dcc1678b9a906b296452f8a69050e295a2e2cee3106a3ee2278c4f309e201ca031c5c500c520d60b78f7e889f20d485b437395e6113c6134363a6fa34ca013c8a7004e0dcc1b195048233043408594c9023113a61d784e88c4f570457941b981aa06e4a8b41d9aa72085431381d89107073c30a823a90fb05b484c487396922c5c1438b0090cb34441438bde907342648d3816f1ed10df61bf838706f920ce7c08fbb02d23ea238ecd6b0e3a329a40bc0a3014a001c48f97db003e007403580690cd61904b7885d8902b45d4893816b1e99202e8c0975320f51f7683d918102de3d4a3e8c85710b61f6c3a5830f02ea0d9497147c98d7e37223e1d44719e114861c385208e671afc399425f870e097a3e0c85b28b91aae35286aa8f6f5a643724185820606123d7cbcf19fe0a1c69e47a584425cd43ad87f508fa21922e4c3cd0eaa172211cc60f04da087c11c47a399c60a1c5da45eb850a1a942f547798ae21d22355c56f039e1aaa350c6b70d411d5633887548ec732041438ba28e5b0bb423d42d5851650c439682d48d631a743498c3684bf1ac412f947e8eab19ec33b867d0bd6142a3a4c2850e9112de3828c26859b12141c386bb10b2215c99b87e72f4a213435882cd0b564f7425b46a18912055c29586a70d411d2608198108e73122435b852b070e4e5419187fb266e1b34426473783760b0239ac6bf0de11cce34f915d0de221442f497548e4f0d941874711adf60ba236cc5b5288d0a461c382908d4f0a1434c85eb8dd617aa350c15716e9194e0178356862f1a7418b447b88f6194a337d1a1229605ac7b1448ba32a39520dfc48b037e3cac0b48ef48ca74124794816d220d17d68948f4f02da41da2dec5f50bf61992200c401121e0292200c40107a9162e1e3805e8177162c05d85bc8c9f0e547a341a383461d22303c5cd2212067485045ef84ee56b2270c0e50a8660aa102c08b06ca081207bc0f72dd1136626c84e088ff01bc033847e89c332042708c9a8bdb0db47fd90eb031a44ea1b6c36d1f52063c7ca45c38b86443c8c2818f2179171e0458365081505ee0bd918502f6443c0c98fb8830f061c0c991108347171c0d145e78b7e4f922efc3c109450ece1d283b282fb177c0be8ce88bbf44f40c38faa8b8f171c40d90af0316429a2e6c191032e42e226cc4dd09b232322e3c17d02f243b22e1d0e90fa105ee2e1913902f63fe22e1c17d030e3e9a2dbc75928650b7e16f880a8307060c47997c28b3b01b4a5243b3876646722c3c0d7000e503c1f841a38346444a2c1c0d729cd154603593908a8f5f24541454381ca54ba2a0c13b0bd90ef617e86e486c70ef41db83628a53181403e93a68a231bac303450188e211ac03944d589aa15042a391a689ab493c2a691ac898b04442be8c6f30b233ea252d5192e71118623880de88a74d149ea8668886f22bc7dd443187e219a220dcf4320d605bc8b54409a10244ec0b68f5885cf0cfc9a082351ffa0b9a1c5c38b20a63cd40b69112880f3d9484a816d22990e561ca840704aa096476c440791a23b721cac38d02da0e3e1c7825504b23e7a1c7cfa304ae44721c6c5cd20ca095c7bd438b871641040b58f00871705bc0b48f20871317e42f98e4d0cc90e1632196dc86df43ecbc7915686db064c0cc90ac86bb19042e185a286930d24452418386ba060c0c08ffa86bb43ac0c38f9486930d240c1817922750d26856817d21d502661e383c30cd5002e004834901321a0c1ae86df0ba217e42b985f309e6193c98b8345068e130c334800b27c224ca1aec6db268d0d2604c83490bf2552a1a4c4f1013256742b9807509ae0d2468e8d891afa) (ReplayFast.packedGroup 6 0x4aa40e48027062a0c7c32940c9804e0c8428a802706420724b668315063e4d0406488cf041a0d3c3ee808703b24cac29c82291282245a114c0f3070221a4579420da6824eb41ab88cd2df6095420d40c9a75a5a9421b818301de081c06482591199081e5f68653023d076641c9617030507260138315270907068bd82cb22d1069631186432e22035c13c4199892213e2094c6571b9d026e04d82e6824301bc038830682370e3c0b4838c81370cfc17c809a822715f4262870b0b7231c4c2c8cfc81bf04fc07840d981625db405740b99176469a053c66b2a2219a2049c42d07c5021e3688ea880ff5894b4d40798c821762027d80d010e00841164027804e0d3c0278353004d013e05380b9009e009c0b0807908f601fc195809301b2224c261964081b3058436883ed0a921c84b2080c984a619e4abc4093817201fc1959341014e058403c81bf08f6013c013812905ce044c049889300eb01d4079409384d6058428e86d107da15242a6872102423c1c06e92a72d2e00fc164839b07662e6c5f18a81040e4b1c0cc866d0126032203fc0a702c20b5c03cc04f004e027c48f8249003e01fc197862b00f24facabf87d90c9619e4abc94ce80f3009c02780d50172092419780a701b2247c315809f003a5abc03c801b02c21bccbc383ff2dca037c9a085d302c200bc265858902360fb404780771986226c691884e8237110c43588010a9205ea06fc09f00f20f7206cd44304fd029e01380a701b2607a053c0df004e013c05340df804e02e406f927b009e0584139832b268208d428a811b1149037e124859681730d1401340a7805e0432027c829004f0584013804f014e0d0c1a887b5080a231405c82f92c82094c1a686f302824d040b081bf07ba02c400e81eb04aa221a05cc027014e05840278351118a10143da8343037e037c08d86f30282069439080b929fe11fc18341a5aa6e06fc32d8111034a07044498549066a31620e0c8c911a5069612980af07b9046e08d85b90e860cd4491411b82220cd4a158c6e81bf207402740b9885e0f72053d58f009d026e56882e8809f009c0b0811b01720764106832f009e036c1a39341058a589404d404f80d214741ab847b0f6a10144628331067e1be437a86f31c020e6c1628551009e029c23b84250852070430240a787ea0fbc0e48592809f101439080df0cb6029c02783f716d22dcc33681570a9e1d3c0d2420d83b202e408d802702c20cbc30f8229270a190c22983470f6a118428941d9838e02e20b9c20d0cb624b205cc02702e602e4a0e93152d360dd40ec8481068e4d042ed809a86eb02e4b4d8e63262a50740b9811b004e05840ec832f2e3a0d1c3159341046a176c04d83e3085a10bc1e8860530a60e54106409b82c202ec04d41d98cbe02e60b9802702c21ed4289811b065e05cc0b080270f6a1bd41ab86f9067e101423d80b903b2224c27c807515e6013c08883f7050e2d420ecc8c50f6a1b441f68af30a92195c390839b254e0fd41f783c51faa0764be540b9804e05cc0b088c506ae1be408d832f0f6a1bd492b80b90dda1bcc202847b04060cfc3268e0d08ce381c235853b108a0fd425383750936221428384bd02521c5c44986d107da1c3c273886109be1caa0b9c11b004e0584c0f832f02e60de41e9971529920f544a0863502190f560b083ed011e1b448a843d382c2009c08d832f02e6144c1bcd81f24f618ac085810d0046006c03780ab12665dcc35686f306f21cfc1e94173b03e0d5c37c811b065e05847068e0702e651dc21285132afe198427e810a82e749ec23394c90a764f5445784548237009c0b0832b02e6145c08d83d50f6a5bfcb8d80db019a0e1447d865b15e61b3c1a39341058a11421eac1c70237009c19581730a2e058408d87b52dfe507498a969b07aa12041dc85db068e4d021eac7b51cc64c541c296950289046e013832b02e6145c0b0927b303e0b9c1ab9715102a0cc408d8455080202bc32d842f0cdd046e1ab86f9070a17bc08d947682e7009c19583f302e6036c1a3851507a91006088804f28722da45b98b87285e2c7a1f9c027065605cc98a8e63068e4e1428a83d507c610bc26743d5aa061bf20b9c02702e60cac1a6c16105af14543da417382e6071e033810c82e749ec317802706560584c0f83570df214542e3925708a905161a385ec823710bc22a402782c205140139611065e05cc1a883432682071ca9b80d72fba5ffc08d82c50dfa17e41ee81412c0e1bcc1ea41c782e60d0c01381452536029437e9341003a5bec9c2832f0c560d440b085f90c965ffc16b81c727d65c0437b85d30d0e0ba461983f30cae0d321f9caf3113606b446b43d5928223ac24941c7865e58440b081c685af0cbc315807f0036007c16b86f70d0a0dcc9ff889509a10dce956839685af0d44b0881c78de6061e0a083dc82e7009c197816102e6507498a80d32e3a0d1cb4d8e632982592c9a093850c5608d40f785db00fa192c1f181870c92023c385815306e5061e0b0809a82e7009c1979611028a05841ab833f0df205cc05280a3000e019c00d8e07023a24cc03e86f50c4a5c040c388fe82e70d5c37c8027065e05140b0862b02e64facabf97010b0e01f447f8e072536061e32d96250aa2026a0b9c027065e18ac1ab86f9028a0584bc386f307fe0fcc70381732c4a))) (q (ReplayFast.packedGroup 6 0x19a203dc68300f61b820a3c2c5028d01ee03d82ff2b1d01ee34186e100f60724035805701b6230c9df41c9806a1a0c5f486e080f701ec9ab85730d061b742ba86e104b64fe203dc1b903b2122c064808b06ca01ec2ff88b90bf21a0c36e827925cd07166e18dc502d236fa0dcc009006a145209cc13b027239220a3ce5d1cf9048604583650bfe17cc98d4035806a3342019c0330656146208dc5f912a90416020803f1c1500d60dc8035020a154c0e48120820b1a0c37081c5028e046ca308104838b1a0c01a81b901160d9434485f303b223142aa820510d900d604583650bf215cc2f9868303de154cacc84f709ea15642018ecb2c6a00d40e286691d823ae46ed871f082a33b20f7c1ef0237180408d868b0d061b841a1831a83df06e411a807b2bc61a0c36e811b0bf217ccb51866925ce1f8208dc683053a154c37081ef0d060a742a986e1069e1a0c14e85530dc215cc36e85750bf215542f9866927f24e8c0dc816126b6084429e808b00625bac14d83432a3a0b1408d8e511bce37147278e530cb604d495a42c583fa07dc72c429d82c208440dc808b06ca0a742ac84032c6a122c71e95e52cf50a762fc85730aea1a0c36e856d0dc20f1410d835b01ae4fe4b6a8ecb2566122a11ac5f90ae615d434186dd0ada1b841e2835b0b065b549fc4211837205840908553118a1a0c1da41efa8c2563a090c1211ca907260ec86832c5e586437041b98ab61a0c1a886e0833338f46dc816d1bfd044e06a81b91aad013e027971d0225061e0ec96a3091505de2fc85f3030e199a090c8f91c79044e089804f0ae615d40bb85d301260c74193832901160d942fc86fd06860cfc698841d0cc6566c03681210a72048a089c04f0bf24dfc0e4804f0ae615d40bb85d30332024c18e83290bf215e43d485250dfa04441a181f102c23814089808e8393066402785730aea05dc2e985f90f522bcc29c86fd068613e4acd4199809e072404981770bf2149437e85730aea174c18e8329068604840cc959a839310bc049831d009e0584499417782ee4e120c3d4650cd105de049804f0d1617cc2fc83450cce19a44af8629078a01b40bb95e50a0607420bbc04f0d1617cc2fc83450cce024c334895f0c5201b4034963302ee02bca76893282ef013c34585f30bf20d1433380930cd2257c3149633065210bc23393e10a2e1152027c04f02ee061c29c94bc830f024c027834706a205dc0c3831d06520394267813f3071061e2a184c9257505de027835106a60d1c0498329268205dc98a941d0726022405385db0a2a07ba0bbc04f068e024c18e832902ed029e32180a682ef61c4a5f84ce8107190c3108177010608d20bbc645085e5a3c33441419e1642f40b590aa8243044c1f6409fabca0d22027c1410126013c15d831d06525794032851508aa5474b8a83d50112250203ec339066e2e4a027c12100fa5844049831d02c2013c1a2891f01aa027c14e801b04fe00bc108828f0589013e049831d02c201f4090961101ca013c0c340878c8605da027c093010e01f402783290df2545c28d4087824201f4b0881c9053a0bcc1a783452d46027c405801b07ba581c0bd808711fe117c33c950485e701f4090961102820bcc0a0970100fa04840e4829d2c22024c18e83290df20cfc2c388ff0cb62bcc1a6825305f10d3604984550a0e138217cc11310a50726090807d2c225b8448f80a50146019c00d81c905e7024c0728187830e0d5a0e4c33f03910a4e19c811080fb024c8cd807c82834bac049407d81260c740b087b4809f024c09080e5009e503c03396290242013c2fb85fd0fb2024c072807d052605041ab42938242024c02782f300fa58441ee407d8bfa17dc03e8603063a0d0c294829285e7048402785fd0bee01f4049831d3049013e049804f2bca0aec2fe85f7063a0ca4072973900ca1454b8a8455010610bc4a083d485d305ac7a1404f81260c7409083290a2a013a149c2930459013e2fe85f7009e1ed216bc16107b906fe7b4887d22a1048619380928193022c1b296e124de100a049c0930bf2552c01340938192009c18f8597037e009c19e80c901260c7cbc3951d293608a414e812101a60d4c73181730341048601380c9063e0cf40df949b04520a7404993412f0e0b5c1ab812127ee23ac0d042d7804e032418f833d037e526c114829d2a3a0b5c04f4093804e0cf418f81bf01925474a4d8229053a024c04f835305af00bc00d82c5823a0f72049c02701920c7c19e81bf293608a414e93412a3a0b1498a941d0ee2034c2ed969b281e024c0f742c586ae54dc94d801b27fe0f7214ec6430c42161c3ec866884535304052970d1a3d072608e8454837f032401381bf063e59da049c09307e106fe0e480c9004e0cf40df41c9819201ec013831f067659d40349341236a057a0dfc31f11da1062064c1bf2b9a06fc93d80c9004e0cf41ee833d2c7e03620dfc1bf004e0c841a385150192009ca4d86fd0bfa192c18d94bd053a50541b68408837f072406480270f6a0c840d0833d045206fa11ac605083e0bca114d49b067216e2106c71105c50766ac58e548193009c1908515019255840e480c906a20d4ca0e9315004e0c549a085db00fe07640f7c3b923d6486c094921e83b3009c1a983152682507498a8093293a07bc03041c9a73e009a064c0c9020a) (q (ReplayFast.packedGroup 6 0x22845ad41f582aa07bc0f9cbb115f6121c08187d1251907be0aa81ef0d3a50820f7ccbf027a2cda0f6d3e50dc9076625594831999075e5a28ccd177a520c17e8295063e1fec37293b1156e4dc42d585850f8507466cc83871ab5070e32381c283935f7404d41c582ae17220dcc36315e506c6080831a83330a0c438419383c6061e33f808a82ff136c5ab80fb112505f644986d108f505de14181d482d3210417e833b0dca08ac2f3414782aa08f42558509079a31d204dc33d063e0a54a4d809b01de081a09ec4890e6504e635d8520824323ac090891f0735048632a88eb123e1c82074c1a301d2181c40d90a681eb310c54a862d184a03d461a411b8316181a040c0810236065c0c5819f1f35046e040817d2226064c7de4081823604840409108824305fc0c48fa2823705f48c4410582460f7207cd63501f200e2080c6870dc103e60919775024903d616694b08193033406440e982fe1732073c527287d035e35f8d408193012415e40c78a561252045c6bb21e9013619a874680831ab444540358a560c8a019c53104c1001601a803300ba01640738503000900ce01980411da2001407380d70bf217ccabf804d0cca199c1e1827b1131013601a85730aea06c2020c0e701f20012018c1fb191a1c1c64740058066039c06b808b06ca17fc2f980050816509c018804103ae5452020c0331d92022c6ff8499009a3b441b2840b006a17e42b9857925ba091c36692411a4d00c604583650066100c06b8035019100160198ec901ae00d4045803100823b4406395cd2bca10ec15080051c3a36e401f811b07c23b040e888490a823a6c1aa817703d9031e01980e91b723b240458dff093201347688035018e1b34b6b40e9809a035ca6080c78bf217ba020c03301ce035c0638041303e37fa020c03301d236e401a85750ae6174c326808b1d920eac09a80f507c23b041ad895f2e063a2c0f98215017e010207ac0331d92022c24c80c701ae00d43448c8509b2013c73940e9806a15d42b985d30c9a022c0198ec90756035c01894c12c6a10ec11782771bb607d46ff8e8b007a04d43ba820302ee3a6a073c0d70066022c1b285ff0be615d42bb81051da203d40738403260a1574236837301d103d606b85f906e1039e04580d7006604046dc80f52a2a5afc0738e3d1c3a046c1f08ec10aba0644767411b8066035cae6803501160d942b995b7057e56fc9208cb881eb00cc76480d7011637fc026849901ea0f8408d8ec08203035c21d810100990416019808b06ca04e40908403020904e601a85750ae6174c06b8565078e0e22082c0350aea15cc2e9864d0a7a00cc0458ec9075604046dc81211d820f84060845b0f9e00cc01a85750ae6174c080808b1d920eac06b8031020a5454ae680e71c3a5aa4adb82bf1d3607fc734410580663b240458dff0332126409a8104824300d42ba85730ba6035c08dc55d262d041601a85750ae6174c29e8577020a60d4b29410580663b2406b808b1d720d643d384a719a63ada080c0332c6a376c01e8ec901ae10ec6ff81350116530411783ab0c9a00c448f824b1d1607d412e8e6881f300d4a2180f8808300cc73c80411d16022c0188775045e4fb4a5c814681f300d4a0640f5806a15cc2ba95c481d300cc76780350aea15cc2e98ed11d921a242668eb909520dda026c0350aea15cc2e9803301163b247688dff0932013206bc0330bf21bf49f080d72bca395471e81791c39035e019848a819350744af40c7806a4fca019ccd1006600d4027405386520432019c0330bf20e72019c11b0065013601a85730aea2e5c07c40338242013428780332b6e014c19495c280a7579402993232db604141228005020215ac28e832b0a7a00d42b985750652043403794570712566c0748af30e3a03d424385ad0caa4a143b34033809a00ccaee88c48067143c19580332dc20cacb868035014a01a40358bb3018e0324b0880d70a7a022c01885750aee014c3d4887f26b6071401e81390afe39b49b692b5081e0e5c7278df702d238ca09cc32b006a1a2c2ba857906520d0c1068228809b0134090c35106a6014a07cc0350ae615d460840e981ae00d404580310ae615d42e9959b27162bcc2758ebf0caa3b32026c121006a0134adb805304920354bb1806f00da0e241814053806a17e42b985f30aea19a42e987a921c901362b580350bf215cc2f985750a320134b5186690ba61ea40d08160809b1804345804d048a09241a782c1027901361ed80c901ae14f401a808b06ca17e42b985f30aea19a42e987a915e6566c09c804d0afe03a4029804114664d3473d4053806a15d42b985f90be619a42e987a9018e022c01880530faa116c43f404d8d121a2c07c804c828f3a2c73c82571bb5002e277800a827b0cbc1a2831a8273022c1b286890ae61a0c10982b91019031e09e8e51018e391a080c1391c42394a06bc08b07520eac75f40c9abe2578203dcd17199a34bc3b28d0a806b032403d803500161a0c1a8858b0dbd032603d80c9029204041e181c8819301ec01a81010786002c0dc8d9503b2035c245929f019208bc0c38e8b011615d42bb98731d720e8427d81432b6a0014093808b006224e432692f5028e1dd2080c68302021b7c2fc9196839300d400584fa820301ec01a800b00f600d42fc85730be615d4b348f830202) (ReplayFast.packedGroup 6 0x17f428c846f08d20fec1eb86e10dca1aa42eb8599042a1c32123c03308ba1462077c0ef23564ffc9f44245a2a61b4489a4005800a12920d2c005034908d60028586844f00142a14213800a58e2108c0052f55081e00287ca80cb00140324205800a109a0fdc0052c3907d6002962283db0014a8f41d9800a548a0ebc0052a49072600283f08333001492b417b800a181204dc0050d1d022e0aa84aa810715c43408870806700cc04d85190ad6058429a85370106345c6298d3f0f02022c6bc828709b62f9419f8150811714d469f853719ca314c28e81c901162f92041c56b02c214d429b819903ae020cbee833f0226054426d81d882a305ec41785c28227314428f8af28107001429a853703ea044c5c88be3176a136c38281110c865b5404183452fe9044e0028537022a491c0f68c51183a190cb6a808309b6044c054815083eb1ebc61d41eda48e31443828c4e83af06642b585350a6e14749dd9461039208140eb8b910a3e2f820ebc1d703b334ec28f8c3a83af0b7c24286bf248e313c58b8c1d0c161f040ea87350fd618b42b79403189506662b58c2d02a606640f28d1503ae2f04bee97f71a25075e9a98abb309e5d1a0ccc537198214d467f8c2d0a3a07245e0808b8152089443a4033813600cc2b585351a7e53742b585351a7e14dc672851d067a06649a08be51ae65f1c31d838703c6022a019c1d3013600cc28c41519f2657942e24033800a0cf49a094550ad614d429b851d03ae05440f881ed03b2294404185ab063a00cc5e78be317be12141c384db0c7e219a019c0331a7235c426d83392fe500ce0198d3d16aa0ce40f9c2ed101d00ce01992e51099076618e81a103b21c145f141ed999e338c5da8cdf09b60ce40f191e282a30cf49a094612a964e7c44485fd0342182c0ec8bcf17be2c042428103251a1f4442b81512ef65e920ecc60b03b234e45b38485022a1afc08183390de23844af28df283b3182c0ec94b1251a0c7c53141d990b24cdc19c81e3114219548f041d7867a4d0428e8cff19822f0468881150c760e1c0c9c19303a9074e1a0819883930cfc9ac97dd28c207d44ab4199a8aa0a541a08a9329364d0409ec855041a16740f540b7a93a526c1a082950c8e5b3442a96fb03d9026e0aa85190ad6147429b8535013607643fd87ff107a4cdc99d813d016e0664bee9359067e074c46581d1039235646858d55188e5dfc24386b50bd6077cbf68b6083930e1c46c41998a3a14dc0aa81d90ffe4cec3a987f90fce1fec41e85350a7a07cc0aa94332a9e075a05bc0050a3a14dc0aa81d90ff620f429a83db0a7a0cf49a09455039207cca1988cb07460664326864301065b5408980b708b61f4c4158712833314740aa81d90ff61ffc3a992cf034206645ec8c030e722ff20f9ccfd19b6333436a9684827b15ac28e853702aa07643ff933b0ea61fe43f387fb107a14d4a30813d03a607ccbee81fa83e70554a1981d7161a522a0ebcc47173a537419c875883a7553c614413da8c214740aa81d90ffe1d4c3fd883d259e0cf49cf934128aa06840e4813d119606645ec838717f906660548339159206a418f8546827b07643fc936519b6075c5a2819919ed026e2b585350a6e14740aa85190136074c09e984f2fba07cc25587ff25fa4cec42d954f0d62455454b8a8b15121b5453641f3842207cc5c58bb1184629c209ec5350a6e14740aa813d26b2081c25587fb0ffe20f499d82132a9e18b462183871195084e0aa84ab0ffe4cec3fd883d0e0a553c22c88ca840f055410397e91849081e0aa97e9096d04f629a85370a3a055410380e5027a0a4c108860b0e0a12ac97e885b066e4a345904211866e0ce45c5420782aa07bc10384ab0ff620f4465837f2d8619cc0e14207840e07ce0aa821129061ffc99d954f03e5084665f8ccb1832122411e86bf0d2607820f7c15503de12ac3fd87ff107a4cdc99d88cb2a9e11643168387171e0a2462141ef83de081e0888b8b0a3e2ec20f7c1ef15e6332436a8cd683df182c0f787c703e7309c36a8c1a83df1c1466541d3800a15ac29a85370a3a05541ed853d067a51540e481f30c9a190cc2780832daa09ac089831d03a607bc10384ab0ff24bf43ed885b22aa0ce45408a5714e6377453a42078672081a0f7c1d302aa07bc25587fb25fa4b3c41e885b22aa02a4a25943311963b747fc8227074a1f320f7c1ef040f29c46fe8bb083df07bc30c8ab515561b5455641f3834214d429b831d03a6182c0aa870522ba21443fa823d0956336204dc56b0a6a14dc28c9461013607cc102d84f065d07ce2b5853728c214d404d851d03e607ee4ab9359067e07d617e86a90dca0b9c1ab832f2b0209cc07841f382aa04f419882930dfa182c0f984ab25fa216c946833915ee1f1c57e413d82aa04f425587fb0ff21ffc41e87e70ea607d42f1860b27a250dc08885b7188507d60aa84ab25fa216c3ff87530ff21f9c3fd883d079e4a449468b1315ee2c54a1984870eb104f60aa928b027a178c30593d1184904f60aa954f18362c4409e8b8a8137147419e954b273e4d04a2a81a10136182c0aa81f503e612ac3fd92fd107a4cdc42d928d06722c1c12f8afe83e7055419c81f283eb182c0aa81f509561fec3ff92fd0ea6216c94681fb15fa2c1c57f838718d107ee99b883d015250cc0d48655022a))))) (q (q (q (ReplayFast.packedGroup 6 0x9a2128c1e32efe4bbcbc0423f8b661d92058c2250d76078c39740af81ca0bfca3086df09e60ad200fc01f188202162a980f8803f03e400f85532a89007e07c80b10aa6157c0b088df285a00e4a0580af0156007c04288e2842f026405340b181f202c42a98c40834714b4bf5416f844a4f4207ac4ef01e502c607c85532a8a02c2062cc43189e309412f862c816302c407c8553281502c607c80b10aa60ac2058c21707b6097407c84f509de157c2a9853d285a05843fe823f01e6019406280390df617f42f886ff29c602c4a8c8251003e0d0c25040c582c2044437f86c100721c54a718863018a0e2c39087b30686589c07a815302dd046e34382e081d3068c08d80e884bf0e1c01a425d81f2154c98b42178dda1462108cb5d178e056c61541ef8c2e184465041cb985a0acc5a441a58f4630720c4c7051a2905fe48d83b72d12485c247417581524b3c41e94330cb609920b8cc07164e18745d04147953e4e6c594410f8d725282041c6bf010503e60a3811304ba143c08781470226097407c817102ea03e4c1a8161001205fcbee87ae82ff054c37583292fba0cac0bf84db10e638dc3a4417f96d6062456d4175822609740b080f90a1e187c0d2814702e260d461d83292fba002458b82df1722314408186a505da600c0bf4171b06a30b467f83292fba00245a48bc11a2a0cd40a8c6b9266604543cb93652941051e089825d01f2051c287983502a205d400497dd0a1e0ca419582bd02e209820bac50f06520cac10b8a9c82a3301c60497dd00122e2436a8c14828f044c12e80f9028e03e40a881612fba05d20d2c643034a5f6a0bad7650ffe4cec3fc87db02ae187c32198350a1e0ca419580090422072c0ba817f15fe062453a41cb866a1a8c6c5883482eb2c2c0c48a8082a30584bee81570c3e190cc1a850f06520cac004821102a205d45a38bbf15720bb419a80971e2a0d0c78b417582ae122425986b702ea1a9c57e41758d6e122436486cb306d05465628bcb1a12088419a84890a5a118a0a3c14702aa5c5c3fc87db0ff61ef4c1a850f06520cac004825f30ee0a6a0a3c6e90c3e190cc1a81610a1e30ac19497dd065600240aa8489047a2c4c5c68a89042230dc3fc80971b460f9207cc1470a1e03e4087cc0b19061bac0048ca7050e2e94194935900a22cac6518779192103e60a381610a1e03e40a9810f02ea1ff40a9800906524d6419f805102a207bc26d8b551a76333c0e58d3883df2bcc6718b6b1ae2072e30683cb087105d63fe8d131982310419f8449066e155489b410f8a1e051c07c810f02a60ca40ba828710e6062e0c4832b14ed062604b822115c105d6004815316d62f8c08193330f361d2c0ba809702830cac56d410f9782002419a8d150d720ca443988430f2e4d94a50810f022a33fc29a825309a615aca05982c81f3313c616800918a20ca407c87fd18824d640288c1d0a3a18b461d83cb054903e658b81030012314434b8b9105be0bb407c8c1d02820cac5464141ade64bca07ccb9102c214dc12980f9187607bc08a84db0281051e0b0850f028e072c194821702aa0024139822102e22ccc15e860f0ffa4d64592876f166105c6110848702aa040c1428ae10baa1e643cb879b259e1dec97e874b0d5e520c28581710462062c0c485e529a109ce1398b890ffa0cfc028828902a1085e0aa8c07164e08842ea879b25fa08f425583608397051c287832902c205540e581c5044218cc2208217082e5d6ca1c8110842f1e9411081c502aa025c30d822f042e09e435185d515f909e61e687990f361ef497e83e90956194466442178a6e54f412980f907fa14b479041cb82aa025c30d83cd042e121cb8b87fb0f7a0fa4222856b0a3a14dc4708b1f03962c4210bc1550ffa09ea0a3c32904f200240b0850f042e1ff4620833f00a214740a8814705120ae45938c8d18e61a846404289980e305426d8c08842f0024144829d057a0a143fe848702aa085c1438b9f0a5e0cdc3f84217975a31fc19a8216857b2be41438b34853b0cac54e428986562a1213cc161065209e43fe81610a1e310419f80510a3a00240a881470ff21f6c144829d05730cac3ff933b292629a426d8a60853b0024195829b952e29646ee8a8a85130554004827b0656297c5628aab0d422ae213cc32904f20a240aa971700120cac3ff933b292620d2144c1552e2e1fe424380090dd20cac41a8a9714da040c17683e51bc6563c716427980120f34195827884f70f3461a8c190c7214bc05493cf095509e60aa8a73106a2b0c5628a8905061a6419a94170eaa01343cc879b15724cdc97e853504a612aca05847484e705546098c150672087c13686d52e5e30241298c0484c329bc1438aa884bf0f34004832914b2025c6ce947d1636187c356825b102e3c7424c94aa84bb0c84089425ba5ee5b34b78424b850a040cae54247a28a42bc257915282532eec0f18cf48227044c1238033049615549ea812902c2020401c95e50a320fec1c58893068611ec3688d790a5e33f2094c5552a89044e12380330aaa092c98b855527aa14641fa846907f20fec37f940b067e0cf40b081130df6123c2fe95e511260d1420281290736174c2ed9565042a03943864113a816044c01c81efac6655240be411383de044c68a424b80661554a0594610dfe4c5c37d833d0be2) (ReplayFast.packedGroup 6 0x4c08940a780260a5a031c01300c5028600984f080e7004c280405d802611ca02dc01310490166009887880af004c15a4047802622da022c013113900660098072802f004c1eb4015802a10f40e04015889e42e2009c05900ae005c0db8045008e0aa419e8017002614540048017009e0172009c05900ae005c0db8045008e0054009815d08a9005e02e805b002600540af8045008e005c2aa8454802f004c00a815f008a011c1ee90cf002e0d1419e833f056e0284520891d03c6006202dc05d0aae016a050c15502a6251a02ec777008a011c170405b80260054022804702be0512024c2f30305005ebee8017008e016402b81b7270a433c00a8013008a4e7c1a2815d053e016c0a98019009206b412b8f9a809328840f1890c8033012402280470032428c0c08f9e80b70054009815d00b2015c0db894f06da06b400c40178026015c321801502be0114023805b07ba0d14b6a80a1002e1bb428c8059002a041c3da405b868e016c2ab8013002a057c02280470bd9016e987805b008a0054009804702ba00e202dc347100900660248045008e063200bd39f002e002402d80191165016e00b800912d6054c00b800900ba25aa00bc01712d6016c459815300bb433c32197dd149617bc49385ab301d016e00b8019a192015c009822f253625ac1128015008a011c0ae8153066e553c3cc8761259e00644cb8411137a02a4a258ed51f4608c41a38f9d1f360afc0de8f728033015c009822f2536012402280972e6a3b5412b8f10802f5f741958329002e220443d88ad10ee433c176859f1145005e1948059002a004c0ae810900ae01240228047045e4a6c00c8337002e0f741a9864e802f015c009822f002e016c116861f00ba0d1486786431c1a1764053817b27d6211437d401980b601641838015002605740848045008e23d400c8965117e0ce4176817d068e0d320c6d0b31f5e063488143718ae2148439d41f9825a07e21b6c62d03c623d21b2c68d05ea019416043638d9e167a1b0c6bd03c61e221adc6a52f450d66112833702e90d561aa8b2102a62d4c5b5835b0f364bf41ac948286b72dac1aa93d316410d66297852d1686094c5af435586aa024caa24355867a5cfc5a180a91b062d7c9a08b81070e18ec41f8b6a810b155c042434da25a43740c68fe886930c7404941f983f20b2c39e4341875e04ec3944323ac4a002c3d843178b7a4d0a18ac8bd0b45017e005805e86170f1425143038436224217cc1b5036601ca179c31508a90b863b68038806700cc2b642cd8a6a09e2162c7091a250ae6683825319910ace35f87ec854b14b449041ed83da4b6a14ec15b0a5e0f3c225429b84a614dc0798278853314dc2b4427981f2159a139c3ed00ee009a136c3a307c21e8414c42638d264552013c027185e0c84026c04d157a009cb5c404d804e30bc1398d21009a2d2c96f874304c651cc3b44263804e30bcaa5864b198602a41368279043e2b24131833903be21045e14279804e30bc31c8273a73e3472026c027063a30ba013c273009a34740138b4b0e865aca139c04d1a3a009c5a5807528c109a60799460828f18fc0a3404d809a09a40138b4b2fba0c9c5e19353157909a64e586930d360fb445b8d1883ef002c370404d9a42009c1948b4a804f4b7c0268d1b0ae2009c12982691985009e0138d1d2fba2f0c6808335009a346c0138d1d2fba02c45e1404d809a34320acc15310e901360138d1d044a4d04198940b0a3a5f745e1828525be056c42387990f2e1e6c9b292fd009a34041298cc3104e0f3c633404d822a358c08781df218a0fb2013c2a1004e00246908317044a0cdc421879903ee346c323940b088214745e181591a324fd42b78cc304a634040268d0c83ef0cdc421879925be08942098bc30882192c66188e91a19009e01381f7066a2f0a013c02703ee2f0a134cb1d1a19009e1f6828505da009c68d85b328a5009e1508309004e502a0fbc3ed0c9a099442941478dd64b82061c147193a00241908c9b18121d8c0a38c9d064230241348c9112ea0b0c3fe80c318e9051e0a38c0904f209a41448ba305160cd414d830b0f2e4d943cc933704e607dc64d86930d7260a464b953d281631d428e8c910b1e19ec38c429b828e089460442898a4a0cfc22097ed051e0bd4b19873684e709e430c827283ef09e4a30828903ee184464a428984d21ff463a8c81105a324213cc14718122ca4142827919320a2463a8337044a505c3cc817519210a263fe826884f309a41448a9f04f21ff463a4279828e30241108619270a4c5c198851d1922056c1e792950cf609e2144c269028e30245948285066e505cc278799088a119441e8c752866324213cc147163a30220a3c26904f2326419e930f2e7e0c7c28e8c7519220f3c18e81552836051a13cc2790e0a326a13cc269067a5cfc07986ff016e31d40549341192e09a44bc8ba311120ce40f18fcb011252f407c856c84d3324c13481ad1922145c0aa852304f205848ab9111068e590213dc33d2c82551213cc269193a324c384939f193109ce1938a9e84d3002464d832118121d8c132c009065209860498c4083ef25e445b80f31931030e29783cf0c7e02a49e98225066e056c226843f0f321e6c94a80c3259e20f43a8848d04d2232ca1981a903ee0e8c095873c84bb207ca598723031a)) (q (ReplayFast.packedGroup 6 0x19f46c841718ac603e202dd03f22a21264368914100b644ca0afc7f508fa5d9c0af4165890e0c3a0afc4872f4d0546b87879d0ba9051e34b86990d2a2d32097d4c92b9a03e208fc52d048d031e06387fd023d031e63780c7182e618408fcc5d025e314a063cc6f023e031cbee8b9c823f31bc98b80470a6a047a063cc29015231bc62386bf022a314c1be80c6825f1ba4637804718ca4e1432197dd068a2e740978c2904a6119c6238c1709124f6c3fc87e70f92178459184d728c104be29e840f1872047cbd9985d2f7a1fea08fcc2918a631746328165187103d60aa823c81b74c5c194809281ab090c0e440cf8d9e410a042d5e500ca043408584d100de45f203bc8a906a900c6a418509079a00960128077191e002464680cf00ee323c1908c070062030c1298c7301520144a9f805f17421ee464440778062030c1298c730152009403b833d067e301c5d08709004e54fc64487b900bd01de6c18076806300940188c8f00ee00c46478025094e03cc3fe8c730e0a3234a308b27010a301c19e804526822e840bb8c88810b009425380f30062323c3fe8705191a51845938c73044a0cdc421879902ea017a018c321180e002464686b7094e00c419f8ba10516017c29684890e321a64097403180123234012934100625cfc0674031991a009464485b3121500960188009191a322c1948b27004a322419097dd180e2e84176859e80630094644863d191600c4bee9835174232040f18339022a021419e8c07051607541b094b318e60dfc2d5853708ca0c5a042cc8b306a32040128c892e7e31cc418805e8063323c6458031008e321c308869b0c86552c6038225270a0cc4bee8ba105161e12012cc8b010a00944b78973306a009c9cf82530722301c6398c87035e017a012cc81164e009464697dd17424e149cf833102a2301a042cc8b010a0ca46474085810a00946469835028d02160428c73004a32343fe8146810b017c64097dd079e14b42448025191a1adc3498ba1273e301c0ad81e12abd00962df90c51bb24c5c04298350ffa017c6408c73079e035459380e505ee36342ac96370cd6009495f40d5a70a0cc498b851d01aa4e7c60340d582b60a14abe955e810b4c5c1f58c8f1bb259249ba8c870c224e7c04297dd02e102166ec85bf01ca363436f84c12cd21ec418088bc80bf021468b80d5185a017c1938abb023e2f0414580f51a264e1419884e503ca1a6c06d40f5810a345c07a8076823f017c07a97dd067e149414782f51a265fb4af28075058251840dd804f0e05017e06a808501ea009c68b805f17825f7416240f581aa30b407a833702bd03d608f8d1302f603d4a30417b823e344c04281891a2d05a6028828882bf0354616815f1576088408f8d13169254b43cc87fd259e5f84660415f810a345c08f8d130c16035419381ca823f047c55d80851a2e035461697dd1782513499d885d02be098c68a415f81aa30b408f8abb010a345cbee8bc1289a4cec42e80472366343a08fc08501aa0c9c02f978a810b0214043c08706522d22043c0d5185a054c3608087009e0994a05811f17820d8c688408781aa30b41958abb08ae1e643b08221066e602c68786ad0c4a4d7c641823729b65cd42228d1304d6021a0a3c707004d047e06a8c2d1882502c5e0980f1a21035606a83211a2e4e7c03b8d1281b7011c68740d581aa1d1467f40d581aa036c5e087fd1982047c18e8b48823f05dcaa98d1081b7396c5498d1301e602da06acd1506420c7419e87452e7e345c5a4934119fe3304688817717825f74ba340cf8e16009a042c0091a2901de384802680bf30b45a48d17010a0cd414286eb00ee2aec30c82212a5a1e5c9b280cf00be344a067d83519fe0454994810f03be345486287fd30c234446608ea5190501de03b805f1906344c30b98350c8609dc311984f0bde33fc82b84450b561afc66083cb0a620a4468885bb1a1e15bc0a340859a2e2d2414580270666210c3cc93370e12344c32180cf157609dc31185ef0b5622846888f390109033e68b869f09c902163838d1480ef6144689833500bf1ff466082251086104c3cc8d110c8e502c28e93f4809b01dc026405d8b6a0aba02cc2250d89015e2fe85f701a20662022d68110820bf419d831f008a015c1ab820b00b21eda02bc0db027e0c2c1de83c30aca017a022c057008a06d419182fd0dca0174022829527621614940833b26810116420968100ae011410783bd0016334ca4d4045ad02015c09f884105fa0cec14a8045063608ac2fe81eb00c60c541de4045827e398c02286e500c6528a02ec2fd06765a0402b8295010a334c005968310820174a0e94a2810b0c6c1a988d080af5a0442082fd06760d5c105808500ae0ef400580cf04fa22f46ec80f0819f015c19d82fd077a002c0429681063a21041ab820b063e033c08f804501aa057c2a994a50101057e93d94a50f69047e19d82fd00ae0ef4005884106ae082c18f87b104fd015e042968100ae002c0ec811e80af0bf419d835710820c7c0428057041609fc14a82fd2762161419d8357010a015c9a0928080af09f402b408590820bf419d835704165a0418f806702865f940b49683294501660a180588027004c042415d802609e20a2c01305f1044e009829a8213004c16640af802602ba07cc01301f1007e009801e820f) (q (ReplayFast.packedGroup 6 0xebee800917ca045498b851d270a0cc40048225266602c4001879703be54d486282b31ae501ce0398baf284632a2039c07302de2e92039c115044a02c49e880031b1e328a00bc8290c861884334847125ba173c00b85d100e63ce4c30931708ce4e149cf800927c2145429d84f3015e4ec4197808501aa1ed2059c15702bd02c619c80b0815b4d640e140ab800222d2050c345040d027e34c8d4a811360d406d407d8bd21d52038c1470b9501be2af817080cf1ba406b405781422372021cd7718de10fc67d403f807e0a4c384807c807f0cdc5ce403d96a20a1c58f401d898e02fa00cc15502a63142008c0010bd9000e35f96908003547400c80c900220064af290ad1e3e444401e82a1057e0aec88c913300ae00043ca82c327aa452c0ff80bd025600fc015878f075e019a000c011003200f415d9133057e44640ff95e50002000c03340018022000402b8019007a0aec89982bf22324444af290ad025600fc1618043003a0084a4b80aa808700448a591111e3e00ac95f8731102a456432c8231076231aa000c0570022006401e82bb22660afc88c81ff2bca03442158001058602ac00e96c303e10006856842f22ae10ac8a184b101a2103c78f9111017a04ac001800122a20e9c0a4804322b1015e0088019007a0aec89982bf22320a84af2805700cf01948a84057a15a447c16581ff1e3e444405e812b0006015c9ea914a80af0ebc3719345224d000e78f9111017a42b42078003228610d43dd403d8032077400c810b0022006401180ed01d602d4b2f803d00ae45042b6804f03f61614b3e4057802202d4b2f914b222200f48a8854b00323c7c05e95e5215a015c0e380ac80af103c21a9143095e09b201ed4c90031004601e834301820224033805701c20304027809f12820042033c05701c20304027809f01720064af280710112038c037806701f612bc059811c81f725040aa8d3681c74ae437040c181c202d600c95e50f75027e032801880af038400c80fb01c20064af280570a661eea02bc0e1024e015c21a856880af038402b971500325794038812d024e19bc207803f0a7a04741d1809f095e02e407181792e2a3ccc01580c108465c1405a854481c705242fb85f1077e60542ee409f8746038400c95e500e204b4071803f007a0cc40bc815502a63ccc4f38c3b018207e404f80b5253a5c1416e831f158d049e00c80e12bca10bc3dd411da33205ac7b0405780ae045e070801901f74f54032856c80af038414c80570409038600c80c9819a5974a8a40b583fe080c05a849d102902fe8f284c721d60b2c907409f85d245aa01ec03d013e006205ad16302d63cea038cf0d02d642fa021c3c7094500f600c80cd303e5cfcb9380ac80331ed40668019068e10240c7803d027e010c161965d0239010e3da8019019a0d4cb8d83512dfe0d1c204818f007a04fc0db853d040601c40df86d102760bc43c687910f661fcc05a88fb0aba010a05ac84b09d2103c253882e80e31ed400c80cd068e10240c7803d027e06dc2ad8043832e00da01ed02b02da3c3200cc0b5207e3c7c01687b5019a0d4c1a883472e365bfc2048019007a45641e383c1078a06fc24b840d11f612641f08024807b1ed40668f1f207e00b405a83532e360d44b7f8347081200641cf807101c242b409980bf00561b3c9e082550086447c06488e48033080c05f801901f6446417782310f1a1dcc12a8271223e195c01e40fb8412095488f40e18f6a0d1c204803f01c2067401b40e1a07e1ed478f83512dfe04cc1a9971b017e0384016802b0112156c47d81a1037d038605a8ea10f6902d681f8f1f005a1ed4093813f029642b4b7f803f01c202d408b874101f60d4c0c4971a81f71ed40a681bf075e0e948a588e508564f5205ac7b5029a06fc09f90ad00de129c25684af22ae059c472403d89464562016c08d01f600f445a80b5005900f607d808d0f6a05b40668351068e00f4b7f8409036e0b2409f90ac807b03ec04682c30f6a05b41a883472dfe102416490ad1b0652fa016c2c302da03ec04687b5116a06bc01681bf0ab600dc0cf8198805b03ec046816d058606bc45a803d0f6a069c09a853d01f602343da816d005a0d4c1a88347036a06ccb8d96ff0812080c36886d3058e5e4c8ac911f0bbe125a0d7c8b50f6a507498a8347081217b40cf94bf1162455c04784c311f615240df41a7894e0b0c08a94bf2159068610183410da248520ccc347081106360c6819503223e320c6cfa30336429a0c4c2030b19023e139801183124c5c29c8009273e4c5c28e80470c86023c013818d18ba312460f8dfd0022317c547418d831a35940d38d5c831b520c3ff933b2a9d0626004818d02aa35940c48d60831b06346b28d89004e1454243825319d612ac00887fb0ff2111465987db03320d6462e4199863a552c5bb87272e1506360c6860b004e1f1c0c48253033220b460f41998c160cf418e80452a8a4d0428e94830ff64bf499b885b251a2cec5818b710022195445041898c16009c28a87c718920cf4022934128aa2f6c0c48d5e831b35840c686ff04a655141988ce718b214bc0b7418d9ac214e467384ab0ffe4cecaa78c59067a01140d0934128aa2fac6c0818983e209d20c3c0e505fe07da0c0c1d5022a14c41c3818682f70cdc1e7852f02b62c7433d86710cee) (ReplayFast.packedGroup 6 0xac04a800906aa0a1405987d702ca0cac02a8aa8812b0884015848700120ca41aa874d02a232e2015c0091a4e0cacb6b8ac5065200ac1aa407d82aa054c6254035812a2fdc01a8bd100fa2fcc0048088812b01f45f9809501462f9a04ac03517a201f4c1a8bf2806b02545fb803500fa2fcc051c0030e0e2fd204ac00917ea01f45f98329006a149c32184dd0a7a129c0d680930e020d1c04a403597ce01f45f9931700fa2fcc01a8bf717ba14b45e280130a6e5f5cbe08329176e1a445fa8b05079e136c0c2403580fa2fcc01a800317e900d65ee8bc509b61adc01a940b17e2097c1118bb6806b2f1429684db0d821bb435986b700fa2fcc32184a7002614dc5db825f2f0a00d45f887f906fe1f9cb3785a906ba50f42e080ad273e051407b8795073101f65ee807d17ee1c245f387fd176e1b9c18983cf0a5e05ec5ca833d0e8a4d045e88bf104ce087c18f802880fb19340048bf50e162f9c5ee807d176e094c089953d0a6e5cfc5e880f30a5a0d2c2e9905c80fb00245fa870b17ce2f741908b950c6e0f3c0518ba9309a0cac582802911820a140ab807d1155028e0048bf50e162f9c1908bdd172a055c00b816100de004cc32409f89de057204ac4f9235102462898016811b05841208f470cb62bcc04e9750810b0c840b085f5080e196c579809d048901e60b0832504b501de0c6819d033e065c7c340739f52066c856406b80be14b429782b880d301dc313404d809a0fb2033c013009d014e07c856c8077122433a402d8b525b3c2d2400f8652005c01283210656017c0aa816121124fac0078353068e00ec016800100a500ee37f9341270a00ec2e98649158500b61948017004a18ac190832b001e0d1c1a8806700be05540b086f727d600b461881cf00d21efc08d92b1205e0a8c88b406986424fac0168c31039e005c0129089186e18ac195800f068e0d44033805f02aa058437b80690ebe01ac04696ff05da2e3408d92b1223100b61948017004a0c84007834706a64fac844805f02aa058422b82850f2e00b403486ff26824e1401d85d30c923492016c4570f2e1dec3cc876126e20a1411089dd13b2349c30a81cf00561eb4a23925d276e079c99f802d01fe0eb49e0400fa7d60ca400b802521120c84195806702c21ed4046800f06aa2b14693802b186d003e194832102c2019c3da951d011a4fac00b80252112017c195800f00a601cc54483370a0a0d0c19f880b05da29ca039c1cf1862115c3cc87610472349498b98610125014e5898a5f169a18540bd8b370f16024c111400f86520c840b080670f6a02349f5805f065605540078b1314be2d34110861504761d6c23e9440801f4fac1948017004a4224190805f065605540078a8900a61e5cbfd405395120a1401480710f561dec15586cf0d8e160428886090f260224561400f8642058403387b5011a4fac0078c310442115c3cc87970ec21dec11d809f0c1e34a45e2400f86520c840b080670f6a023400b8025211218ac37b802b00d61d7c3d580690db2511cb0287bf186a16ac367862d101648a400782fb0262014a035c21f110501a63d5877b288e1b3c0f340678652005c012832102c24224ae6806500a6159c2b6801b8216006cb2f8031ab9a00c200bc32b002d014e139809309a9005e1908016808f0ca4a64856c802f0ca40b08009002e06b40d583db04e6000422a927b11aa001c0518569126e15b2015c22108ae1c944414017802e00acaee808d06520d4c1a395cd01565c6c12c840880771574049402b8642005c0468329005600043da8031a4f61152015c32900124fac00b8097005202341ed973b112e076c8b1837b086646443ab836906d60d9cb56917503fa025c0488095005600ecae1888f039a414407e81e8802f0f6c00b80311e665b840a9911080630c24a60816102a63c7a00bc3db06524fac0188017008e53041a98f4d0012195c32d8f6d1ec6029c7a9975f2d3e15942ae8f6906423dac368832d00a60d546bd8c36808f3ccc003976f0cb64682018d3eb07b65f0430f80310cbe3cca018c0072e1a0294bed866b00d601a403c401786420ca49f58a95163e21bc6304003a70a0d1c001400d8516089431e81e311420974c074003802e190c9cf8047105200243268003018e20740068c0b1896017caa685ab2b5a1b7c072826e801b4e7c004864d0006031c98b851d2fba00346e38b8d273e00243268003018e4c5c28e800d1b8e2074018869b0dde216499b80670dca002c10840678b5616fc6c2400da73e000c00b97dd171200344099461030e135c36480c2801b005c9cf8003103a003454280090c9a031c0238c0f0d3615bcbee8b89262e14740398b0f010a1b9426b800b00cd02162d585bf288e1f8c316400da73e002432680c7008e303c308869b2fba2e2432188290c4656b479c85ab001901cea30818709ae019e03380c280634c5c28e8dc7008e30c2001c0172fba4c5c0238009000601cc0188ca91a7e35b45f293330a7214d43cc8ce51aca017c3de8ec68063005c98b851d02b64f4c3cd92fd006101ce98b851d2fd6017c00b804703de1a748ae885108fa005c02381ef00064e1419897dd05a24ccc5808187179d000e00b93170a3a4e1419897dd001201cc0018617010a1f1c02f40858c2e0f349484003a62e14749c283310012000ca6e822508c5)))) (q (q (ReplayFast.packedGroup 6 0x1fa425d40358a5a508a018c0310f321fec14e4031844a05d2014c0a90c7210841ef86550ed64bb44264025a94a01b4a51401b832206547ca4017897e089a007c51500130094194800f07b6011c00b8013006a00f437d863300de502c190801b02c20cfc1a2803100120cac379834701f213b40f6835f0082208403e80290c9207146304035868a187c321950f006900f6195800f07b6011c00b812f0642058419f802b00120d1c07c80f311be236c088803d014a234c3964047801e0f6c0048d832e7e005c04a832b2bba004c0978229100a01bc02a80470ac20d44a5f94bd00ee0212023c0f92ae20d5a018c0472e7e360c00783db064200ac0048017012a0cacaee8013025e08a4402803100ab0d4c33c802f09fe03e2018c57b2682004c40285d300de360c01880bb01f20a4c1a8808c808f15ec007801b064200ac0048345067e058400b8013025e502c02a80472e2601bc2e9832b07b202ec088805d186a3ed46214055801e0f6c00b8013281604bc190801b02c20cfc2bd802b0012022403785d3068e03e409084d7013a01743f78c34808f003c00b801306420584004833f068a00ac0188035868e03e2018d40b11ce15ec26b855f01e6236c10b8f8300ba031200dc01b004b003c1ed8090803700940078017012a006c309856f064200ac00480131722021ca0586eb10ca0dac1e482251012204441187df034a1e7c1298bce804b006c007801707b60c840158513010e004c143940b100e18b200dc329001e005c00d800f07b6144a00dc00f0056006c02f8287002e004c6208b0102a6062a00dc00f064200ac6258b1727d61a6402f832b012a004c0818a8d17220b7ca0580970c36087c17683390c5a227cba29452801f0c840188329004a00d402a800f0036143c9f58c4a803709945c8400f80aa00d4004800f04ca09cc5c6828115ed003e0b08055006a143c9f5800f172a01f458d8103188240fcae6801b008d015601a802b0d72015428793eb001e0584625807d16360bb41418e3b1299015601a802b0012024c139940b0c5a058402a8b1702aa016a02ac02b05da0a0c19c94530b5620ec2d98c350502313a01ac02b001200d4143800f0a1e09cc0b0815300b6021a01ac02b001200d435693eb26be02540b0815300aa09cc0d6805b00be0cdc125405584e6016c4394035865600ac004807100aa00d40148265067e310404a822126be14d43fe9359001e058403e85d300f22d945ac8b7900d21d9459e4079850a040c18887970ef60ab417596792bca033a012c3290056002403c8c0f161e4fac1958095150a204c5c482ed004a166c3be877f259e1f7c6ee80c30112094c6098c0506722b2203cc329065600ac012828700f24fac04a8af914de115c3cb877b05b62e9436397d8812b09940098c4080f300ac143832b0dd62cbc0148035050a115c132935900a21e5c65a835b0185016e0498523035a444c03f8351048900c619080310652016c015807918160254bee87fd26b201446098c050c5a030c2da8764812b016c03c8c0b0dd200ac34a856f10262e2435c80951b064d04b9f80c30c5a301424494f72e8102565878b8905da1ae440986e90d2a15bc19886310c5a54fc061811509121a04087407980b62c3c015800904ca024c4098b8928160ce417686310c59016e2bd802b00120ca402a805b012609cca05862d0ba605842d7870b189e0274291915a80b70ca42bd805500560024195850f001e058403c815500b501e66278b1707062a3202dc7fd0af600047d4806b0b6a016a035c0a9184900c62bd83210056002403c8031065201ac195850f001e058414380950222027462093590a3a174c0518487290645643fc95c10d861442051cb690b222b6204ac5b502c215ec0a9805ba2b2174cbaf85512a7e191c80b810d00b501ae194857b00560024132809304e6502c2e981610e160176a058111013a0a1c0358d2b0b5e456a018c079065200c402e8b330c122cac3fe817b16490176018802b0656017429a80c3004a1adc14286eb090a5f643558aa080bb3104a05805c806300ac004827304ca00c202ec09514de01740884095866a0bb41428ae3154e5b2455240798af6015430f88290c86199c2d597dd065200ac004802506560a1c15e8daf14dd015641486431c0e187c33383c506520024044802b30c213e4049940b100a1764b0d832b27c20d1c0368235021a05f2018c025050e1c2c5d5402b80560c84004832906aa0064018850f07da015403c82850442025432e805e812b0d5414283110f361d2c97e87970fb6568cabd80951a12094c66540958d4a040c243823280f330dc1408c5080ab0024015832b0062143c1f6832906aa2b6c1408ac480630c841948161001200641aa800f020640fc000803080570c8402a802b001230541948009186e005c62880192e2e1fe43ed8161090e004c1aa812f0d4a040c24f904109ae14b407c8c45068e360a02ac02b00120c842898017182900ae01580550012050202ac0550056002404b832900be0d54110830900322b8202ac02b0012329a015c00900560ca431286ad27d6144c1aa8013025e015404a802502ae01e408190410a5e34b204ac00906520d5411086ad0c4a00242ea81c50f4a1e64319826b046e11143288e0715e50156194800906aa0cac5628aa9090e08940a8402b8652) (q (ReplayFast.packedGroup 6 0x11c02a400d8afa00f419b87090056044401d86dd0b56003402a8225008e0d0c9a040478a3a4f446b7403b807615f201ec57d007a00ec370403d80d2011c28e83370e1208949e88b690e1200ac088857d007a0cdc2d5800d008e1b5c01882250a3a4f4469d86bf022a135c42187970fce12e425a837f0906016a018c02b0e1200c402e4069808e1474384802b02220a2c19b946f01ca00ac2be946103da011c28e83370e12044401e85ab001a14f4112830900ba5ffc69d8161068a045435f821d013a0b5412b887480bb130425e805b838635ba023c3370e1200ac088803d0b560034111940b008d0156a058709005604441118047b0b233ca01ec57d0dbe00ee35480310e1200ac0888225266a4cec42e91b31ad100c619b82250a464f42015c53d2fba15f417e8337067e4d0401583bd26f6002cb349679028603c2015c2fd067e4d04620853d11e200acc3586a902364a04ac0830b09464c5442f402b8dae07d2014c01915e50086627828700bd006601584a700621d0c01080290a5a00ec1618115007a5cfc29b8113067a52fc0b08019215d00f601580290a5a00eca1181150912008401e8047079e0ce43ae4047984e554c67a403d806200ac014852d0076508c08a86bf004200f4613804705060c741aa404789121b9c041869d199500ee015802900621d0c30580210076011c9ac816906aa0154142869f09121b9c0bd83371086491467a4055806200843a1804702d20d5434f9359067e00ac2538029009a00ec244852d0c161b9c613862d079e1aec01e88312f3e0dc2023c03b005600a4018860b00422eec31c80a902f62e6c19e93410b4e2fea01dc5b1006100a60188743004200a43fe8ce280530084014803b005614c46b880a90c8e552c628822502b100ee5f193591ae100a601d802b070e14c425380310e8600845f1833f009a05a46288355066e210c23c8028807700ac1c385310c6e04540c9402b80621d0c010802b008e3364b9f833d0075011e01887430e8a00ee010802b00621d0c02d803b067218e402382532a7e309c67a812919c60a2c00680552915011e0108031008e1d0a02dc051008f1ff466c403b9776094c5eb402b8062182c010802b00760cfc0238b9b02f62f8a023c02b008e00ec05480310e860cfc29a953f068a103c010801902c2016c032834700ba54749ea880280bb0584010801901523eac7d0852f0cae3144c078d7080b714d4a9f8109036652f40bf8fa10cb63e92023c0310c16008462287c71a1100ee01887430c1600846c18c4502f634f2015c40f00621d0c010874501e602a40e98bd7063a0d543a2833d2682354c01582c303c60ce401d94bd01b2484c083850480773f2cbe983e7283e3f0c7bd82a71fd100c6010802b006231c419e803b1ab61d141a486fe80770084015803b19fa00c4638833d0c960c7c57a949d18065cfc1f693411b320ce4bc0876b0fce039c69a403b804200ac0188c710056129c19e93411b3235e4026883103c6300a018c021005600c46ad803b1b3218e402d8289066e300c145804680630084015825319fa0cdc018403b804200ac323934108820cc4601805d05164d04198940b0a3a191c35f81151af2522c01d84890f2e077c3f394cb0b51016e010802b06aa016c69a404790e200340f180470f0d016e010802b050a1a9402d84871af1016e010802b066e016c02ecd5b04a633f4018c0311af1016e010802b066e1bac02d8c0325a235e202dc4a7004200ac62084410a3a192c3238cfd1b320744ba687c5005101563cc80478cae4052019d213000100b60aa92530479008e00980008043011c00487050066008412980512a7e360c19880710b6600345f2803117790086023803300121c1402d853700aa01a40389341068a054c161864700421c1402e8115061201dc03c402182460494036802300424b2401640798c8e03cc85590d52e76225c32b802d2d86168487c4077822a0cd414586b90da20b4cc22878280d3016c023803300aa0a1c29b80090e0a16542d9807a80ab14dc00487050e160174034805500e101a69a0935906625a140188be480ab165402a405d99b601a469f40558a6e01540b4805c80e335cc67b8069866e00c202ec05d19ca2db419b974926c2210a02ec6b7047e2d1434c8285054901565fe80552d09016e079804700660c2400487051882502c0ae81b5297e06cc02d8bfd17b216cc0a98be502c214b408f82450606456a02dc04701e605740d5940b006600243828153066a0a2cc11830d1ae635543cd852d2a5501369a0805a80670024382804d00ba4d0402387050012013402e8d8300662f6402d8c468067011c3828009009a01746c1803280bb0cfc19e8b9c80671c140048047009a5cfc02e8033177a016c614405d97ca314c02dc2952936515409e40338a6203cc0aa83cf2abe1fec41e93372e9250cc3168bfd088a515414a949b0066334c1064055847e2f92026c04700121c1419c804d2a7a502c323953f0a3a552c6238c530f022234614404d8672011c0048705009a18b43a2833d1aaa5cfc08a8cf7063a2e0c0878787259e2b2418f8af0809b0ce402380090e0a16cc128804d153207cc1938b22809b0ce412880090e0a1d1419e973f063a0c7c55b8ad302ee29aa023c0090e160132020d1210f2a3eaa01ec3cf0912182c37383870272) (ReplayFast.packedGroup 6 0x3c4814033804600dc3da8033004600dc01e87b50716003c28e87b501f201bc013803501e500ce0098032806f008c93d802b0046532407c800e8067008c00787b48047008c019801a804700dc2ad855d002614d401e834706a606d40d9803b004605cca5f8907007e018c044403f806e00f400c803a8047008c01b403b86a61574014403781260d1c0044035813e0062005c07b0015000e001800a80630264005402dadba002a014c3850015009ec27800a804b4c5c005402188da002a00fc66b001500569cf800b001b00a400c400b802a008400f802504a600dc297800b2fd600b2005c015001600c419e800d004d007e01084a7003e044401a802d006209ea01bc00b199100b60058c34804b002c68340218016017a006c0090af9002e0128af300120cfc088833d002a0084005800d002a008434e8c43189e039c3f292fb0e3649cc41b400b804a2bcc004833f02220cf4198802104a60c640058c4f184a01acbc2863f278e1ffc3a9854f1f8d002e004833100420a2c29e8015285e002a012c0210e0e0052010c021005a009469d402d805a007419f8037004a00540889247189d00de018802c804b00b401880370a5a00b400e8331002a055407a87ff25fa1d4c42d8025067e044408a81a90ffa01aa012c69d004900de016801d0662008400a803100b2310a012d45f0d890086016802515e600dc08882870222009457985352816094c3a2802100d618b46128161013a14bc0f18040806f0144016c02d1ac200dc00a808f0346351201bc31f18b100b600a8adf0c321a746b0802d011e3512014c33d0011005601b8077002a00ecb2281ad008600ec0148069006e0c74022826080530054b22805d0672015401b808b0ffe1d4c03b81ad02aa00a4943403b80760cf402d403b806e01dc0d680150612094c0214037806e014400a4037802a14d400a803709de5184038802900aa05740da81b300960d4408c805723561b940aa8215088d00de00a874500f100a602a80150a5e094c02e4015802a01a400fc33f003a61c200ac2c3002a0cf49a086fd0c96011a00ac0150ffa0174036811100aa14c400e83cf067a143402d401580da016c0888335007e01dc02a815b003e0c32004c009003a5ffa005c055001a3582004c04d00921bf4325803b0012002c00a835110be4f5416b4015803a00549c29341006e0d5a004c03b270a00740148008809b007404740498dfe130c37e864b270a4d0400e808f001e0124444803712824f5400a806080931bfc00e800f098600740479385268200dc4a082fd012900ee02286ff0076130c37e85fd270a4d040778087036100ee00e9341270a00dc00594550dfa192c2fe85f1063a005418f835700920c6c343868d0dba13441dd803a80930074909800f009100ee36e84d127f24b0cbcb403780160d4498a941d0fee07da014c2fd002a0d5c03983bd005259cc09f986b0d521bfc9a08089250214fa004c3390011006e01b81b7027e003c000801a806f0d1c06680d3001e00dcaf2801a806f003c0558037033e1022014c68706ae04040fb804c802b0ac400a86c1009d0056414803b00520d149a0834f06a61bf4325807f001601d404182e7252e044400a854f189a0b3a041d341028659a4078403b868a4d041a7835307da1bf432580a10076002c03a824d1a8a36046738083070e02a40888ff5008a0cdc62c403ba6821b8404886e50d52086494085d72b0209fc1e08249011e5464078803b030501fe37080910dca250435482192502175c13f83c10492546401d4073809a00cc005807e809b531c019c347003900c619e801c80370dbc00d8072805f00bc8888fbb032a46b2017c8ef026d009600e84ef0109007e3cd92fd2b45007600f802f003a4d04a2a8295004a0832017c161003f007c00e93850dfe004c37e863300624d046c1973f29360134019802e809b313c6708337308500ce0ad8337227500be316806b184a169c621401f8dfe004cb9f94e32426045a00ed73f0dfe004c019934100624e1437f8013003a007ca2a81f100c1007e1498161013a44ea00ec353270a00c4b9f9345003e044401783dd006200740b0402f803a05846c196330dfe004c00e82890f6a092401e401f806200749a08d832e7e0b0c0238293003e00bc98896330a0900be9a282d6803b4e1437f80132682360c0268111252e0d3c18f802f02460072018d3411b06193407980190dfe004c046803106a615b406e8091063e361a018c0190dfe004c0468d8301e602dc9a0945503e25cfc0188060811b006432686ff0026360c079808d0ada0584b9f80312682025418282fd020902561ab80918dca1b841e28818811b00640b0973f1b0603cc01886ff268215741a98089297e05ca044c2fd077a61ac08082e30236083c06f40259b062fb49a08025051900c601894bd01f1021ea00978327fd011e023806c810b0d1c084404782220174023808383c618f40c0407d868e004203dc64302c500fe02d828b00d10026004803e80f300240dc40438012010a03bc0091b1101c60048b8680db00246ac40698012300202ec00919f5016e0048c6e80ab00246bb40478012365a01ec009065d00ee004851680634f54a5e856c8057000422a400d8afa14f401e83050076003401585951772502c01884fa805700f401582eb0e12044419b82250b3e))) (q (ReplayFast.packedGroup 4 0x2400d800f0011003602780008013005c698807d005500160028009003214d400f40058032003403a94610009005e00b800980460c7400440238016005401e4017802e00540b48004802f002c027804505fa0014072828f28c2005c04d82e506ca5f4c27192b0803b013c004401b80260002004c1610003000400e83470002057400d8039002e002400240178286039400b82128013006c0408039067650b400b8008803700040ae80652a3a006caa28001000a057400b80e90f6a0d1403788030049006e494800101f203cc01240018036003c000802e803f000c134800d0009002e193800a802f039400b81ec80170c7c0024009867a00160b08005001e0022002c0050066008c004800b01f201bc0a78029004e00c400f821b2cae032c01c82d90101009e0148009004603e4a64806f004e23aa014c34f0015009e0058009004603e436d80188017002401e806f004e008c004803d00660924037951d000a00e41ab80f9299223ac0eb80188013008c00280332a3a00ba002c023006600f41218249049e002429a801d0df2001401680f300a50026019803d049e0924011804f005249ec01a80090402002a01ac04f006600f41278243006900a60278033007a093c1218029006b002437c8004805300cc01e8249005200f401982490046) (q (ReplayFast.packedGroup 1 0xd1c011831d003a005c0008535002652fc0084007802e001c0068053001e15a420e802a800f0024002800700420032004c0090f6a003e03380008013) (ReplayFast.packedGroup 0 0x1502c2002c0028003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37585 : (runProg 6 (evenMask 217) (s37585,get4 s37585 0) p37585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h23 h46 h64 h78 h79 h87 h94 h96 h106 h109 h123 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37585 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7009,(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4621 u109 109),Z7670,(R u4 Z986 4)⟩,⟨Z1970,Z5504,Z1970,Z1970⟩,⟨(R u117 Z2748 117),Z6158,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4136,(R Z7141 u46 46),(R u65 Z212 65)⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2082,(R Z5663 u106 106),Z2082,Z2082⟩,⟨(R u57 Z2929 57),Z6462,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4333,Z7293,(R u14 Z453 14)⟩,⟨Z1436,(R Z5319 u109 109),Z1436,Z1436⟩,⟨Z2293,(R Z5754 u106 106),Z2293,Z2293⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6745,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4486,(R Z7440 u46 46),(R u15 Z710 15)⟩,⟨Z1773,Z5409,Z1773,Z1773⟩,⟨Z2582,Z5843,Z2582,Z2582⟩,⟨Z3570,(R Z6897 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7038,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4656,Z7730,(R u53 Z1032 53)⟩,⟨Z2002,Z5536,Z2002,Z2002⟩,⟨(R u117 Z2782 117),Z6222,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4170,Z7173,(R Z276 u78 78)⟩,⟨Z1288,(R Z5130 u109 109),Z1288,Z1288⟩,⟨Z2160,(R Z5681 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z6570,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z543,Z4361,Z7329,Z543⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5337,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2403,(R Z5772 u106 106),Z2403,Z2403⟩,⟨Z3337,Z6776,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z727 15),(R Z4521 u109 109),(R Z7475 u46 46),(R u15 Z727 15)⟩,⟨(R u4 Z1822 4),(R Z5444 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z5962,Z2649,Z2649⟩,⟨Z3620,Z6920,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,Z7065,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 Z1107 94),Z4696,(R Z7827 u46 46),(R u94 Z1107 94)⟩,⟨Z2028,Z5554,Z2028,Z2028⟩,⟨(R u117 Z2833 117),Z6286,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4265,Z7199,(R u4 Z347 4)⟩,⟨Z1338,(R Z5152 u106 106),Z1338,Z1338⟩,⟨Z2220,(R (R Z5709 u106 106) u109 109),Z2220,Z2220⟩,⟨Z3052,(R Z6658 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z580 68),Z4388,(R Z7373 u46 46),(R u68 Z580 68)⟩,⟨(R u127 Z1592 127),Z5369,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u64 Z2460 64),Z5796,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3427,Z6809,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4554 u106 106),Z7544,(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R (R Z5465 u106 106) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6034,Z2698,Z2698⟩,⟨Z3679,Z6946,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3889,Z7093,(R u68 Z165 68)⟩,⟨(R u23 Z1151 23),Z5079,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2061,Z5573,Z2061,Z2061⟩,⟨Z2897,Z6366,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4293,Z7242,(R u1 Z389 1)⟩,⟨(R Z1389 u123 123),Z5175,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2254,(R Z5728 u109 109),Z2254,Z2254⟩,⟨(R (R Z3101 u123 123) u128 128),Z6725,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4409,Z7405,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),Z5388,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R Z5819 u109 109),Z2493,Z2493⟩,⟨Z3531,(R Z6865 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u23 Z924 23),(R Z4582 u106 106),Z7599,(R u23 Z924 23)⟩,⟨Z1937,(R Z5484 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z6102,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3715,Z6977,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7016,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4629 u109 109),(R Z7683 u46 46),(R u68 Z999 68)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨(R u53 Z2754 53),Z6178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4146,(R Z7148 u46 46),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),(R Z5105 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),(R Z5667 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6474,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4341,Z7298,(R Z490 u106 106)⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,⟨(R Z2319 u46 46),(R Z5758 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u64 Z3278 64),Z6758,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4494,Z7458,(R u15 Z714 15)⟩,⟨Z1787,Z5419,Z1787,Z1787⟩,⟨Z2602,Z5848,Z2602,Z2602⟩,⟨Z3579,Z6902,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7048,Z35⟩,⟨(R u117 Z1058 117),Z4673,(R Z7791 u46 46),(R u117 Z1058 117)⟩,⟨Z2008,Z5540,Z2008,Z2008⟩,⟨(R u117 Z2786 117),Z6242,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4177,Z7182,(R u23 (R u15 Z301 15) 23)⟩,⟨Z1308,Z5135,Z1308,Z1308⟩,⟨Z2194,(R Z5685 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z6606,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4373,Z7340,(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5354,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u15 Z2410 15),(R Z5777 u106 106),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3352,Z6782,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4530,Z7480,(R u15 Z731 15)⟩,⟨(R u4 Z1831 4),Z5448,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2665 u123 123),Z5974,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3639,(R Z6928 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,Z7071,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 Z1116 94),Z4702,(R Z7837 u46 46),(R u94 Z1116 94)⟩,⟨Z2033,(R Z5559 u109 109),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6306,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z358,Z4272,Z7220,Z358⟩,⟨Z1347,Z5158,Z1347,Z1347⟩,⟨Z2228,(R Z5713 u106 106),Z2228,Z2228⟩,⟨Z3062,(R Z6674 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z587 68),Z4393,Z7383,(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),(R (R Z5374 u106 106) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2471 64),Z5802,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3455,Z6821,Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z4562 u106 106),(R Z7562 u46 46),Z864⟩,⟨Z1871,(R Z5469 u106 106),Z1871,Z1871⟩,⟨Z2703,Z6050,Z2703,Z2703⟩,⟨Z3686,Z6957,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3902,Z7100,(R u68 Z169 68)⟩,⟨(R u23 Z1155 23),Z5085,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2067,Z5578,Z2067,Z2067⟩,⟨(R Z2909 u128 128),(R Z6386 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4301,Z7260,(R u65 Z418 65)⟩,⟨(R Z1393 u123 123),Z5180,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2267,Z5735,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6729,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4414,Z7414,(R u14 Z653 14)⟩,⟨Z1724,(R Z5393 u109 109),Z1724,Z1724⟩,⟨(R Z2504 u128 128),(R Z5824 u109 109),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3538,(R Z6874 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R Z964 u87 87),(R Z4590 u109 109),Z7630,(R Z964 u87 87)⟩,⟨(R Z1948 u46 46),Z5489,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z6114,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3721,Z6983,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7024,(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z4637 u109 109),Z7706,(R u68 Z1008 68)⟩,⟨Z1978,Z5527,Z1978,Z1978⟩,⟨(R u53 Z2758 53),Z6197,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z237 14),Z4154,Z7158,(R u14 Z237 14)⟩,⟨(R u121 Z1268 121),Z5109,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z5672 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z500 15),Z4346,(R Z7303 u46 46),(R u15 Z500 15)⟩,⟨(R Z1472 u30 30),Z5329,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5763 u106 106) u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z6766,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4502,(R Z7464 u46 46),(R u15 Z718 15)⟩,⟨Z1799,(R Z5423 u109 109),Z1799,Z1799⟩,⟨Z2610,Z5858,Z2610,Z2610⟩,⟨Z3587,Z6911,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,Z7055,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z4678,Z7801,Z1088⟩,⟨Z2013,(R Z5545 u106 106),Z2013,Z2013⟩,⟨Z2805,Z6262,Z2805,Z2805⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4182,Z7186,(R (R Z333 u79 79) u87 87)⟩,⟨(R Z1313 u30 30),Z5142,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2207,Z5690,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z6622,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4377,Z7348,(R u4 Z557 4)⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨(R u15 Z2419 15),(R Z5783 u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3359,Z6788,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z773 14),Z4538,Z7486,(R u14 Z773 14)⟩,⟨(R u4 Z1837 4),(R Z5454 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z5998,Z2670,Z2670⟩,⟨Z3645,Z6934,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R Z7078 u46 46),(R u4 Z154 4)⟩,⟨Z1125,Z4715,(R Z7844 u46 46),Z1125⟩,⟨Z2040,(R Z5563 u109 109),Z2040,Z2040⟩,⟨Z2869,Z6326,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z367 68),Z4278,Z7229,(R u68 Z367 68)⟩,⟨Z1363,Z5162,Z1363,Z1363⟩,⟨(R Z2239 u123 123),Z5718,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3071 64),(R Z6694 u46 46),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,Z4397,(R Z7388 u46 46),Z599⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5378 u106 106),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R Z2476 u46 46),Z5807,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3465,Z6827,Z3465,Z3465⟩⟩,⟨⟨Z888,(R Z4569 u106 106),Z7572,Z888⟩,⟨(R u117 Z1900 117),Z5475,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2710,Z6074,Z2710,Z2710⟩,⟨Z3692,Z6966,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3967,Z7111,(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),Z5091,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,Z5584,Z2072,Z2072⟩,⟨(R u57 Z2916 57),Z6414,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4313,(R Z7274 u46 46),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),Z5185,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z5741,Z2276,Z2276⟩,⟨(R u94 Z3202 94),Z6736,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4474 u106 106),Z7427,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1736,Z5398,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5829 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3543,Z6884,Z3543,Z3543⟩⟩,⟨⟨(R Z969 u87 87),Z4600,(R Z7656 u46 46),(R Z969 u87 87)⟩,⟨Z1954,Z5494,Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6126,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,Z6990,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7031 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z4649,(R Z7719 u46 46),(R u68 Z1015 68)⟩,⟨Z1990,(R Z5532 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z6214,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,Z4162,(R Z7163 u46 46),Z251⟩,⟨(R u121 Z1277 121),Z5113,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5676,Z2151,Z2151⟩,⟨(R u57 Z2950 57),(R Z6517 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z523,Z4354,(R Z7316 u46 46),Z523⟩,⟨(R u94 Z1481 94),Z5333,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5768 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3319,Z6772,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z722 15),(R Z4513 u106 106),(R Z7470 u46 46),(R u15 Z722 15)⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨Z2633,Z5866,Z2633,Z2633⟩,⟨Z3594,Z6915,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3831,Z7061,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),Z4685,Z7810,(R Z1100 u30 30)⟩,⟨Z2024,(R Z5549 u106 106),Z2024,Z2024⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6274,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4256,Z7193,(R u4 Z340 4)⟩,⟨(R u94 Z1325 94),(R Z5148 u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2214,Z5695,Z2214,Z2214⟩,⟨(R u57 Z3003 57),(R Z6638 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4382 u106 106),Z7365,(R u4 Z564 4)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z5365 u109 109),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u127 Z2444 127),(R Z5791 u109 109),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3378,Z6793,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),Z4545,Z7501,(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z5460,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R Z6014 u46 46),Z2690,Z2690⟩,⟨Z3671,Z6941,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,Z7087,(R u68 Z161 68)⟩,⟨(R u23 Z1137 23),Z5074,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2055,Z5568,Z2055,Z2055⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z4286,Z7235,(R u68 Z377 68)⟩,⟨Z1373,(R Z5168 u109 109),Z1373,Z1373⟩,⟨Z2243,Z5722,Z2243,Z2243⟩,⟨Z3094,Z6718,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z614 15),Z4404,(R Z7393 u46 46),(R u15 Z614 15)⟩,⟨(R u1 Z1663 1),Z5384,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z5812,Z2485,Z2485⟩,⟨Z3505,(R Z6852 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z914,(R Z4577 u106 106),Z7583,Z914⟩,⟨(R u117 Z1913 117),Z5479,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2716,Z6082,Z2716,Z2716⟩,⟨Z3708,Z6973,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4130,Z7116,(R u65 Z202 65)⟩,⟨Z1224,Z5095,Z1224,Z1224⟩,⟨Z2078,Z5657,Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R Z6434 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4325,Z7285,Z436⟩,⟨(R u96 Z1425 96),Z5315,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2289 u106 106),Z5747,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3257 127),Z6741,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z706 15),Z4480,Z7432,(R u15 Z706 15)⟩,⟨(R Z1762 u106 106),Z5403,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5835 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,Z6889,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z978 4),Z4606,(R Z7663 u46 46),(R u4 Z978 4)⟩,⟨Z1964,Z5499,Z1964,Z1964⟩,⟨(R u117 Z2742 117),Z6146,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,Z7004,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,Z7010,(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z4622 u109 109),Z7671,(R u4 Z987 4)⟩,⟨Z1971,Z5506,Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z6162,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4141,Z7145,(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),Z5100,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R (R Z5664 u106 106) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4334,Z7294,(R u14 Z459 14)⟩,⟨(R u96 Z1438 96),Z5320,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u106 106),(R Z5755 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6746,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u15 Z711 15),Z4489,Z7455,(R u15 Z711 15)⟩,⟨Z1776,Z5410,Z1776,Z1776⟩,⟨Z2583,Z5844,Z2583,Z2583⟩,⟨Z3574,Z6898,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7042,(R u65 Z32 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z4658,Z7782,(R u53 (R u23 Z1036 23) 53)⟩,⟨Z2003,Z5537,Z2003,Z2003⟩,⟨(R u117 Z2783 117),Z6226,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4172,Z7175,(R Z279 u78 78)⟩,⟨Z1291,Z5131,Z1291,Z1291⟩,⟨(R Z2161 u46 46),(R Z5682 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2955 57),Z6578,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4362,Z7334,(R Z544 u79 79)⟩,⟨(R u94 Z1533 94),Z5338,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u15 Z2405 15),(R Z5774 u106 106),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3339,Z6777,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z728 15),(R Z4522 u109 109),Z7476,(R u15 Z728 15)⟩,⟨(R u4 Z1825 4),Z5445,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u123 123),Z5965,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3633,Z6923,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,Z7066,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u94 Z1110 94),Z4697,Z7830,(R u94 Z1110 94)⟩,⟨Z2029,Z5555,Z2029,Z2029⟩,⟨(R u127 (R u117 Z2834 117) 127),Z6294,(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,Z7200,(R u4 Z351 4)⟩,⟨Z1341,(R Z5153 u106 106),Z1341,Z1341⟩,⟨Z2222,(R Z5710 u106 106),Z2222,Z2222⟩,⟨(R u64 Z3057 64),Z6662,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4389 u109 109),(R Z7379 u46 46),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5370,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2461,Z5797,Z2461,Z2461⟩,⟨Z3430,(R Z6814 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4557 u106 106) u109 109),(R Z7553 u46 46),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R Z5466 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,Z6038,Z2699,Z2699⟩,⟨Z3682,Z6950,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3890,Z7095,(R u68 Z166 68)⟩,⟨(R u23 Z1152 23),(R Z5080 u109 109),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2062,Z5574,Z2062,Z2062⟩,⟨Z2904,Z6370,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R Z7244 u46 46),(R u1 Z398 1)⟩,⟨(R Z1390 u123 123),Z5176,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2258,(R Z5729 u109 109),Z2258,Z2258⟩,⟨(R Z3102 u123 123),Z6726,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4410,(R Z7407 u46 46),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R Z5390 u109 109),Z1706,Z1706⟩,⟨Z2495,(R Z5820 u109 109),Z2495,Z2495⟩,⟨Z3533,(R Z6870 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u23 Z935 23),(R Z4583 u106 106),Z7600,(R u23 Z935 23)⟩,⟨Z1943,(R Z5485 u109 109),Z1943,Z1943⟩,⟨(R u53 Z2725 53),Z6105,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,(R Z6978 u46 46),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7017,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4630 u109 109),Z7685,(R u68 Z1002 68)⟩,⟨Z1975,(R Z5524 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2755 53),Z6182,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R Z4149 u106 106),Z7150,Z225⟩,⟨(R u57 Z1248 57),Z5106,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),(R Z5668 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z6478 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4342,Z7300,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1469 u30 30),Z5324,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5759 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u64 Z3281 64),Z6759,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4497,Z7459,(R u15 Z715 15)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨Z2607,Z5850,Z2607,Z2607⟩,⟨Z3583,Z6905,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R Z7049 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4674,(R Z7792 u46 46),(R u117 Z1067 117)⟩,⟨Z2010,(R Z5542 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2787 117),Z6246,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4178,Z7183,(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1310 u30 30),(R Z5138 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2195,Z5687,Z2195,Z2195⟩,⟨(R u121 Z2976 121),Z6610,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4374,Z7341,(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5355 u109 109),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2412,(R Z5779 u106 106),Z2412,Z2412⟩,⟨Z3353,Z6784,Z3353,Z3353⟩⟩,⟨⟨Z758,Z4533,Z7481,Z758⟩,⟨(R u4 Z1833 4),Z5450,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z5978,Z2666,Z2666⟩,⟨Z3641,Z6929,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z7073,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1119 94),Z4704,(R Z7838 u46 46),(R u94 Z1119 94)⟩,⟨Z2035,(R Z5560 u109 109),Z2035,Z2035⟩,⟨(R u127 (R u117 Z2846 117) 127),Z6314,(R u127 (R u117 Z2846 117) 127),(R u127 (R u117 Z2846 117) 127)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4273 u106 106),Z7221,(R u68 Z361 68)⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2233,(R Z5714 u106 106),Z2233,Z2233⟩,⟨(R u64 Z3064 64),Z6678,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4394,(R Z7384 u46 46),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),(R Z5375 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,Z5803,Z2472,Z2472⟩,⟨Z3456,Z6823,Z3456,Z3456⟩⟩,⟨⟨Z869,(R Z4564 u106 106),Z7564,Z869⟩,⟨(R u53 Z1874 53),(R Z5470 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,Z6054,Z2706,Z2706⟩,⟨Z3689,Z6962,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3926,(R Z7103 u46 46),(R u68 Z170 68)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨Z2068,Z5579,Z2068,Z2068⟩,⟨(R Z2910 u128 128),Z6394,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4302,(R Z7261 u46 46),(R u65 Z421 65)⟩,⟨Z1394,Z5181,Z1394,Z1394⟩,⟨Z2268,Z5736,Z2268,Z2268⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6733,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4416,(R Z7419 u46 46),(R u14 Z654 14)⟩,⟨Z1729,(R Z5394 u109 109),Z1729,Z1729⟩,⟨(R Z2505 u128 128),(R Z5825 u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3539,(R Z6878 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R Z966 u87 87),Z4594,(R Z7639 u46 46),(R Z966 u87 87)⟩,⟨(R Z1949 u46 46),Z5490,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z6118,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3722,Z6985,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,Z7025,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z4638 u109 109),Z7713,(R u68 Z1010 68)⟩,⟨Z1982,Z5528,Z1982,Z1982⟩,⟨(R u53 Z2759 53),Z6202,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4157 u109 109),(R Z7159 u46 46),(R u14 Z242 14)⟩,⟨(R u121 Z1270 121),Z5110,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5673,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2947 57),Z6502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4349,Z7304,(R u15 Z506 15)⟩,⟨Z1473,(R Z5330 u106 106),Z1473,Z1473⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5764 u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z6767,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4505,Z7466,(R u15 Z719 15)⟩,⟨Z1808,Z5424,Z1808,Z1808⟩,⟨Z2611,Z5860,Z2611,Z2611⟩,⟨Z3589,Z6912,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,Z7056,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),Z4679,(R Z7804 u46 46),(R Z1097 u30 30)⟩,⟨Z2018,(R Z5546 u106 106),Z2018,Z2018⟩,⟨Z2806,Z6266,Z2806,Z2806⟩⟩,⟨⟨Z334,Z4184,Z7189,Z334⟩,⟨(R Z1314 u30 30),Z5144,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2210,Z5691,Z2210,Z2210⟩,⟨(R Z2998 u106 106),Z6623,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z560 4),Z4378,(R Z7349 u46 46),(R u4 Z560 4)⟩,⟨(R u23 Z1564 23),Z5359,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2432,(R Z5784 u106 106),Z2432,Z2432⟩,⟨Z3370,(R Z6789 u46 46),Z3370,Z3370⟩⟩,⟨⟨(R u96 Z803 96),Z4540,Z7492,(R u96 Z803 96)⟩,⟨(R u4 Z1838 4),Z5455,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z6002,Z2671,Z2671⟩,⟨Z3647,Z6937,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,Z7079,(R u4 Z158 4)⟩,⟨(R u23 Z1130 23),Z4721,Z7846,(R u23 Z1130 23)⟩,⟨Z2044,(R Z5564 u109 109),Z2044,Z2044⟩,⟨(R u64 Z2874 64),Z6330,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4281 u109 109),Z7232,(R u68 Z371 68)⟩,⟨Z1364,Z5163,Z1364,Z1364⟩,⟨(R Z2240 u123 123),Z5719,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3072,Z6713,Z3072,Z3072⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4398,Z7389,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5379 u106 106),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2481,Z5808,Z2481,Z2481⟩,⟨Z3467,(R Z6835 u46 46),Z3467,Z3467⟩⟩,⟨⟨Z908,(R Z4570 u106 106),(R Z7574 u46 46),Z908⟩,⟨(R u117 Z1903 117),Z5476,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2713,Z6077,Z2713,Z2713⟩,⟨Z3694,(R Z6967 u46 46),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4125,Z7112,(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),(R Z5092 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2073,(R Z5653 u106 106),Z2073,Z2073⟩,⟨(R u57 Z2917 57),Z6418,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4314,(R Z7279 u46 46),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),Z5187,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z5743,Z2278,Z2278⟩,⟨(R u94 Z3203 94),Z6737,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4475 u106 106),Z7428,(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1744,Z5399,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5830 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3548,Z6885,Z3548,Z3548⟩⟩,⟨⟨Z970,Z4601,Z7658,Z970⟩,⟨Z1959,Z5495,Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6133,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,Z7001,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7032 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4650,(R Z7723 u46 46),(R u68 Z1016 68)⟩,⟨Z1995,Z5533,Z1995,Z1995⟩,⟨(R u53 Z2763 53),(R Z6217 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,Z4165,Z7165,Z264⟩,⟨(R u121 Z1279 121),Z5127,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),Z5677,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2951 57),(R Z6518 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z535,Z4355,Z7317,Z535⟩,⟨(R Z1499 u125 125),Z5334,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5769 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3331,Z6773,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z723 15),(R Z4514 u106 106),Z7471,(R u15 Z723 15)⟩,⟨Z1816,Z5428,Z1816,Z1816⟩,⟨Z2634,Z5869,Z2634,Z2634⟩,⟨Z3595,Z6917,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7062,Z88⟩,⟨(R Z1101 u30 30),Z4686,Z7815,(R Z1101 u30 30)⟩,⟨Z2025,(R Z5551 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2818 53),(R Z6277 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4257,Z7196,(R u4 Z341 4)⟩,⟨(R u94 Z1326 94),(R (R Z5149 u106 106) u109 109),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2215,Z5698,Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z6642,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4384 u106 106),(R Z7366 u46 46),(R u4 Z566 4)⟩,⟨(R u96 Z1580 96),Z5366,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5792 u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3393,(R Z6802 u46 46),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z840 65),Z4546,(R Z7508 u46 46),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z5461,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z6018,Z2693,Z2693⟩,⟨Z3674,(R Z6942 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,Z7088,(R u68 Z162 68)⟩,⟨(R u23 Z1140 23),Z5076,(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z2056,Z5569,Z2056,Z2056⟩,⟨(R u64 Z2879 64),Z6351,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4288,Z7236,(R u68 Z378 68)⟩,⟨Z1375,(R Z5169 u109 109),Z1375,Z1375⟩,⟨Z2245,Z5723,Z2245,Z2245⟩,⟨Z3098,Z6719,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z615 15),Z4405,Z7395,(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),Z5385,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z5814,Z2487,Z2487⟩,⟨Z3527,Z6857,Z3527,Z3527⟩⟩,⟨⟨Z915,(R Z4578 u106 106),(R Z7584 u46 46),Z915⟩,⟨Z1924,(R Z5481 u109 109),Z1924,Z1924⟩,⟨Z2717,(R Z6086 u46 46),Z2717,Z2717⟩,⟨Z3710,Z6974,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4132,(R Z7124 u46 46),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),Z5096,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2079,Z5658,Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z6442,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4326,(R Z7287 u46 46),Z440⟩,⟨(R u96 Z1426 96),Z5316,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2290 u106 106),Z5748,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6742,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4481 u109 109),Z7435,(R u15 Z707 15)⟩,⟨(R Z1763 u106 106),Z5404,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z5838,Z2560,Z2560⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z980 4),Z4609,Z7664,(R u4 Z980 4)⟩,⟨Z1965,Z5500,Z1965,Z1965⟩,⟨(R u117 Z2744 117),Z6150,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R Z7005 u46 46),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7013,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4625 u109 109),(R Z7674 u46 46),(R u4 Z989 4)⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨(R (R u117 Z2752 117) u125 125),Z6170,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z4142,Z7146,(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5103,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z6469,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4337 u109 109),Z7295,(R Z487 u78 78)⟩,⟨(R u96 Z1439 96),Z5321,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2316 u46 46),(R Z5756 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u64 Z3275 64),Z6748,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4490,Z7456,(R u15 Z712 15)⟩,⟨Z1779,Z5412,Z1779,Z1779⟩,⟨Z2585,Z5845,Z2585,Z2585⟩,⟨Z3575,Z6899,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7044,(R u65 Z33 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4665,Z7785,(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2005,Z5538,Z2005,Z2005⟩,⟨(R u117 Z2784 117),Z6234,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4173,Z7176,(R Z280 u78 78)⟩,⟨Z1296,Z5133,Z1296,Z1296⟩,⟨(R Z2162 u46 46),(R Z5683 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2956 57),(R Z6585 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4363,Z7337,(R Z545 u79 79)⟩,⟨(R u94 Z1535 94),Z5352,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2406,(R Z5775 u106 106),Z2406,Z2406⟩,⟨Z3341,Z6780,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z729 15),Z4526,Z7477,(R u15 Z729 15)⟩,⟨(R u4 Z1827 4),(R Z5446 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u123 123),Z5966,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3635,Z6926,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,Z7069,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1113 94),Z4698,(R Z7833 u46 46),(R u94 Z1113 94)⟩,⟨Z2030,Z5556,Z2030,Z2030⟩,⟨(R u117 Z2835 117),Z6298,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4269,Z7202,(R u4 Z352 4)⟩,⟨Z1343,(R Z5154 u106 106),Z1343,Z1343⟩,⟨Z2224,(R Z5711 u106 106),Z2224,Z2224⟩,⟨(R u64 Z3058 64),Z6666,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4390 u109 109),Z7380,(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5371,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u64 Z2462 64),Z5798,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3451,Z6816,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4558 u106 106) u109 109),Z7555,(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R Z5467 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,Z6042,Z2700,Z2700⟩,⟨Z3683,Z6953,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3891,Z7098,(R u68 Z167 68)⟩,⟨(R u23 Z1153 23),Z5081,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2064,Z5575,Z2064,Z2064⟩,⟨(R Z2906 u128 128),Z6374,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4297,Z7245,(R u1 Z404 1)⟩,⟨(R Z1391 u123 123),Z5178,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2264,(R Z5730 u109 109),Z2264,Z2264⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6727 u46 46),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4412,Z7411,(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,(R Z5391 u109 109),Z1712,Z1712⟩,⟨Z2498,(R Z5821 u109 109),Z2498,Z2498⟩,⟨Z3534,Z6871,Z3534,Z3534⟩⟩,⟨⟨Z941,(R Z4584 u106 106),(R Z7601 u46 46),Z941⟩,⟨(R Z1945 u46 46),(R Z5486 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),Z6106,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3718,Z6979,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7019,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4633 u109 109),Z7699,(R u68 Z1004 68)⟩,⟨Z1976,Z5525,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z6186,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R Z4150 u106 106),Z7152,Z228⟩,⟨(R u57 Z1250 57),(R Z5107 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2102 57),(R Z5669 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6482,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4344,Z7301,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),Z5325,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,(R (R Z5761 u106 106) u109 109),Z2321,Z2321⟩,⟨(R u64 (R Z3285 u63 63) 64),(R Z6760 u46 46),(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4498,Z7461,(R u15 Z716 15)⟩,⟨Z1789,(R Z5421 u106 106),Z1789,Z1789⟩,⟨Z2608,Z5854,Z2608,Z2608⟩,⟨Z3585,Z6908,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,Z7053,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u87 87),Z4676,Z7797,(R Z1070 u87 87)⟩,⟨Z2011,(R (R Z5543 u106 106) u109 109),Z2011,Z2011⟩,⟨(R u117 Z2788 117),Z6249,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4180,(R Z7184 u46 46),(R Z329 u79 79)⟩,⟨(R Z1311 u30 30),Z5139,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2196,Z5688,Z2196,Z2196⟩,⟨(R u121 Z2977 121),(R Z6614 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4375,Z7344,(R u4 Z554 4)⟩,⟨(R u94 Z1544 94),Z5356,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u15 Z2414 15),(R Z5780 u106 106),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3355,Z6785,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4534,(R Z7483 u46 46),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1834 4),Z5451,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,Z5982,Z2667,Z2667⟩,⟨Z3642,Z6930,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,Z7076,(R u4 Z152 4)⟩,⟨(R u94 Z1120 94),Z4713,Z7840,(R u94 Z1120 94)⟩,⟨Z2036,(R Z5561 u109 109),Z2036,Z2036⟩,⟨Z2859,Z6318,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u106 106),(R Z7223 u46 46),(R u68 Z365 68)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨(R Z2236 u123 123),(R Z5715 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3069 64),Z6682,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4395,Z7385,(R u68 Z590 68)⟩,⟨(R u96 Z1640 96),(R Z5376 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2473 64),Z5804,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3458,(R Z6825 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z873,(R Z4565 u106 106),Z7567,Z873⟩,⟨(R u53 Z1879 53),(R Z5471 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2707,Z6058,Z2707,Z2707⟩,⟨Z3690,Z6964,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3954,Z7107,(R u68 Z171 68)⟩,⟨(R u23 Z1186 23),Z5088,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2070,Z5581,Z2070,Z2070⟩,⟨(R Z2911 u128 128),Z6402,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4305,Z7262,(R u65 Z422 65)⟩,⟨Z1398,Z5183,Z1398,Z1398⟩,⟨Z2273,Z5739,Z2273,Z2273⟩,⟨Z3158,Z6734,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z657 14),Z4470,Z7425,(R u14 Z657 14)⟩,⟨Z1734,(R Z5395 u109 109),Z1734,Z1734⟩,⟨(R Z2506 u128 128),(R Z5826 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3540,(R Z6879 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z967,Z4597,Z7641,Z967⟩,⟨(R Z1950 u46 46),Z5491,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),Z6119,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3724,Z6986,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7027 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4641 u109 109),Z7715,(R u68 Z1012 68)⟩,⟨Z1984,Z5529,Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6206,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4158 u109 109),Z7160,(R u14 Z243 14)⟩,⟨(R u121 Z1274 121),Z5111,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z5674,Z2140,Z2140⟩,⟨(R u57 Z2948 57),Z6506,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4350,Z7305,(R u15 Z512 15)⟩,⟨(R u94 Z1476 94),Z5331,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5765 u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z6768,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4506,Z7468,(R u15 Z720 15)⟩,⟨Z1813,Z5425,Z1813,Z1813⟩,⟨Z2613,Z5863,Z2613,Z2613⟩,⟨Z3591,(R Z6913 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,Z7057,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z4681,Z7805,(R Z1098 u30 30)⟩,⟨Z2021,(R Z5547 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z6270,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4253,Z7190,(R u4 Z335 4)⟩,⟨(R u94 Z1315 94),Z5145,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2212,Z5693,Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z6630,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4380,Z7350,(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),Z5360,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u127 Z2433 127),(R Z5786 u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3373,Z6790,Z3373,Z3373⟩⟩,⟨⟨(R u96 Z804 96),Z4541,Z7493,(R u96 Z804 96)⟩,⟨(R u68 Z1848 68),(R Z5456 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6006,Z2677,Z2677⟩,⟨Z3649,Z6939,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,Z7080,(R u68 Z159 68)⟩,⟨(R u23 Z1134 23),Z4722,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2052,Z5566,Z2052,Z2052⟩,⟨(R u64 Z2876 64),(R Z6334 u46 46),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4282 u109 109),Z7233,(R u68 Z372 68)⟩,⟨Z1367,(R Z5165 u109 109),Z1367,Z1367⟩,⟨(R Z2241 u123 123),Z5720,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3076,Z6715,Z3076,Z3076⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4400,Z7390,(R u15 (R u14 Z603 14) 15)⟩,⟨(R u96 Z1649 96),(R Z5382 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2482,Z5809,Z2482,Z2482⟩,⟨Z3489,Z6848,Z3489,Z3489⟩⟩,⟨⟨Z911,(R Z4573 u106 106),Z7576,Z911⟩,⟨(R u117 Z1907 117),Z5477,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,Z6078,Z2714,Z2714⟩,⟨Z3696,Z6968,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4126,(R Z7114 u46 46),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),Z5093,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2076,Z5654,Z2076,Z2076⟩,⟨(R u57 Z2918 57),Z6422,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,Z7280,(R u65 Z430 65)⟩,⟨(R u96 Z1421 96),Z5190,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2285,Z5744,Z2285,Z2285⟩,⟨(R u94 Z3204 94),Z6739,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4477,(R Z7430 u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1760 u106 106),Z5400,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5832 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z6886,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z973 4),Z4602,Z7660,(R u4 Z973 4)⟩,⟨Z1961,Z5496,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z6138,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,Z7002,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3791,Z7034,(R u65 Z29 65)⟩,⟨Z1023,Z4652,Z7724,Z1023⟩,⟨Z1998,(R Z5534 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2780 117),(R Z6218 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z270,Z4166,(R Z7167 u46 46),Z270⟩,⟨(R u121 Z1280 121),(R Z5128 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2158 u46 46),Z5678,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2952 57),(R Z6519 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4356,Z7323,(R Z540 u79 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5335,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2401,(R Z5770 u106 106),Z2401,Z2401⟩,⟨Z3333,Z6774,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z724 15),(R Z4515 u106 106),Z7472,(R u15 Z724 15)⟩,⟨Z1817,Z5429,Z1817,Z1817⟩,⟨Z2635,Z5954,Z2635,Z2635⟩,⟨Z3596,Z6918,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,Z7063,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1102 u30 30),Z4693,Z7820,(R Z1102 u30 30)⟩,⟨Z2026,Z5552,Z2026,Z2026⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6278 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4258,Z7197,(R u4 Z345 4)⟩,⟨Z1328,(R Z5150 u106 106),Z1328,Z1328⟩,⟨Z2216,Z5699,Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z6646,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4385,Z7367,(R u68 Z574 68)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5367,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2454,(R Z5793 u109 109),Z2454,Z2454⟩,⟨Z3422,Z6804,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4548,(R Z7518 u46 46),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5462,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,Z6022,Z2694,Z2694⟩,⟨Z3675,Z6943,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,Z7090,(R u68 Z163 68)⟩,⟨(R u23 Z1141 23),Z5077,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2058,Z5570,Z2058,Z2058⟩,⟨Z2882,Z6354,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z379 68),Z4289,Z7239,(R u68 Z379 68)⟩,⟨Z1378,Z5172,Z1378,Z1378⟩,⟨Z2248,(R Z5726 u109 109),Z2248,Z2248⟩,⟨(R (R Z3099 u123 123) u128 128),Z6722,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4406,Z7398,(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z5817 u109 109),Z2489,Z2489⟩,⟨Z3528,(R Z6859 u46 46),Z3528,Z3528⟩⟩,⟨⟨Z916,(R Z4579 u106 106),Z7585,Z916⟩,⟨Z1928,(R Z5482 u109 109),Z1928,Z1928⟩,⟨Z2718,Z6090,Z2718,Z2718⟩,⟨Z3712,Z6975,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4133,Z7126,(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),Z5097,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2080,Z5659,Z2080,Z2080⟩,⟨(R u57 Z2927 57),Z6450,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4329 u106 106),(R Z7288 u46 46),(R u14 Z446 14)⟩,⟨(R u96 Z1427 96),(R Z5317 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2291 u106 106),Z5750,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6743,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4482 u109 109),Z7437,(R u15 Z708 15)⟩,⟨(R Z1764 u106 106),Z5405,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z5839,Z2576,Z2576⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z982 4),Z4613,Z7665,(R u4 Z982 4)⟩,⟨Z1966,Z5501,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R Z6153 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,Z7006,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7014,(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z4626 u109 109),Z7675,(R u4 Z990 4)⟩,⟨Z1973,(R Z5522 u106 106),Z1973,Z1973⟩,⟨Z2753,Z6174,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z4145,Z7147,(R u65 Z218 65)⟩,⟨(R u57 Z1244 57),Z5104,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z6470,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4338 u109 109),Z7296,(R (R Z488 u78 78) u106 106)⟩,⟨Z1444,Z5322,Z1444,Z1444⟩,⟨(R Z2318 u46 46),(R Z5757 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u64 Z3276 64),Z6749,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4493,(R Z7457 u46 46),(R u15 Z713 15)⟩,⟨Z1782,Z5413,Z1782,Z1782⟩,⟨Z2598,Z5847,Z2598,Z2598⟩,⟨Z3577,Z6901,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,Z7047,(R u65 Z34 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z4666,Z7789,(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2007,Z5539,Z2007,Z2007⟩,⟨(R u117 Z2785 117),Z6238,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,Z4174,Z7179,Z281⟩,⟨Z1302,Z5134,Z1302,Z1302⟩,⟨Z2189,(R Z5684 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z6602,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z546,Z4364,(R Z7339 u46 46),Z546⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z5353 u106 106),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u15 Z2408 15),(R Z5776 u106 106),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3351,Z6781,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4529,(R Z7479 u46 46),(R u15 Z730 15)⟩,⟨(R u4 Z1828 4),Z5447,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2663 u123 123),Z5970,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3637,Z6927,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7070,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z4701,Z7835,Z1114⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R u127 (R u117 Z2843 117) 127),Z6302,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,Z7215,(R u4 Z353 4)⟩,⟨Z1346,(R Z5157 u109 109),Z1346,Z1346⟩,⟨Z2226,(R Z5712 u106 106),Z2226,Z2226⟩,⟨(R u64 Z3059 64),(R Z6673 u46 46),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4392 u109 109),Z7381,(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5373 u106 106),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u64 Z2464 64),Z5799,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3454,Z6820,Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4561 u106 106),(R Z7557 u46 46),Z859⟩,⟨(R u68 Z1864 68),(R Z5468 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,Z6046,Z2701,Z2701⟩,⟨Z3684,Z6956,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3892,Z7099,(R u68 Z168 68)⟩,⟨(R u23 Z1154 23),Z5083,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2066,Z5577,Z2066,Z2066⟩,⟨(R Z2907 u128 128),Z6382,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4298,Z7259,(R u65 Z415 65)⟩,⟨(R Z1392 u123 123),Z5179,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2266,Z5734,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6728,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4413,Z7412,(R (R Z651 u79 79) u109 109)⟩,⟨Z1718,(R Z5392 u109 109),Z1718,Z1718⟩,⟨(R Z2503 u128 128),(R Z5823 u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3536,Z6872,Z3536,Z3536⟩⟩,⟨⟨Z952,(R Z4589 u109 109),Z7610,Z952⟩,⟨(R Z1946 u46 46),Z5488,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),Z6110,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,Z6980,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7020,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4634 u109 109),(R Z7701 u46 46),(R u68 Z1006 68)⟩,⟨Z1977,Z5526,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z6190,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z236 14),(R Z4151 u106 106),(R Z7154 u46 46),(R u14 Z236 14)⟩,⟨(R u121 Z1265 121),Z5108,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z5670 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z6486,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨Z493,Z4345,Z7302,Z493⟩,⟨(R Z1471 u30 30),Z5328,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2388,(R (R Z5762 u106 106) u109 109),Z2388,Z2388⟩,⟨(R u64 (R (R Z3286 u32 32) u63 63) 64),Z6764,(R u64 (R (R Z3286 u32 32) u63 63) 64),(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4501,Z7462,(R u15 Z717 15)⟩,⟨Z1797,Z5422,Z1797,Z1797⟩,⟨Z2609,Z5857,Z2609,Z2609⟩,⟨Z3586,Z6910,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,Z7054,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4677,Z7800,Z1076⟩,⟨Z2012,(R Z5544 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2789 117),Z6250,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4181,Z7185,(R (R Z332 u79 79) u87 87)⟩,⟨Z1312,(R Z5140 u109 109),Z1312,Z1312⟩,⟨Z2198,Z5689,Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z6618,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4376,Z7347,(R u4 Z555 4)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5357,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u15 Z2416 15),(R Z5781 u106 106),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3357,Z6787,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),Z4537,(R Z7484 u46 46),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),Z5452,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,Z5986,Z2668,Z2668⟩,⟨Z3644,Z6933,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,Z7077,(R u4 Z153 4)⟩,⟨(R u94 Z1122 94),Z4714,(R Z7843 u46 46),(R u94 Z1122 94)⟩,⟨Z2038,(R Z5562 u109 109),Z2038,Z2038⟩,⟨Z2865,Z6322,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z366 68),Z4277,Z7224,(R u68 Z366 68)⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨(R Z2238 u123 123),(R Z5717 u109 109),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 Z3070 64),(R Z6690 u46 46),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,Z7386,(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5377 u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u64 Z2474 64),Z5805,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3462,Z6826,Z3462,Z3462⟩⟩,⟨⟨Z882,(R Z4566 u106 106),Z7571,Z882⟩,⟨(R u53 Z1885 53),(R Z5473 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,Z6070,Z2709,Z2709⟩,⟨Z3691,Z6965,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3966,Z7109,(R u68 Z172 68)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨Z2071,Z5582,Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z6406,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,Z7272,(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),Z5184,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,Z5740,Z2274,Z2274⟩,⟨(R (R Z3183 u30 30) u46 46),Z6735,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4473 u106 106),Z7426,(R u14 Z663 14)⟩,⟨Z1735,Z5397,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5828 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3542,Z6881,Z3542,Z3542⟩⟩,⟨⟨(R Z968 u87 87),Z4598,Z7654,(R Z968 u87 87)⟩,⟨Z1952,Z5492,Z1952,Z1952⟩,⟨(R u53 Z2736 53),Z6122,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,Z6989,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,Z7028,(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4642 u109 109),Z7716,(R u68 Z1013 68)⟩,⟨Z1986,Z5530,Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z6210,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4161,Z7161,(R u14 Z248 14)⟩,⟨(R u121 Z1276 121),Z5112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z5675,Z2145,Z2145⟩,⟨(R u57 Z2949 57),Z6514,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z517,Z4353,Z7309,Z517⟩,⟨(R u94 Z1479 94),(R Z5332 u109 109),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5766 u106 106) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3317,Z6770,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z721 15),Z4508,Z7469,(R u15 Z721 15)⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨Z2623,Z5864,Z2623,Z2623⟩,⟨Z3593,Z6914,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,Z7059,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,Z4682,Z7806,Z1099⟩,⟨Z2023,(R Z5548 u106 106),Z2023,Z2023⟩,⟨(R u53 Z2809 53),Z6273,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4254,Z7191,(R u4 Z339 4)⟩,⟨(R u94 Z1319 94),Z5146,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2213,Z5694,Z2213,Z2213⟩,⟨(R u57 Z3002 57),Z6634,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4381 u106 106),Z7364,(R u4 Z563 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z5363 u106 106),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u127 Z2435 127),(R Z5789 u109 109),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3375,Z6791,Z3375,Z3375⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4542,Z7499,(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z5458,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6010,Z2679,Z2679⟩,⟨Z3651,Z6940,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,Z7082,(R u68 Z160 68)⟩,⟨(R u23 Z1135 23),Z5073,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2053,Z5567,Z2053,Z2053⟩,⟨(R u64 Z2877 64),Z6342,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4285,(R Z7234 u46 46),(R u68 Z373 68)⟩,⟨Z1370,(R Z5166 u109 109),Z1370,Z1370⟩,⟨Z2242,Z5721,Z2242,Z2242⟩,⟨Z3092,Z6716,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z609 14),Z4402,(R Z7392 u46 46),(R u14 Z609 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5383,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2484,Z5811,Z2484,Z2484⟩,⟨Z3495,Z6850,Z3495,Z3495⟩⟩,⟨⟨Z913,(R Z4574 u106 106),Z7582,Z913⟩,⟨(R u117 Z1909 117),Z5478,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,Z6079,Z2715,Z2715⟩,⟨Z3707,Z6969,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z199,Z4128,Z7115,Z199⟩,⟨(R u96 Z1223 96),(R Z5094 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2077,Z5656,Z2077,Z2077⟩,⟨(R u57 Z2920 57),Z6430,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,Z7281,(R u65 Z431 65)⟩,⟨Z1424,Z5313,Z1424,Z1424⟩,⟨Z2287,Z5745,Z2287,Z2287⟩,⟨(R (R Z3205 u125 125) u128 128),Z6740,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4478,Z7431,(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1761,Z5401,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5833 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z6888,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z976 4),Z4605,Z7661,(R u4 Z976 4)⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨(R u117 Z2741 117),Z6142,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,Z7003,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3792,Z7037,(R u65 Z30 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4653,(R Z7728 u46 46),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2001,Z5535,Z2001,Z2001⟩,⟨(R u117 Z2781 117),Z6221,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4169,(R Z7168 u46 46),(R Z275 u78 78)⟩,⟨Z1282,Z5129,Z1282,Z1282⟩,⟨(R Z2159 u46 46),(R Z5680 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2953 57),Z6526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4358,(R Z7328 u46 46),(R Z541 u79 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5336,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2402,(R Z5771 u106 106),Z2402,Z2402⟩,⟨Z3335,(R Z6775 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z725 15),Z4518,Z7474,(R u15 Z725 15)⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,⟨Z2639,Z5958,Z2639,Z2639⟩,⟨Z3613,Z6919,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R Z7064 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z4694,Z7821,Z1105⟩,⟨Z2027,Z5553,Z2027,Z2027⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6282,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4260,(R Z7198 u46 46),(R u4 Z346 4)⟩,⟨(R u94 Z1331 94),(R Z5151 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2219,(R Z5708 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3015 57),Z6654,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4386,Z7368,(R u68 Z577 68)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5368,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2459,(R Z5794 u109 109),Z2459,Z2459⟩,⟨Z3424,Z6806,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4553 u106 106),Z7540,(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R Z5464 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,Z6030,Z2697,Z2697⟩,⟨Z3677,Z6944,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R Z7091 u46 46),(R u68 Z164 68)⟩,⟨(R u23 Z1146 23),(R Z5078 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2059,Z5572,Z2059,Z2059⟩,⟨Z2891,Z6358,Z2891,Z2891⟩⟩,⟨⟨Z384,Z4290,Z7241,Z384⟩,⟨Z1379,Z5174,Z1379,Z1379⟩,⟨Z2253,(R Z5727 u109 109),Z2253,Z2253⟩,⟨(R (R Z3100 u123 123) u128 128),Z6724,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4408,Z7399,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1694 65),Z5387,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R Z5818 u109 109),Z2491,Z2491⟩,⟨Z3530,Z6861,Z3530,Z3530⟩⟩,⟨⟨Z917,(R Z4581 u106 106),Z7586,Z917⟩,⟨Z1931,(R Z5483 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2722 53),Z6094,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4134,Z7139,(R u65 Z208 65)⟩,⟨(R Z1231 u87 87),Z5098,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2081,Z5660,Z2081,Z2081⟩,⟨(R u57 Z2928 57),Z6457,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4330 u106 106),Z7290,(R u14 Z452 14)⟩,⟨(R u96 Z1433 96),Z5318,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2292 u106 106),(R (R Z5753 u106 106) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z6744 u46 46),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4485,Z7438,(R u15 Z709 15)⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨Z2581,Z5840,Z2581,Z2581⟩,⟨Z3569,Z6896,Z3569,Z3569⟩⟩,⟨⟨(R u4 Z984 4),Z4614,Z7667,(R u4 Z984 4)⟩,⟨Z1968,Z5503,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z6154 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,Z7007,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37585 ok37585)
