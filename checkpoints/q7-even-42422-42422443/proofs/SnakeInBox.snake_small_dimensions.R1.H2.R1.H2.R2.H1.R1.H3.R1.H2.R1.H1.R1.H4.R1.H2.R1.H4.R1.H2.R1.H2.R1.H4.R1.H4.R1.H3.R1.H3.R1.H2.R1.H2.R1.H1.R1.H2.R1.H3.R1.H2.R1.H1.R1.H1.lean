import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s38319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457315) (lf 7010591491709087449108) (lf 90117)) (node (lf 12819095703) (lf 1144026464464650316) (lf 972885277557784644) (lf 12819095703)) (node (lf 1646665) (lf 1035941170838618164) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 124807187447830) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253509) (lf 3375445) (lf 846773497304055834) (lf 1253509)) (node (lf 12416524453) (lf 1135039056553410672) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 8265069188806141919290) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 1022435873809694758) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 3473789) (lf 140748226428960) (lf 11879587985)) (node (lf 34638441930791) (lf 119857371365460) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1144027563506171982) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023655) (lf 124807857963078) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 16107217008) (lf 8560145030894435418160) (lf 50031738707987)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 9372081016405773746266) (lf 15101272225) (lf 15101272225)) (node (lf 141304358887615) (lf 140752253452300) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335429) (lf 3424565) (lf 1153040261795479572) (lf 1335429)) (node (lf 2886000675) (lf 125353386082388) (lf 1044953867785797712) (lf 2886000675)) (node (lf 15638143177) (lf 1144034160575987764) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1022424877887946778) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3473755) (lf 990910675612794906) (lf 9597722763)) (node (lf 11879669901) (lf 16912728188) (lf 11879669901) (lf 11879669901)) (node (lf 6107603027) (lf 8855419042361449857082) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 140749300326448) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1294471) (lf 103365099520036) (lf 14161240211)) (node (lf 135802102669479) (lf 1080987066475348064) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 9371954909019137376334) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985305) (lf 127558584336488) (lf 17248985305) (lf 17248985305))) (node (node (lf 102815008776339) (lf 126450682724357) (lf 120958897029176) (lf 102815008776339)) (node (lf 175926021652512) (lf 16912449620) (lf 175926021652512) (lf 175926021652512)) (node (lf 1876069) (lf 1022395190134030348) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3522875) (lf 6789194535126662774806) (lf 303109)) (node (lf 11342749859) (lf 1144031962157006934) (lf 11342749859) (lf 11342749859)) (node (lf 14698504331) (lf 918834385179476022) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 1130507970812559392) (lf 1663147) (lf 1663147))) (node (node (lf 13758505101) (lf 3457383) (lf 846773497706709024) (lf 13758505101)) (node (lf 1062946280492531852) (lf 1008906382693105718) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12544308436063486623764) (lf 9371873843126332932172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 124807321976894) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 138549069316101) (lf 8560081975002093977638) (lf 118209782161559)) (node (lf 3825655849) (lf 14630469684) (lf 3825655849) (lf 3825655849)) (node (lf 15101288607) (lf 1135030259721961556) (lf 15101288607) (lf 15101288607)) (node (lf 1024123) (lf 846759202713157644) (lf 1024123) (lf 1024123))) (node (node (lf 14832378005) (lf 1080963975187660854) (lf 891817192441036862) (lf 14832378005)) (node (lf 55531042086981) (lf 131956428636256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 140752723214348) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 120955809169422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335879) (lf 3260743) (lf 1153030366324899862) (lf 335879)) (node (lf 1384489) (lf 1144037459715145824) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 9298167919530025418806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2072813) (lf 1022424878559035428) (lf 2072813) (lf 2072813))) (node (node (lf 1187857) (lf 3482023) (lf 972880884343177248) (lf 1187857)) (node (lf 3959873587) (lf 112160789921868) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 8412724216084984234060) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 17181409403) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 13825531982) (lf 1153049059096592422) (lf 5972893717)) (node (lf 103916399648939) (lf 12482936890) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114456223) (lf 9371972927815693402198) (lf 17114456223) (lf 17114456223)) (node (lf 141304224719037) (lf 7010591487311040937996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282395) (lf 1135009369739460666) (lf 1044953873423073368) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 1080963973643681844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 103364025933844) (lf 1908841) (lf 1908841)) (node (lf 3162391) (lf 6789122476433113088020) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 103364025778196) (lf 155655)) (node (lf 6509830169) (lf 981897977524863054) (lf 8560262135479863541828) (lf 6509830169)) (node (lf 7047028807) (lf 117653516222516) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 1022435872735952918) (lf 16175145161) (lf 16175145161))) (node (node (lf 1384593) (lf 3359063) (lf 855787293628678170) (lf 1384593)) (node (lf 15637881001) (lf 1294388) (lf 15637881001) (lf 15637881001)) (node (lf 53331750395977) (lf 9371873833230728282170) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992432) (lf 140754334040102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 3383707) (lf 1153049058693939232) (lf 1812111379)) (node (lf 34638307581975) (lf 138549069316180) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 9298122896727891165262) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 140752723689542) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270064576834265106) (lf 17046741118) (lf 7969885249331675054128) (lf 1270064576834265106)) (node (lf 140200551833759) (lf 123159127523406) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345474209) (lf 9298194964217533874272) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106302) (lf 6124994650483552600078) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335431) (lf 3424567) (lf 6493974572352735019030) (lf 1335431)) (node (lf 12013838499) (lf 138547525812308) (lf 140753058463824) (lf 12013838499)) (node (lf 6107537483) (lf 1135030259721961524) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 124809334964250) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3375457) (lf 6493992592248802672672) (lf 13624270987)) (node (lf 12685025445) (lf 10603888692) (lf 12685025445) (lf 12685025445)) (node (lf 14698602707) (lf 8855446063959214129210) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 103366441852984) (lf 958563) (lf 958563))) (node (node (lf 46732801155093) (lf 112160790339660) (lf 990896382632509476) (lf 46732801155093)) (node (lf 100617327796375) (lf 1144039660281905252) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443449529) (lf 5903597691702104670220) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805797013) (lf 138546787024903) (lf 8560145035292481929272) (lf 10805797013)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326211) (lf 1153018271159943182) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3522881) (lf 846777895082197014) (lf 1351813)) (node (lf 1368103) (lf 1035947767908483077) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7896134305132256542774) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 1022435873407041568) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593089371192508422) (lf 3260777) (lf 990888685782564896) (lf 9961593089371192508422)) (node (lf 1450033) (lf 1135007172259708982) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 1080976068271833164) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 108864268427334) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 425989) (lf 8560118003799113007142) (lf 6715326495144419672198)) (node (lf 12416639145) (lf 17046683700) (lf 12416639145) (lf 12416639145)) (node (lf 17114603727) (lf 1135033558256894036) (lf 17114603727) (lf 17114603727)) (node (lf 2072827) (lf 846764700271378444) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 918836583665713157) (lf 1044939579771912254) (lf 12684796045)) (node (lf 97926681115943860034904068) (lf 138553766936676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 103363623280654) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 140752253468686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3440973) (lf 990910675344359446) (lf 335889)) (node (lf 7046766631) (lf 1135032459483644004) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 124809335046180) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 3424627) (lf 855771895499833376) (lf 5435957263)) (node (lf 12550824099) (lf 1035940075085283404) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9371954907919625748556) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 138001460625470) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 14362386518) (lf 8560118009296671146032) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465285836958) (lf 9372081014206750490710) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 9445872513900345131196) (lf 103363488907276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805829783) (lf 112159246417996) (lf 140753059151976) (lf 10805829783)) (node (lf 118210990497987) (lf 1135009369000722484) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227529) (lf 1022424877485293588) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326231) (lf 7969714097152671875092) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 140750106034196) (lf 286731)) (node (lf 10805829777) (lf 1080977169192976462) (lf 120959567265862) (lf 10805829777)) (node (lf 5973352521) (lf 138546787287092) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 140754333909014) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3211609) (lf 1044938477978583066) (lf 1646761)) (node (lf 1342104577679573002) (lf 13825720398) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62128917192777) (lf 1135009369000935482) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 103365905178672) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 3506559) (lf 846773497975144484) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1080981568917209174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 8486484171881704013902) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 127558583386192) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579275) (lf 113258757996596) (lf 140749300170800) (lf 10671579275)) (node (lf 139650796044446) (lf 138552290541646) (lf 139650796044446) (lf 139650796044446)) (node (lf 827491) (lf 9372081019704308629600) (lf 827491) (lf 827491)) (node (lf 17249067233) (lf 846761401870663694) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7969714098252183502870) (lf 1597579)) (node (lf 1351717) (lf 139647037456468) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 1144039658134208564) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3514795) (lf 738678305187987488) (lf 1155085)) (node (lf 15906349233) (lf 138549069316148) (lf 15906349233) (lf 15906349233)) (node (lf 14698569875) (lf 9371972912422530613306) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 1022424879901212728) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 119857371365381) (lf 120957285564452) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1144046257351671920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 1144031961552699476) (lf 16980353243) (lf 16980353243)) (node (lf 15638143161) (lf 5903624713299868942348) (lf 15638143161) (lf 15638143161))) (node (node (lf 10403094669) (lf 918834388602028086) (lf 1153029269094957112) (lf 10403094669)) (node (lf 13624713411) (lf 123159932829786) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 103363489062924) (lf 134705812644037) (lf 134705812644037)) (node (lf 3383707) (lf 103363623125006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3195205) (lf 103364159995926) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1144034161180262490) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386380) (lf 981884780365381686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 140754333990944) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431691) (lf 3391851) (lf 7010591498306157215776) (lf 113809185431691)) (node (lf 16174686377) (lf 102265185271866) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 9298122895628379537484) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056403) (lf 118759873077336) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551422750854) (lf 12214919222) (lf 140750106181670) (lf 7896026205551422750854)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114554583) (lf 1144052852273938516) (lf 17114554583) (lf 17114554583)) (node (lf 2072701) (lf 1153011673955860492) (lf 2072701) (lf 2072701))) (node (node (lf 846764701211852940) (lf 927843786880041018) (lf 972886383780364358) (lf 846764701211852940)) (node (lf 125907840344261) (lf 139653412798566) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 140752723230734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293455) (lf 6789077440436839301140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3408207) (lf 846764701210902554) (lf 598057)) (node (lf 3825606697) (lf 1080990361923141637) (lf 3825606697) (lf 3825606697)) (node (lf 13893198023) (lf 8265060181606887161914) (lf 13893198023) (lf 13893198023)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 3252619) (lf 1153025968949411872) (lf 3288604689)) (node (lf 29140480991253) (lf 113260301549646) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 9298194953222417596492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 140754334236734) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 14630469639) (lf 891816092124102704) (lf 10805780629)) (node (lf 1548475) (lf 139650460008506) (lf 1548475) (lf 1548475)) (node (lf 53332287299617) (lf 9298167939321234718810) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 990896381021896716) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 1026932874152804428) (lf 120959030394942) (lf 87421577519247)) (node (lf 127007486173379) (lf 1080976068271767604) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960214593576) (lf 124809334915092) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 1153029266679037972) (lf 548899)) (node (lf 1008894837821472912) (lf 117656804573268) (lf 1153040265150922822) (lf 1008894837821472912)) (node (lf 14564270279) (lf 1008926169741606964) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 103364428587034) (lf 1007727) (lf 1007727))) (node (node (lf 1812045835) (lf 3342681) (lf 1153029267081691162) (lf 1812045835)) (node (lf 12550758563) (lf 15033679968) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298454544) (lf 9298122885732774887482) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314353) (lf 124806381568048) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403111059) (lf 131950455947269) (lf 7231952429390097743908) (lf 10403111059)) (node (lf 105015777091751) (lf 1080983767940464730) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388194831515674) (lf 8412724217184495861838) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577798361) (lf 124809335472216) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698111123) (lf 119855827861556) (lf 1153049059767681072) (lf 14698111123)) (node (lf 4228325409) (lf 15033172052) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 9372081023002843512934) (lf 1876195) (lf 1876195)) (node (lf 141304224686305) (lf 7010483402019495477262) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 846767999477399574) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 1035945571099918422) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198019) (lf 7600896327959819272246) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 103364831240224) (lf 1859787) (lf 1859787))) (node (node (lf 1207006482650996740) (lf 3457381) (lf 7010510433512864399392) (lf 1207006482650996740)) (node (lf 15906152589) (lf 927841589400289334) (lf 15906152589) (lf 15906152589)) (node (lf 48933972254741) (lf 8265069198701746569292) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 1044959920468590648) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 123155906617440) (lf 6789194543922755797030) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 13690830900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520908) (lf 1135026961187029076) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1108019664322756792) (lf 666609716033650700) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832328845) (lf 1008906381149601846) (lf 1153040264211398712) (lf 14832328845)) (node (lf 14161633475) (lf 138553095848026) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 124803965648908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 855761999895183374) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3342661) (lf 855766397941694486) (lf 1237127)) (node (lf 819747502366670982) (lf 1080987064931844192) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306960629957) (lf 9298122883533751631926) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 103365099675684) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 1153022670414479392) (lf 7600770206283894702214)) (node (lf 3691421747) (lf 1080966175754420282) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 8486484170782192386124) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 127555966140515) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 13691314252) (lf 1153030367398641702) (lf 3825410071)) (node (lf 11585104751532957843482) (lf 138550679928886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114554527) (lf 9298167937122211463254) (lf 17114554527) (lf 17114554527)) (node (lf 208915598884972) (lf 846773496364531724) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 990895282450497676) (lf 1035930177802911802) (lf 14765490256) (lf 990895282450497676)) (node (lf 1026932878448541828) (lf 918834384642424884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 1022407285298987028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 1153003977911222292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3211601) (lf 1153011674895384602) (lf 1253511)) (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 16040714383) (lf 9371864826031473524794) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 1130507971215212582) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 3375485) (lf 7969885240535582031904) (lf 10805715087)) (node (lf 11363716797751741530132) (lf 1080977170870698062) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348761) (lf 963883575726997582) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 124809335308356) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 15301910628) (lf 1044938479454978096) (lf 14563942553)) (node (lf 1564735) (lf 119860458373196) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 9298194960918998990938) (lf 15101305049) (lf 15101305049)) (node (lf 1720444884832075838) (lf 1153030365653811212) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10671579279) (lf 1035940073541779532) (lf 140752253861950) (lf 10671579279)) (node (lf 8486430125394151096454) (lf 963883575726948404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 1022405086409916438) (lf 16175145191) (lf 16175145191)) (node (lf 3244321) (lf 6789194534027151147028) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 990893083023835156) (lf 155653)) (node (lf 12819095695) (lf 1144026464598868044) (lf 120959433048132) (lf 12819095695)) (node (lf 4899528773) (lf 1080977167783411764) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 1022424877619511318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1384581) (lf 3424597) (lf 8560081968405024210970) (lf 1384581)) (node (lf 15637749925) (lf 1144046255808168048) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434569) (lf 8412643141396086767674) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 124809335062566) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 792721505079378060) (lf 3506557) (lf 1153040262600785952) (lf 792721505079378060)) (node (lf 34638441930775) (lf 123155906297940) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210304249880) (lf 8043744299713359953998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023639) (lf 1022435875957178438) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 16107233392) (lf 1153025970023153712) (lf 50031738707979)) (node (lf 105015911309471) (lf 13825114190) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248821409) (lf 8486529217773582450784) (lf 17248821409) (lf 17248821409)) (node (lf 17249067199) (lf 1153049057351761932) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1597573) (lf 3506485) (lf 140752253517844) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 126450682986501) (lf 140751984590928) (lf 87650737709102135901454371)) (node (lf 1044953874296258756) (lf 1026943867054456884) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 614443) (lf 1022425977399590938) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 3490139) (lf 1153040262198132762) (lf 10403029131)) (node (lf 12684976293) (lf 17046945918) (lf 12684976293) (lf 12684976293)) (node (lf 6107619411) (lf 9298140900131284402234) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731804336) (lf 140752723509296) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7748434236364146507923) (lf 10603626501) (lf 120958896865316) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1135030262003892320) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569931) (lf 9298185947122674466894) (lf 14698569931) (lf 14698569931)) (node (lf 17248985273) (lf 17181728988) (lf 17248985273) (lf 17248985273))) (node (node (lf 102815008776331) (lf 126452897726516) (lf 140750106329144) (lf 102815008776331)) (node (lf 175926021586976) (lf 17046683732) (lf 175926021586976) (lf 175926021586976)) (node (lf 59930430971973) (lf 1022398488668962828) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227907) (lf 1153012773601722382) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3350935) (lf 846773497035620374) (lf 565253)) (node (lf 15369281699) (lf 1008926172358901850) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 8043699250522946633782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1679501) (lf 3178857) (lf 7010555469509138186272) (lf 1679501)) (node (lf 1062952877965000844) (lf 1026920781202620470) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12544308434414017740820) (lf 981896874993287244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 138001461510206) (lf 2007251) (lf 2007251))) (node (node (lf 100615985488019) (lf 138549069406332) (lf 1153018272770555942) (lf 100615985488019)) (node (lf 3825639465) (lf 15033172020) (lf 3825639465) (lf 3825639465)) (node (lf 15101255887) (lf 1144037459110920276) (lf 15101255887) (lf 15101255887)) (node (lf 1040507) (lf 1153003977374351372) (lf 1040507) (lf 1040507))) (node (node (lf 12684894349) (lf 1135007170716205110) (lf 104466221760574) (lf 12684894349)) (node (lf 97926090784102505085681668) (lf 138553498501216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 140754333827084) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244301) (lf 140747018469390) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204805) (lf 3293511) (lf 972859988790345750) (lf 204805)) (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097464460) (lf 9371972910223507357750) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941709) (lf 1022425978070679588) (lf 1941709) (lf 1941709))) (node (node (lf 1140973581) (lf 3506545) (lf 120958896832544) (lf 1140973581)) (node (lf 12550856883) (lf 981896879556739148) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8486511192379956658252) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 17181925564) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 1089620) (lf 846777896827027504) (lf 3825475609)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465285902542) (lf 9298194958719975735382) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 141304224522429) (lf 828739302619283468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805829787) (lf 1144016568389681157) (lf 140751985410136) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1144014369366392884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 124807187431444) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211543) (lf 846764700808249364) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 972880883537870868) (lf 286727)) (node (lf 6509830161) (lf 1008919575289135182) (lf 140752253911108) (lf 6509830161)) (node (lf 5436416069) (lf 119852807913524) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 124809334931478) (lf 16175145129) (lf 16175145129))) (node (node (lf 1646737) (lf 3424599) (lf 103364428431386) (lf 1646737)) (node (lf 1400875) (lf 12215107638) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 981886979388637242) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1022418282294476848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570207763) (lf 3408255) (lf 6494001601647080685604) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 139648580960340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 9371909873022863589454) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 140754334302278) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270064576834265098) (lf 17046757502) (lf 1153030368069730352) (lf 1270064576834265098)) (node (lf 105015844192414) (lf 125358150811726) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345441441) (lf 9371981940512506298464) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067261) (lf 846759202847375374) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597575) (lf 3178809) (lf 6789122477532624715798) (lf 1597575)) (node (lf 11476983971) (lf 139646433132549) (lf 140752254074968) (lf 11476983971)) (node (lf 6107553867) (lf 1144037459110920244) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 1044959918455324698) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3408225) (lf 846766900636844064) (lf 11476885643)) (node (lf 11879620749) (lf 119857371365428) (lf 11879620749) (lf 11879620749)) (node (lf 14430134467) (lf 9298167921729048674362) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 124807187726392) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 113260301967438) (lf 1153025969217847332) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 1080990365010231398) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 9372026966613175435342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248887001) (lf 846754804666581004) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805797005) (lf 139646432870405) (lf 1153025970560024632) (lf 10805797005)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1022408384273760268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3416479) (lf 828740402130911246) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3547567) (lf 828744800177422358) (lf 1613957)) (node (lf 56628540153895) (lf 1035947770123173978) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 8043708257722201391158) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 124809335013408) (lf 8389501029) (lf 8389501029))) (node (node (lf 1216014781417381894) (lf 3309929) (lf 8560081971703559094304) (lf 1216014781417381894)) (node (lf 7583703081) (lf 1144014371514466358) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 1135019264605585484) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 124807858847814) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 1089588) (lf 855787294433984550) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 102266795671606) (lf 12416639129) (lf 12416639129)) (node (lf 15101190303) (lf 1144040757645852756) (lf 15101190303) (lf 15101190303)) (node (lf 2089211) (lf 7010483400919983849484) (lf 2089211) (lf 2089211))) (node (node (lf 14832279693) (lf 918836587491065914) (lf 140750240579646) (lf 14832279693)) (node (lf 112713432342723) (lf 139653278580836) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 1022424877082640398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 1153049057485979662) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3457357) (lf 1153040261929697302) (lf 598033)) (node (lf 3288670245) (lf 1144039658604183652) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 7600977394952135344186) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1044959919126413348) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 3473779) (lf 7969849211738563002400) (lf 2214731789)) (node (lf 12550824083) (lf 1080976071359070284) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 8486529206778466173004) (lf 16577650887) (lf 16577650887)) (node (lf 2072821) (lf 1022435875420307518) (lf 2072821) (lf 2072821))) (node (node (lf 10805780631) (lf 14362001415) (lf 1153022671488221232) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144037465017401502) (lf 8412724223781565628506) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 9445872513900345000124) (lf 972880883000999948) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014166282383) (lf 963882479503720524) (lf 990899682912272446) (lf 105014166282383)) (node (lf 127007486189767) (lf 1144016568389681204) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 1022425976996937748) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162395) (lf 990879888884105236) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 990896381558767636) (lf 548875)) (node (lf 15100813471) (lf 1080977169327194190) (lf 1044943972181082182) (lf 15100813471)) (node (lf 7047094345) (lf 139646433132596) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1022405086678351898) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 140750106083354) (lf 7379454317793767374980)) (node (lf 1400995) (lf 1294420) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 1144016568389894202) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 138001327194160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 3539327) (lf 7969786163542802956324) (lf 10403094675)) (node (lf 105015777091763) (lf 1144031963700510806) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558312547387064394) (lf 8855419053356566134862) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249001705) (lf 17180680272) (lf 17249001705) (lf 17249001705))) (node (node (lf 12550660251) (lf 5637570567) (lf 8560262124484747264048) (lf 12550660251)) (node (lf 139650796011678) (lf 139651802185806) (lf 139650796011678) (lf 139650796011678)) (node (lf 843875) (lf 9298194966416557129828) (lf 843875) (lf 843875)) (node (lf 141304358904033) (lf 1153006176531857422) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335443) (lf 3309881) (lf 1153009475603660822) (lf 1335443)) (node (lf 55528894275619) (lf 981902375571374166) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980291) (lf 1135033558256894004) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 1022408385615937568) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 3375461) (lf 1153011675298037792) (lf 1206973497100812292)) (node (lf 15906250893) (lf 139648580960308) (lf 15906250893) (lf 15906250893)) (node (lf 981902380672499858) (lf 9298239979323086733370) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 124806918438968) (lf 974899) (lf 974899))) (node (node (lf 83572884127876) (lf 119857371365383) (lf 140748494864420) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 1144052854421438588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1008926169741606996) (lf 15101305037) (lf 15101305037)) (node (lf 1153056760913527000) (lf 6051198665889813790732) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12684845205) (lf 927841587856785462) (lf 1153030368606601272) (lf 12684845205)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 1022421578413490188) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178761) (lf 972880883135217678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3227973) (lf 972880883672088598) (lf 319495)) (node (lf 10847144912192706764806) (lf 1026943867054456839) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12249124496039062568972) (lf 1135007169977679926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980517101) (lf 1022408385884373028) (lf 16980517101) (lf 16980517101))) (node (node (lf 113810124972175) (lf 3457387) (lf 828750297735561248) (lf 113810124972175)) (node (lf 16174686353) (lf 981886983952089146) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788998) (lf 9371909871923351961676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056371) (lf 124809066807384) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 12483338298) (lf 855775194034716710) (lf 1253401)) (node (lf 32439015923739) (lf 123157516910646) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698602655) (lf 8412697199984778100822) (lf 14698602655) (lf 14698602655)) (node (lf 1711436586065756268) (lf 846767998806310924) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990879889287708812) (lf 102263641767994) (lf 120959568150598) (lf 990879889287708812)) (node (lf 918844288368394372) (lf 138554572243056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 140754333843470) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 846759203250028564) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 7010483408616565243930) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1080990363466727526) (lf 7046832169) (lf 7046832169)) (node (lf 13893197967) (lf 8412634134196832010298) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 103365233893414) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 3449251) (lf 990899680899006496) (lf 5436088337)) (node (lf 31339638464533) (lf 981897979068366926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 9371981929517390020684) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 1022425980218163268) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 14630838362) (lf 103365904826416) (lf 12416393365)) (node (lf 16980091067) (lf 113263388508236) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 8486529214475047567450) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720444884832141422) (lf 1153025967607234572) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 105014032031895) (lf 1026932874287022156) (lf 140750239694910) (lf 105014032031895)) (node (lf 127008023044291) (lf 1135019264605519924) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 1044959918052671508) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293467) (lf 990882087907393556) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 1153030366190682132) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 119855827861588) (lf 140752253927494) (lf 1335331)) (node (lf 15638012103) (lf 1026940568519524404) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 124807187480602) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3359067) (lf 1153030366593335322) (lf 2885787659)) (node (lf 12550758539) (lf 15302115428) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 9371909862027747311674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731837160) (lf 1022435874480783408) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 139646903238663) (lf 990893084097576996) (lf 12013723795)) (node (lf 105015777091735) (lf 1135026963469008986) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853203) (lf 8486511193479468286030) (lf 14832853203) (lf 14832853203)) (node (lf 16577798329) (lf 1044959922616074328) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627467) (lf 123154362794036) (lf 855787295641944120) (lf 12550627467)) (node (lf 4228259873) (lf 15301640276) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 9372081028500401651824) (lf 1892579) (lf 1892579)) (node (lf 17248952545) (lf 720654011073822734) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3440955) (lf 7305658333195195957270) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1080981565829988359) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 124807187529760) (lf 1859755) (lf 1859755))) (node (node (lf 1155211) (lf 3506533) (lf 747685504442744864) (lf 1155211)) (node (lf 15906349197) (lf 100066162016310) (lf 15906349197) (lf 15906349197)) (node (lf 64327403610133) (lf 8412643151291691417676) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395718072385586) (lf 140752723574840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 125354929872996) (lf 846773498109362214) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 13825065012) (lf 1515577) (lf 1515577)) (node (lf 15101288663) (lf 1144034160575987796) (lf 15101288663) (lf 15101288663)) (node (lf 1153056760108089528) (lf 990873291277369356) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14832607387) (lf 1026920779524898870) (lf 1044956072177893432) (lf 14832607387)) (node (lf 8338874188302428700867) (lf 139652607492186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1022435872064864268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 1153025967741452302) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1153025968278323222) (lf 1368199)) (node (lf 1035920284480454790) (lf 1135030260460388448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 8486484158687564480566) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 124807187562532) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 3408241) (lf 855787294031331360) (lf 927820697673220230)) (node (lf 3959857203) (lf 1135009371282964538) (lf 3959857203) (lf 3959857203)) (node (lf 14564384967) (lf 8855419052257054507084) (lf 14564384967) (lf 14564384967)) (node (lf 9224480056518695862450) (lf 127558584074344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 13825064965) (lf 120957419782182) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 139650191573046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114521807) (lf 9371954913417183887446) (lf 17114521807) (lf 17114521807)) (node (lf 1711436586065756268) (lf 792710505600253964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990895282853150860) (lf 1080966174210916410) (lf 127555966140496) (lf 990895282853150860)) (node (lf 1026932878649892996) (lf 100061195714612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 1022408384810631188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 846761402273316884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3244369) (lf 6494001596149522546714) (lf 1384583)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 1071970524325265550) (lf 927843783457488954) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 1022424878693253158) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 3391869) (lf 1153030366995988512) (lf 11879456911)) (node (lf 11363716796102272647188) (lf 1135020366399242318) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 1008919572671791182) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 1044959921273897028) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 15301927012) (lf 140750106263600) (lf 14564139161)) (node (lf 4228341815) (lf 123158993305676) (lf 4228341815) (lf 4228341815)) (node (lf 17248821469) (lf 9371981937213971415130) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902529086) (lf 120955674951692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095707) (lf 1080976069815566412) (lf 1153049060707205182) (lf 12819095707)) (node (lf 8486466154191170060422) (lf 981897974504865844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1022407285433204758) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277089) (lf 846773496901402644) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 1153022669609173012) (lf 548869)) (node (lf 7010483411371519295630) (lf 113258758045774) (lf 1044942872669454404) (lf 7010483411371519295630)) (node (lf 5436416071) (lf 1135020364117164084) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1022425977131155478) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646725) (lf 3473749) (lf 1153018271965249562) (lf 1646725)) (node (lf 12416589993) (lf 1144052852273938439) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 8855364999165921312826) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1044959919260631078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 3539325) (lf 1044956070567280672) (lf 1204243)) (node (lf 31339772698647) (lf 126454441230420) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 8265105228598277226574) (lf 15101272279) (lf 15101272279)) (node (lf 2023607) (lf 124809335324742) (lf 2023607) (lf 2023607))) (node (node (lf 1270046982567772170) (lf 16912523388) (lf 990899681972748336) (lf 1270046982567772170)) (node (lf 140200551866551) (lf 117661569302606) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345474265) (lf 9298185957018279116896) (lf 141302345474265) (lf 141302345474265)) (node (lf 17114783935) (lf 846758103335731214) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1138823) (lf 3522869) (lf 1153049057888632852) (lf 1138823)) (node (lf 11208532131) (lf 126452897726548) (lf 127558113624144) (lf 11208532131)) (node (lf 1663051) (lf 1035951066443415604) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 124804905173018) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3539291) (lf 140752253567002) (lf 10403045515)) (node (lf 11476967565) (lf 112160789856308) (lf 11476967565) (lf 11476967565)) (node (lf 6107586627) (lf 9371927876426256826426) (lf 6107586627) (lf 6107586627)) (node (lf 1153054011597586608) (lf 140749300523056) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1220629) (lf 100066162434102) (lf 140750106165284) (lf 1220629)) (node (lf 105015642841255) (lf 1080989265498603620) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569883) (lf 9371972923417646891086) (lf 14698569883) (lf 14698569883)) (node (lf 16443580633) (lf 17181925596) (lf 16443580633) (lf 16443580633))) (node (node (lf 120409073868947) (lf 131950455947316) (lf 855785089639366712) (lf 120409073868947)) (node (lf 1441185969377509408) (lf 119861129461846) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 59930430971941) (lf 1022399588180606988) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260675) (lf 846773496498749454) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155205) (lf 3375425) (lf 7010555464011580047382) (lf 1155205)) (node (lf 15369314469) (lf 1026940570734198874) (lf 15369314469) (lf 15369314469)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1022425977802244128) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3211625) (lf 7305703374689027883040) (lf 1171471)) (node (lf 1062952877562298508) (lf 1035927980457377846) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12544308436063486509076) (lf 1008918473160163404) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 107764756799556) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 139648581017726) (lf 846777896155938854) (lf 118209782145171)) (node (lf 3825639449) (lf 16107044916) (lf 3825639449) (lf 3825639449)) (node (lf 17114603735) (lf 1135032458745249876) (lf 17114603735) (lf 17114603735)) (node (lf 1007707) (lf 846761401736445964) (lf 1007707) (lf 1007707))) (node (node (lf 14832377997) (lf 1144014369836744758) (lf 972881985733853246) (lf 14832377997)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 1022398488803180558) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260685) (lf 990910674807488526) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335877) (lf 3342663) (lf 120956346040342) (lf 335877)) (node (lf 3288670247) (lf 1080989263955099748) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 124805576261668) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 3359091) (lf 1044938478381236256) (lf 2214731791)) (node (lf 12282388643) (lf 1008918477321011276) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 8855446073854818779212) (lf 14430134471) (lf 14430134471)) (node (lf 7852564565) (lf 1022424880303865918) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972959257) (lf 1106004) (lf 828759093828583472) (lf 5972959257)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008926177661403294) (lf 9371981935014948159574) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 139104127525053) (lf 1153022669072302092) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357582479) (lf 1144016568389681159) (lf 127558114312296) (lf 88521357582479)) (node (lf 98531217821732469624815622) (lf 918836583665713204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 1022421578950361108) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227927) (lf 7010483405318030360596) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 120958896734228) (lf 548871)) (node (lf 1297089471455625232) (lf 1026933973798649934) (lf 1153049061109858372) (lf 1297089471455625232)) (node (lf 5973286981) (lf 123151745450036) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 1044959918186889238) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384601) (lf 3490135) (lf 972880883940524058) (lf 1384601)) (node (lf 3959775267) (lf 12483543098) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192781) (lf 1008908577555513402) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 103365904982064) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 3441023) (lf 747687703466000420) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 981902377114878038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 8265123242996786741326) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 124809065988176) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426299748362) (lf 100064618266676) (lf 120958090870832) (lf 10404369013426299748362)) (node (lf 139650796044470) (lf 126457662455886) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214430691488) (lf 9298240000213807661152) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141304359002337) (lf 7305586271203111387150) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1204363) (lf 3211577) (lf 846764700942467094) (lf 1204363)) (node (lf 12013854883) (lf 139646903238740) (lf 140753059414120) (lf 12013854883)) (node (lf 6107521091) (lf 1035953265466703924) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 140752723329050) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3440993) (lf 7010501426313609642016) (lf 13624369291)) (node (lf 15906250917) (lf 123155906297908) (lf 15906250917) (lf 15906250917)) (node (lf 14430134419) (lf 9371954898024021098554) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 1022421581366280248) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 10604306516) (lf 882795692287361060) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 1135033560538775654) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 9372081009808703979598) (lf 15101305051) (lf 15101305051)) (node (lf 17248886969) (lf 639588118269378572) (lf 17248886969) (lf 17248886969))) (node (node (lf 12684894363) (lf 139646903238708) (lf 882806687403638840) (lf 12684894363)) (node (lf 97322144410151951708749891) (lf 138552827412566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 1022413881831981068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 1153022669206519822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3457347) (lf 1153022669743390742) (lf 1105927)) (node (lf 10846928731713944436742) (lf 1080983766396960858) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249124497688531386436) (lf 9298086854736732602422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 1044959918857977888) (lf 7315693645) (lf 7315693645))) (node (node (lf 1216014781350232070) (lf 3342697) (lf 1153018272367902752) (lf 1216014781350232070)) (node (lf 7583703057) (lf 918836589168787514) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1144026463994544204) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 12617277520) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 1105972) (lf 103365233737766) (lf 7896026202252887867526)) (node (lf 101717040758936) (lf 112162400469046) (lf 101717040758936) (lf 101717040758936)) (node (lf 17114603679) (lf 1135039055815114836) (lf 17114603679) (lf 17114603679)) (node (lf 2056411) (lf 720652911562194956) (lf 2056411) (lf 2056411))) (node (node (lf 14832607381) (lf 918836583665713159) (lf 120959433932868) (lf 14832607381)) (node (lf 125907571876035) (lf 131956831289446) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563297027211302) (lf 124804099866638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 5682272796012252938260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3490125) (lf 140752253534230) (lf 335897)) (node (lf 3825541157) (lf 1144039658134208519) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 918836584202731578) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 140752723410980) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 3506547) (lf 990896382364074016) (lf 3288473613)) (node (lf 837769598262853778) (lf 1135019266887614540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430036119) (lf 9298185946023162839116) (lf 14430036119) (lf 14430036119)) (node (lf 2007269) (lf 1130522266477199422) (lf 2007269) (lf 2007269))) (node (node (lf 12416393367) (lf 14362402902) (lf 855787295105073200) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 131953878499386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144034166482518174) (lf 8486511200076538052698) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 9445872513899808129212) (lf 140750105968652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805829775) (lf 981896878013235276) (lf 1153029269497610302) (lf 10805829775)) (node (lf 127008023060679) (lf 927853678659469364) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 124804502519828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195163) (lf 1153009475469443092) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 1153025968144105492) (lf 286739)) (node (lf 15100813465) (lf 1135020364855738446) (lf 140750776565830) (lf 15100813465)) (node (lf 7047159881) (lf 1026938369496236084) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1022413882771505178) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3277145) (lf 1153025968546758682) (lf 1138699)) (node (lf 1532075) (lf 14362591318) (lf 1532075) (lf 1532075)) (node (lf 101553310987325458780586000) (lf 8265105217603160948794) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856689) (lf 1022421580829409328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 9060122629) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 101717107957927) (lf 1008926173902405722) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558312547387064346) (lf 9298140911126400680014) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17249001689) (lf 17181728848) (lf 17249001689) (lf 17249001689))) (node (node (lf 14698143899) (lf 9060384820) (lf 1153040263674527792) (lf 14698143899)) (node (lf 1144019321196298398) (lf 14362001492) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 811075) (lf 9371981942711529554020) (lf 811075) (lf 811075)) (node (lf 17249050865) (lf 6493974567954688507918) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3326265) (lf 1153011674626949142) (lf 1597587)) (node (lf 55528894308389) (lf 1008923973335646294) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698520779) (lf 1144046255204073524) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 1022413883174158368) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 6789149504627947126816) (lf 9887797105876965343236)) (node (lf 12684927117) (lf 837769596852715574) (lf 12684927117) (lf 12684927117)) (node (lf 48933972369429) (lf 9372080998813587701818) (lf 48933972369429) (lf 48933972369429)) (node (lf 811091) (lf 1022435875017654328) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 119857371734106) (lf 1044956070835716132) (lf 1237015)) (node (lf 9076626847213796245654) (lf 12214255668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 1035947767908483156) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913526968) (lf 846758103201513484) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14832328853) (lf 963870384875814966) (lf 120958627741752) (lf 14832328853)) (node (lf 13624729795) (lf 126458467762266) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1022424876948422668) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 120958896685070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3260741) (lf 120958896750614) (lf 581639)) (node (lf 10847144912192639614982) (lf 1026943869403299936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124497688531337228) (lf 1144014369366638646) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 1022413883442593828) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124955787) (lf 3506539) (lf 990893083829141536) (lf 113810124955787)) (node (lf 131953274978448) (lf 1008908581716361274) (lf 131953274978448) (lf 131953274978448)) (node (lf 12618104419557713788950) (lf 8265123241897275113548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 14765490275) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 12483354682) (lf 1153025969352065062) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 125356540198966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114554575) (lf 9298140915524447191126) (lf 17114554575) (lf 17114554575)) (node (lf 1711436586065756268) (lf 1153012773467504652) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990895282853200020) (lf 981886982408585274) (lf 140750777450566) (lf 990895282853200020)) (node (lf 8412634141899923931268) (lf 139654083887216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 1022401787740766228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 7010438369321756573716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1106053) (lf 3457359) (lf 720660608143589402) (lf 1106053)) (node (lf 7046897705) (lf 1135033558256893957) (lf 7046897705) (lf 7046897705)) (node (lf 16040714439) (lf 8855355991966666555450) (lf 16040714439) (lf 16040714439)) (node (lf 17114734831) (lf 124807187578918) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 3187075) (lf 1153029267484344352) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 1008919576832639054) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348821) (lf 9372026965513663807564) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 124807723745348) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 15033475168) (lf 972880885416919088) (lf 14563877013)) (node (lf 16980091067) (lf 13690896460) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 9298185953719744233562) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 990899679556829196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 1035940071326973957) (lf 990910678028714046) (lf 10671579287)) (node (lf 127008023109831) (lf 1144026463994478644) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 140752723279892) (lf 15638257893) (lf 15638257893)) (node (lf 3178785) (lf 1153011674492731412) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 120956211822612) (lf 1138821)) (node (lf 2617548835) (lf 123154362794068) (lf 1153049061244076102) (lf 2617548835)) (node (lf 14564270277) (lf 1035947767908483124) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1022421579353014298) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 3391835) (lf 120956614475802) (lf 1812062219)) (node (lf 11879669925) (lf 15436333158) (lf 11879669925) (lf 11879669925)) (node (lf 1728595) (lf 8265123232001670463546) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 124809335144496) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 1294469) (lf 8560118002699601379364) (lf 14161207443)) (node (lf 135802505339063) (lf 1144034162723766362) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853195) (lf 8855446074954330406990) (lf 14832853195) (lf 14832853195)) (node (lf 16577667257) (lf 140752723837016) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111115) (lf 125351036878855) (lf 103366441697336) (lf 14698111115)) (node (lf 3825606689) (lf 15435874388) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 16845865059) (lf 1859779) (lf 1859779)) (node (lf 1157564759124345056) (lf 1153009475066789902) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 106501) (lf 3473723) (lf 747680006884605974) (lf 106501)) (node (lf 10773348927598900822020) (lf 1080981567373705302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197963) (lf 9371783759039157452854) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 138001327063072) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 3408231) (lf 1153012774809681952) (lf 13758472331)) (node (lf 846773498378748044) (lf 963870386419318838) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 64327135043605) (lf 8855365009061525962828) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023669) (lf 140754334187576) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238889312262) (lf 126454441500774) (lf 7305703377987562766374) (lf 10256777044238889312262)) (node (lf 3825655861) (lf 688180) (lf 3825655861) (lf 3825655861)) (node (lf 15101288655) (lf 1026943867054456916) (lf 15101288655) (lf 15101288655)) (node (lf 1153055660596461752) (lf 1153002877862707212) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10805747853) (lf 1035927978779656246) (lf 140752253812792) (lf 10805747853)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 124809334849548) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 1153029266276384782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1153029266813255702) (lf 1630343)) (node (lf 8486322021408760414342) (lf 1144037459580928096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097464516) (lf 9371927874227233570870) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 1022421580024102948) (lf 1941733) (lf 1941733))) (node (node (lf 927828394321764486) (lf 3441009) (lf 891816091050360864) (lf 927828394321764486)) (node (lf 3557187619) (lf 1144016570537721914) (lf 3557187619) (lf 3557187619)) (node (lf 16577667287) (lf 9298140910026889052236) (lf 16577667287) (lf 16577667287)) (node (lf 2007157) (lf 17181409379) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 13825515598) (lf 140748629082150) (lf 2214797333)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 14430101663) (lf 8486529212276024311894) (lf 14430101663) (lf 14430101663)) (node (lf 208915598835820) (lf 7969786150348663422988) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 88521357615255) (lf 1135009369000722437) (lf 17181409360) (lf 88521357615255)) (node (lf 1630279) (lf 1008906378532012084) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022413882368851988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293461) (lf 1153006176934510612) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3260753) (lf 8560036932408750424090) (lf 1646727)) (node (lf 15637749927) (lf 1144040757645852679) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 7896134307331279798330) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 1022425978204897318) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 3416479) (lf 972865486348484640) (lf 10805715085)) (node (lf 1499191) (lf 1144027565653999694) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1080977167783460942) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 140752723673156) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 15436128358) (lf 855780691592855600) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 131955086458956) (lf 8523341883) (lf 8523341883)) (node (lf 15101304993) (lf 9298239996915272777818) (lf 15101304993) (lf 15101304993)) (node (lf 17249067255) (lf 140746884251660) (lf 17249067255) (lf 17249067255))) (node (node (lf 105014031999119) (lf 1135019265209892940) (lf 891820483728162884) (lf 105014031999119)) (node (lf 8486466157489772093574) (lf 1008919572671742004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 1022408384944848918) (lf 15638257865) (lf 15638257865)) (node (lf 3326241) (lf 7010555462912068419604) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 855787293226024980) (lf 90119)) (node (lf 1318945) (lf 963883579015348302) (lf 140750642348100) (lf 1318945)) (node (lf 5973286983) (lf 1144027563506122804) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 124804636737558) (lf 15638241449) (lf 15638241449))) (node (node (lf 1253521) (lf 3490133) (lf 1153022670011826202) (lf 1253521)) (node (lf 15637815465) (lf 1144052852877934716) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 9298086856935755857978) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 140752723427366) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 3359103) (lf 140752253616160) (lf 1543675923)) (node (lf 65424767508503) (lf 131951999451220) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 8412679181188222074958) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 1044959921408114758) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064574753816586) (lf 16912539772) (lf 1153029268558086192) (lf 1270064574753816586)) (node (lf 140200551866527) (lf 119860592590926) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961569) (lf 9371972933313251541088) (lf 123709890961569) (lf 123709890961569)) (node (lf 17114718399) (lf 1153002877996924942) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1204359) (lf 3408183) (lf 1153006177068728342) (lf 1204359)) (node (lf 11476967587) (lf 131950455947348) (lf 17181671504) (lf 11476967587)) (node (lf 5302231115) (lf 1080987063388209204) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1022435873004388378) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3318163) (lf 1153049058291286042) (lf 11476787339)) (node (lf 12684976269) (lf 113260301500468) (lf 12684976269) (lf 12684976269)) (node (lf 6107586579) (lf 8412724206189379584058) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 140754334122032) (lf 974965) (lf 974965))) (node (node (lf 46732801122323) (lf 102265185689658) (lf 7231979450987862016036) (lf 46732801122323)) (node (lf 105015642841239) (lf 1135032461027147876) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698504347) (lf 9298194954321929224270) (lf 14698504347) (lf 14698504347)) (node (lf 16443580601) (lf 140753059471464) (lf 16443580601) (lf 16443580601))) (node (node (lf 8043618172539877081226) (lf 138546787024901) (lf 990896383974686776) (lf 8043618172539877081226)) (node (lf 175925618933792) (lf 123159664394326) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731139018789) (lf 1022405085738827788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 792711605111881742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3408193) (lf 1153018271696814102) (lf 1220741)) (node (lf 1026913085091496068) (lf 1026940570868416602) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 927841584434233398) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 124805307826208) (lf 8389533805) (lf 8389533805))) (node (node (lf 1215980696489771014) (lf 3228009) (lf 792721500716531744) (lf 1215980696489771014)) (node (lf 1062952877964951692) (lf 1080963976731164726) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1761367) (lf 1026932871938080844) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 124807724630084) (lf 2056439) (lf 2056439))) (node (node (lf 118209782210711) (lf 139648581034110) (lf 828753596270444582) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 16912449588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101255839) (lf 1144039658134208596) (lf 15101255839) (lf 15101255839)) (node (lf 1007675) (lf 6493974566855176880140) (lf 1007675) (lf 1007675))) (node (node (lf 14832607393) (lf 1144014369970962486) (lf 120959031279678) (lf 14832607393)) (node (lf 97926681115941660810297348) (lf 131956697071716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1022405085873045518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 1153040261392826382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204817) (lf 3375437) (lf 140747555340310) (lf 204817)) (node (lf 3825541159) (lf 1135032459349426276) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472097415308) (lf 9372026953419035902006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211047) (lf 1022435873675477028) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 3391859) (lf 140750106132512) (lf 3288473615)) (node (lf 12282388627) (lf 1026932875830526028) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 9298167931624653324364) (lf 14430134423) (lf 14430134423)) (node (lf 7852564533) (lf 124807321092158) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 14362001413) (lf 990893084902883376) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465285902494) (lf 9372026971011221946454) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 9445872513900345131228) (lf 855787292689154060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014166282391) (lf 927853682484691020) (lf 17181671612) (lf 105014166282391)) (node (lf 98531217821735768226848774) (lf 1008908577555300404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1130507970007253012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277079) (lf 720657309608706068) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1044938477575929876) (lf 155659)) (node (lf 10805829785) (lf 1035941173053407310) (lf 972886377069412422) (lf 10805829785)) (node (lf 7047028805) (lf 125351037141044) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 140752723296278) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 3178841) (lf 120958896783386) (lf 1646745)) (node (lf 3959775243) (lf 13691502668) (lf 3959775243) (lf 3959775243)) (node (lf 53331750395921) (lf 1080966172667183162) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 124807187660848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422773267) (lf 3473791) (lf 6789194542823244169252) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 1035945572643422294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 8412697195586731589710) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 15235514448) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 112159246352436) (lf 1044931877553176624) (lf 10671579283)) (node (lf 1144019321196298398) (lf 131955220676686) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859683) (lf 9372026976508780085344) (lf 1859683) (lf 1859683)) (node (lf 17249067249) (lf 1153003977508569102) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1335435) (lf 3227961) (lf 7010483406417541988374) (lf 1335435)) (node (lf 8338730055520019054755) (lf 139646433132551) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 1135032458745249844) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 140754333941786) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7231862355198526914592) (lf 7453250302387237781643)) (node (lf 12685025421) (lf 131951999451188) (lf 12685025421) (lf 12685025421)) (node (lf 14698569923) (lf 9298185936127558189114) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1130507972423172152) (lf 974947) (lf 974947))) (node (node (lf 83418980840614172431630340) (lf 117658348478550) (lf 1153029267752779812) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 1135039058096914544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 1135024762163740756) (lf 14832853197) (lf 14832853197)) (node (lf 17248755897) (lf 1152999579327774732) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832378011) (lf 139646432870407) (lf 990899682509619256) (lf 14832378011)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1022418279878557708) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 855787292823371790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3178821) (lf 855787293360242710) (lf 122887)) (node (lf 10847144904496058220550) (lf 1135026961925505114) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12248998395249496195084) (lf 9371873831031705026614) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 140752723378208) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365067) (lf 3359083) (lf 846777895753285664) (lf 87420906365067)) (node (lf 1369155862660448272) (lf 927843788423544890) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 47834326425623) (lf 8043744298613848326220) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 15235252304) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551489900678) (lf 12214902838) (lf 1044938478783889446) (lf 7896026205551489900678)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (node (lf 14698602703) (lf 1144046255204073556) (lf 14698602703) (lf 14698602703)) (node (lf 2056379) (lf 1153009474932572172) (lf 2056379) (lf 2056379))) (node (node (lf 14832607373) (lf 918836587625283642) (lf 140750643232836) (lf 14832607373)) (node (lf 125907840311491) (lf 138553901154406) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 124809334865934) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3359055) (lf 1153049058022850582) (lf 598041)) (node (lf 7046766629) (lf 1144039658738401380) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551566) (lf 8043699252721969889338) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 140754334023716) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 3539315) (lf 8560145022098342395936) (lf 5435957261)) (node (lf 31339638579221) (lf 1144026466142371916) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 9371972922318135263308) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 140752723623998) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 14630469637) (lf 882808892869345328) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 138550948364346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 8855446081551400173658) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 855760900383555596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819112095) (lf 1008918475777507404) (lf 1153030369009254462) (lf 12819112095)) (node (lf 118211393151171) (lf 1008918473160097844) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282160193960348811304) (lf 1022435872601735188) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244315) (lf 846766899831537684) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 882786896194338836) (lf 548883)) (node (lf 15100813457) (lf 1144027564110495822) (lf 8560262136579375169606) (lf 15100813457)) (node (lf 13490512069) (lf 1144031961552699444) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1022418280818081818) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3293529) (lf 7969876230037792391194) (lf 1006739467)) (node (lf 1400971) (lf 14631026778) (lf 1400971) (lf 1400971)) (node (lf 101553901283135817486237712) (lf 8412679170193105797178) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 1022424879364341808) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161191059) (lf 100064618266629) (lf 1153018272636338212) (lf 14161191059)) (node (lf 101717107957911) (lf 1035947771666677850) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558312547386998810) (lf 9371927887421373104206) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249001657) (lf 17181925456) (lf 17249001657) (lf 17249001657))) (node (node (lf 12550627475) (lf 117656804573236) (lf 140752253747248) (lf 12550627475)) (node (lf 4228325425) (lf 14630469716) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 9372081021903331885156) (lf 811043) (lf 811043)) (node (lf 17249050849) (lf 846764700405596174) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597603) (lf 3359035) (lf 6494001593950499291158) (lf 1597603)) (node (lf 10773132748219717271556) (lf 1026938371845161046) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980235) (lf 1144052852273938484) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 1022418281220735008) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482449645572) (lf 3424613) (lf 846768000148488224) (lf 1207006482449645572)) (node (lf 15906349221) (lf 918834390145531958) (lf 15906349221) (lf 15906349221)) (node (lf 46734814781461) (lf 8043708269816829296716) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 124809335210040) (lf 811059) (lf 811059))) (node (node (lf 10256632912558071889926) (lf 123155906297863) (lf 140752253648932) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 12482723892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 1080983764853276756) (lf 16980353229) (lf 16980353229)) (node (lf 1153056760913395896) (lf 7231790286609372577804) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12684845197) (lf 981884783385329718) (lf 140749837041720) (lf 12684845197)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 1022425976460066828) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 140750105985038) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3293509) (lf 140750106050582) (lf 1171591)) (node (lf 127005875298467) (lf 1035951068658057312) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 8486466144289054965814) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974509) (lf 1022418281489170468) (lf 1974509) (lf 1974509))) (node (node (lf 711647915559436422) (lf 3285391) (lf 8560118000500578123808) (lf 711647915559436422)) (node (lf 1466419) (lf 1026922980225876026) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 8412697194487219961932) (lf 14564384979) (lf 14564384979)) (node (lf 1859763) (lf 15235514556) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 13691297868) (lf 882796791798988838) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 131953610063926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698537119) (lf 8486511197877514797142) (lf 14698537119) (lf 14698537119)) (node (lf 208915598884980) (lf 6789194529629104635916) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 990895282853200012) (lf 1008908580172857402) (lf 118759872987216) (lf 990895282853200012)) (node (lf 1026930679425286276) (lf 139654889193596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 1022405086275698708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3178833) (lf 1153009475872096282) (lf 1187975)) (node (lf 11342766245) (lf 1135033558256893959) (lf 11342766245) (lf 11342766245)) (node (lf 13893165199) (lf 9298077849736501100602) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 1022421580158320678) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3219847) (lf 891800692518862880) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 1026933975342153806) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348809) (lf 9372081008709192351820) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 1022435875822960708) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 15033491552) (lf 120958896963632) (lf 12416458905)) (node (lf 2072765) (lf 117661435084876) (lf 2072765) (lf 2072765)) (node (lf 193520556703776) (lf 9371972930014716657754) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141374) (lf 1153029266142167052) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 105014032031887) (lf 1035940073407561804) (lf 1153040264614051902) (lf 105014032031887)) (node (lf 7896134315035445444742) (lf 113255335444532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 140754333892628) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211553) (lf 1153012774004375572) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 140747421122580) (lf 1204357)) (node (lf 2885984291) (lf 125351037140999) (lf 120960775290960) (lf 2885984291)) (node (lf 15638012101) (lf 1135026961187029044) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 1130507970409906202) (lf 811083) (lf 811083))) (node (node (lf 2885804043) (lf 3440987) (lf 140747823775770) (lf 2885804043)) (node (lf 12685025451) (lf 16107421808) (lf 12685025451) (lf 12685025451)) (node (lf 5839167571) (lf 8412697184591615311930) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 1044959919931719728) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013756563) (lf 1294343) (lf 855787294299766820) (lf 12013756563)) (node (lf 101717107859607) (lf 1026943870946803808) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853147) (lf 9298167932724164952142) (lf 14832853147) (lf 14832853147)) (node (lf 17248985321) (lf 140754334449752) (lf 17248985321) (lf 17248985321))) (node (node (lf 14698373275) (lf 125353386082356) (lf 972880885953790008) (lf 14698373275)) (node (lf 175926021652528) (lf 16107044948) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859747) (lf 124809066274904) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 1153011674090078222) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3506491) (lf 1153012774138593302) (lf 172037)) (node (lf 10773348927599102173188) (lf 1135024762902249558) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14698504387) (lf 7600977392753112088630) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1022421579755667488) (lf 2056363) (lf 2056363))) (node (node (lf 1187981) (lf 3424615) (lf 6789194540624220913696) (lf 1187981)) (node (lf 1062952877965000868) (lf 981884784928833590) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12544308436063486623812) (lf 9298086866831360507980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 104466221916222) (lf 2056437) (lf 2056437))) (node (node (lf 100615985504407) (lf 131951999639664) (lf 7969786164642314584102) (lf 100615985504407)) (node (lf 31339772813353) (lf 14362001460) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114603739) (lf 1080987063388209236) (lf 17114603739) (lf 17114603739)) (node (lf 2056315) (lf 6493929530858903093260) (lf 2056315) (lf 2056315))) (node (node (lf 12684894357) (lf 1035927978913873974) (lf 882809993186279486) (lf 12684894357)) (node (lf 55530505150531) (lf 126458870415456) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 1044959917515800588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 1153030365788028942) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3227975) (lf 891795194960723990) (lf 204807)) (node (lf 1035927981128999046) (lf 1144037459110920199) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990904631520952460) (lf 8855446061760190873654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980484301) (lf 1130507971080994852) (lf 16980484301) (lf 16980484301))) (node (node (lf 927828394254614662) (lf 3457393) (lf 103364831084576) (lf 927828394254614662)) (node (lf 3557187603) (lf 927853684028194892) (lf 3557187603) (lf 3557187603)) (node (lf 14564384919) (lf 9371927886321861476428) (lf 14564384919) (lf 14564384919)) (node (lf 8389566565) (lf 17181728956) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 13825064967) (lf 8560262118987189125158) (lf 3825410069)) (node (lf 105016045559963) (lf 113262180548666) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114521759) (lf 9298185951520720978006) (lf 17114521759) (lf 17114521759)) (node (lf 141304224719069) (lf 1153018271025725452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357615247) (lf 1135009369000722439) (lf 120960776110168) (lf 88521357615247)) (node (lf 56630687948871) (lf 1026920777309929524) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 1022418280415428628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326229) (lf 6493974571253223391252) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3342673) (lf 6789194537325686030362) (lf 1187973)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 8043708259921224646714) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341966) (lf 124805710479398) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11879456909) (lf 3441021) (lf 120957017128992) (lf 11879456909)) (node (lf 31339772796951) (lf 117658348077140) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691760790363645214744) (lf 1135020364117213262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089207) (lf 140754334285892) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 15436144742) (lf 990896383437815856) (lf 1269787)) (node (lf 8523341879) (lf 138552156323916) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 9372026973210245202010) (lf 17248821465) (lf 17248821465)) (node (lf 17249067247) (lf 1153040261258608652) (lf 17249067247) (lf 17249067247))) (node (node (lf 10671546511) (lf 1135019265344110668) (lf 8560181070686570725444) (lf 10671546511)) (node (lf 8486466157489704943750) (lf 1026933971449659444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 103364160151574) (lf 16175145189) (lf 16175145189)) (node (lf 3359011) (lf 1153018271562596372) (lf 3359011) (lf 3359011)))))))
set_option maxRecDepth 524288 in
private def p38319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5942b88073093631ce63987b699d7111467581c71ca133ae20881650ae2140c24d889318e723c443d48459b863c5c3a5863d0e9e118477f844b19d631cc677837d108a4c424f8cf170c7a012c02284611dfe370c22589f0a6eb18cc34d480791e2201a9b9ca6b14de024a9b8c6cf0c661afc2ff869d055216ea533cb270e96365c3a78caf06fa1d346ba873f0d8e1afc9b987350bf2364c33686f314ce348c215877b121623f444e923b1a89299e9b886330d8e1afc9b987370e6a182c30485f90d4229a4533937526ef0b4c049537594d21d3431e86330a1a14247928203039e14e423d8461075e0fea9b9c6330d420b2419d874b1b2e1d3c657837d0e9a35d4319869b0bf2364c3368779108b21141cf53718e96365c3a78caf26df0df4778536d82f6024a3a9d23d0dc2184c3a9536b89520edc1fb536986720cc408c816d02954d9e9a2852b0c8612c42578297052600e29b2c19324870dc4921536385d60ba497c48419082212c45253618e961c1c33c8788a4cf499c44d535f851a08da3bcc7450ef14d760808218911723cc445535b909621029acc8e111814b263a3838125911de61be8778a6af0fd42ec4775920e20dc3a187750d660d529aac8ab0ae94d4e93588f8a6a31d1c1bd92c8a69f128c289534d87be3c229a5c8fd11554b3e2c992cea6931bcc3368772a68f03ec06c53458c721b54295534387be1722994c7b126514d06218845ca67f107c04952fb8e9e48cc1b6923505d20bac97d47eb91ea1faa99ec7fb26774ae403952338e9e190414c829b246520be478882e9067229c41953398caa1a6a469c6690ee518964698624a66f195c99ac43b262d4cce3a086f50eed1eae3d588faa5bf1d14214864f25bd4cc60c9931aa65b198c996532f852a0dc4996c0c305854cae484889aa6531d1428b85150c364bba993c7430ef14c963388778a64723ec47e884690df499c43748af8dee1dda3d8c741120e242c3d887ab11f2227499147ad8f5a22ba991c5170a2a184c3558752a64304640a8531f8cd24c7637b877289ab13d426a531b8e9e0b8c1c18368a6331c4419c53178cee190a98ac43d087200e2989c7430ea64b54988c7430de619b43ba45cd8b261732987c59b0cf60fd438685dea61b10c4971530b8c9e1d76370875ca61309f413b85ba919f1ec44678624a60f166c2cf825a91471eb445152e18e9e4b82982c64f26071d0c97f8753260323e43d8889b120e212297fc42b0ce21d0c35386ab0ee6499428952fd91fa227297dc441087e00e297cc437086600e297bc77324cb499444e52f5815a0ee40908038a5e70dcc33082bea5e34b4c48652ef8d621dca976c59d0b3e00e2975c6f50ee521ae48081a391c221aa0d0c1a1034600e2974c68925cf23ec47e88daa5cb48dc46c52e38cc64a5a970c3750edd4b7e48587ab113a241c3d888f90ea61aac28952dd8cd24b6e3a18774a5b3166432e9296a5af030c16052d5a57e241a969c8f3117d4b461b8836691a3234431252cf87be1732966c0ff05a94b2e06182c4a5930b841aa52c7893e134a3b9c7430ee54b1628984512587226c4848866a583226c95fc90911f14af60888132a577016c12c52b991ae1ee295bc3af07f1173e02d85cf04b54ad60248277044a091a959c31b06994ac602d827904b14abe3eb818b91ee1fda0c4c18b001e0622956c117022a1b6a032c06900ca026405952ab82921c440a550fd8b061a82177d00b05de467a87cc4d709ba1b6a87bd0f721f2101487e52a9a55242fc13a90caa55309c413990d6a54f048429284b2a1ef101c20890f6a54b011c0b98092a517174c20d928aa547166c2ea8642a54301741da843107ed4a7e02d829304b54a7694b86430e9a069a94dc27904ee0afa238c471076a0fda94cc47124614a5e3a782950c854a560bd8421251d4a4e009800109720f0a945c05b25154a46139826f21514a3e02d827b01254a3621a8642a517097401b83fa89d713ac27286daa513017420d8092a21344243429100a50f1e0c85952858f063fb2941c59b0e961c1c36d480591ee201293fc27724fd4a060bb8218a4ff016c112825ca4fb016c13c825ea4f7004c003800100e60f843d9885b91ea216a93cc7b124ef23e43ad5275852a0b140dc836ca4e71d2432c86ef0ed149c6938875b11f21ec441b88e506aa188435d52718c22185435d835511d223cc41d526f810e143a46ac86d0c4a1eb446a526d893e13d4269526b921220da934d2510ae5499e48488a8a4cb1eac485526388fa109c2285261867a0e82262c5910c9a0f0426282f30b59497e44d84a107821ec444084bea4bb1d2433083770dd61da292dc4f50ae549662cc85b8a4af1f9447887cca4ab1c4436d48498e8619c421587730d62144a3d7c7af1091494e20e8732a4a348dc454524b8eb218541aa48398e8649421acc74324961ec447c835910721eac48592518eee1de4353860f0ea90d661ab86ad06b1493e485924d91fa20e2925c743106e241c1ab86b30eed492616d8354a48f11f42b9435986b218543aa52458e86226c44e87b10f5623e448587530c1e1dca921c29506d549061718392a47f189448588d191fa234291ec745247712842895239875e105c37683d6908b211491bc909120d48d629586d906d948ce29584af096200e2918c3b507fd48be21383df08d9) (ReplayFast.packedGroup 6 0x69a812c985274e169c73782c906f2192c02386e30e824e7c8125279a4f220da9d3ce6f05920de4325804700961b8c3a09019273f1d54179939b920a1ebc1cf538198e629ea9bac4b9273d3c7e17686da9e2f098c7424f0ba73601ca77fc073273602e2778c04500920a5439f4e898cea1e22737c04500921a7431b82c098e719cc34d49fd8ce6176a4fbc6770d35226e44d8909115215ca4e5d2c3089922fe38185050e651ff62cc87fc908b22fc47988728ffb1bb42ff85b88e7f0dc4162421b84361cfc022804b0c7a11843fe89fc8e7f086c022804b26ea17e42f088450e961cfc31e874f0c961b7c2308c730ffa27dc4e5837d262531ce36f864b0b22280451683c10eb64dec2d4489d91c222e23fecf171dfe112c6e147c98cda17223dbc8f10f6e01ca3e0c87f041a210c3fe46c789321afe639807284374e9c35f86c727024dd430586330d42211444e8e89275617e43408f171ca21f0439887c9012614240b781751bee3c7c7858405007e38440288ebd02c63c5c07986330d423bc410d93ad1cde09b41798e7980e639e411b53ad85523b8a9d4c5ab0eaa4dee45b88f311fd3c7e1fd80371de33af43a586d30d8e1d3c12d8335071a224e1cc8ef08f933af40b18f1701e6021c07f80fb1b86374c04b804f01921f2447a87f526f608323e0cf170d7e1b1c9d58e5101e61cdc78f841102ca15c424c887b10ee21e447888f511ee224c3e487c10a06140426393a907f60ebc77f8043078212e46fb8f25254a072c07d8dc31ba6025c05a53a99e1601542668e1102da024c07f80fb1b86374c04b80c8a74f1afc363938126ea182c31986a1108a227474493ab0bf21a042348f171ca203cc9d687371e3e10440b28571275e0ff49d38f0b01f6015404992a502da37dc9d48e10a75f3c5c78f841108d21b4436384c70a02224c478887b09364ebc9d384f101f64ec60b68092a75f4adc77f844b1b863c940e78ee2a75b4eb4284809301f6136c9d353ad88d21d343a583fd274e03ec049850d0ac54dbe9b78500a75727844e18736a753041c26685010272223e44787e191ea1f829d2c50d01254e8e9ac88a0938705dc4e14e898c66192c31e805700ba11ec744873127464e9c9d248e791fa239c35d53a79e2e3c2c2358dd2a74b1b4402c805d0d8e13c45038f1f099a3c2a9d1c0591c213a2631e80570c66017423d805b00b21d343a586d30d8e0cd49d18e111d120c1475e4e8980b63a229d1c9b713664c0c4e347b98f7201ca91dc20d24761f929d0c4cd12d94e7e9cf812d11221f5e47b87d6a73f1034281539d80e602cc9cdc8c10f694e660838138913b18cc44e86a0a72f05bc0a4418b83161f029cac37d17ad4e4e1bd8c68a7231bcc37d8c68a71f0c3c486882991e620a29c6c6e711d323cc47486ba903f23f440f538b91e2224a9c2c7f5270723d43e4536f912648ee47887f8913b4dd49c0874b0d8e1d3c35f889d0e6e48ec9b7834b18760e347784c3b86fa0dfc61d477b8de619b427883dd0ef64bc42e4536f8c160b4c4c38092913b227491dc74b17ad22769c2889c98c321e4460c8f70f8122763a6874f113a328c527923a913b4dd439885f90c161784422859127021cfc36986c70e9e22746558d890cda1bcc9b7850902de35646a084a30dca0df43bd890f121a238447988c111d2172c35d824905c20cd4630536f94b64dda44ed3750e6217e430593810e7e1b4c363863d0c661d3c44e89e126de39449bdd3831dc54dbe9ba85f90e9e18cc31e86c70da61cfc4228731113a48ec4ee93810c1627842d0874d0e961a04284856308d23c5c7288f2501e64dec771523ba6de4e0442285a126ea182c91d85f90e9a1d2c31e863304b600dc9c5850901260f5c07f84610a723c929c5c5630ace0fec101847aa4771cc43a6874b0da61b1c3a7837d1de248ec2b38201066a0e3291dc5090a1e0e341c88147066927860bc89c38202024a44ec05900ae016c02e89e114f20cd423d866d0de6270c50a838108561dec48588fd113a48ec51453898bfe1a6a9c0c63326fb182434d5371817e0b0a422c8451dc527c60bd8734908b1b1c35f88450e6e4df44f881791ca127c69be86bf0d8e211439a86090c164dc4728863d0c661a8478b89f10202024c94480571e1611ec6e9846b14194df635f86c7108a1cd430487371d7a058c9be8f1701e64e242829380a7134e14287538787be28329c2c5791e494e0e78b80f31d7a058c35f86c70e6a182439b856f27033c943a685390a1e11140e781cd0376131c26f8dc31bee38bc708803d0132042402880b502724dfe3e088f70fc54df635f86c7108a1cd4304873726e21a04040850d0a1205d46fb803f0e9a1d2c78b80f31e4a4dec2348562a6f73c5c3a6863d0a7206ec22281cf1c5e370c230809907ae02d41d787c11e1623dc2028879092d4de61de84be948b291c522809299d71d2c3a7838d19d54ae603982391cf320143da4ceb84be39e2422d3750bf218249b8884519d63a9c4f882d3055239bc1318e89251e0d2c93e4ceb84ca09ac74492b51cdd211631988450d411ee63dc812d11ae1f6a533c50300e64ae444a4845908a073c7924845a6e24dd44f887311e3e3c5c20882c90bf2182419d8a670e7e18f43408dc3007a03bc42283db088a118c67586e107ae1d5c1d788fb1e1623f402a8847074e)) (q (ReplayFast.packedGroup 6 0x1f3e46b87ce90fb235c43e486191ae21823d1c8f10f45217e47888c690a723c4429481191e220423f2c8f10fc91f6647887d8909723c442f482590962092446c8b11119221e458888690db22c4436462591c218921d6c8e10759088e4708222914f238446f482191e62082441c8f31105216647988b69087210c42c48999086233243fc84311312196421887e90a3210c432484d914e232a40dc8a71035205645388149017229c40547a191ee1e8240cc8f710a11fb647b87ec8f3f23d43cf480d91ea203235dc8ef0d75200647686ba8fff23ac35d47bd91ca1aea1d6c84d07590a4640c82908447200411147bb8ffe088a039c7bd00e51ed63dd80728f671ed403947a98f6601ca00dc7a900351e963d2801a8f4f1e9c00d47a38f46006a3d0c7a100354f4e1e0864d0dca114c05882c5046216b2992c74326490d563a3835486af1d1c1ab435b8e8e0d6a3acc7410eb1145e3a285168a271d1428945158e8a145228cc7450a3116ae2c885aa8b5b16442d653b780ba4eda9d3c657274d4e5e02c9396906f1d2c41b4e898e963a229a3c057268d4f4632a88b8a65f198c997421b8e92086a9b5c05d26d5490e3a79242a6cb1d3c9b252ab80b24aaa2e7c2790b9d4f3e13b92baa613166498452bd808e4af295bc05d256d4bce14a92f2a643016499053cd8ce24baa94cc05d253111c602e8470a51709f4945425b80b6096a12ec05b04b90fee02e83fa87ff01741ff43f980ba0fe21fbc05d07ed0ff602e83fca463017491847898e961e2212fc05b04bd0dbe3a7836e8a571d34295476b8e921daa117c59f045d0eee2ce83ba81b7015c06d40df80ae037a2efc59b0bbd052e02c814a829b01640a6415180b205420a7c059029d037602b80dc81af015c06b40d980ae0362099c0470265052602c81488b7716642dd45dd8b3617722edc59b0bb517662cd85d8848f012412343d580960f521e9c04b07a50f6602583d887af012c1eb43db80960f6a1b3c74f06cd0da63a7836886d71d3c1b5436d8e9e0db22dec5990b7916fe2cc85be8edf1d243b7476d8e921db23b4c7490ed11d9e3a48766a75f1d049d7512f809244ba3fec6510ff94d163a69344a60f016c9835239809648e23cfc79f00354f2e2c0850e893311a424c53c981ae029c9e3c0a90c850ede1fd859d076e1b6a9e2c6db02464efa9e1c4ab095a00e29e0d0e723ba15c48f153bf8c764efa9bac16100864dd29dfc639015e4bb29dec33104020cd29ddd13b22c60c1482153b9a1ce468c1ce917a8b9719b42e553b7876a0fe29dac6c10d921cca95fc6ed0b3216ec39a8281257d4ece37685ff0e654ebe3a287431b014d5e38186770b3617e49ab53ad8b3e18ec12382c0a75716442c98d92a753109c23e846ea74f0b4c45c4d638de61bd46b15277869649da2dcc6ed24a616e239ec66d179d1cee39d86bd0e7910f69d2858c81ab10f406a80aea74b142c9d2539f82de05b439b534b8d9a1b1495fc7330e6a49e60bd834ca4ef0d2404952498e0a182c1a48734a25f01ec0148246a1fb016402d8338827f1c141a5813f06653fd633b937c9cdf1d0493c48fba69623ea4fec741257d241e48489072621276636f864b0e8249da4dec6df0c961d563a087548687166c1a148378dfe3a22040d12520220bcc8d1401d92963bc400e859b130a012c3fe821b137a020441b49bd930a1b8c778801d0d92166c02587fd043625e44be864b273e26247448389123926ee215923c84b3011402482c4803b00744a540758dfa49c200ec98500961ff403a80210106007412c8343137a2762040c7710102020c1a6838d0dc64b444dd833d235526f63718979129e25f4325837f262526ee4dd89bd0c964c4a4ecc0750106008400e82590686086c778883793121bfc744838b0abe158403a808500460fec0408083069a253c4be896912ba0cf41ef91b28eaf1d043ab43438bf21c044fe401d80961ff41a1801d1de225e410389850c961b8c3a0804500924b449cf875511f223ec48488fd106e211c1d182c905821d6c145924913b1007610d83431de21c144c4808100fe011c022801f003a008c02586751d1207bc10c853f21fa15f42a481a708ce07642218975853e190a1a1c04b0ffa0d0c4bc48b98cee1a823adc5f90ce61a721a1c9850eb63bc44ba92d10c9616443718741008e011401d804900961a049cf90b3225e3fd47a8875502ba03ac48088fb11c223f445c88470b5617842078e6f05920e7c1a185ef118e232c47888a70f861eec059800700e525d64c2875b1312192c2c886e30e8225d42f093a892eb19d434d475b930a086c3ad8974a703128c28a49758e0a4e9c4ba93810bf225f295fc7550eeb4afc3ba538180964e0496893aaa7033a249c05025a04a47229d5d1fb0b4e47b243ac8e110e94e9e3828e890c961b8c4ba8989273f4c4c968c37d12a540962d391be92eb0b8c14a92d08eb740942fc897d204a0de44c2864b0dc6086c9898ef1131219d41c4939f0eb60a7c350475b803a01fc03a80d70cea17841bc82350c9616443718741008e011401d80490582190c16493a703a61d6c48088fb11c223f445c88470b524eac9d689751e7a3e1c942901f01d6112c027820908163bfa9d6c2f3073d4eae28e801d004615242998442a74f007c00e8527034d4e7e0238045003e00740ed81d10a3e) (q (ReplayFast.packedGroup 6 0x36aa9ec41121d154ee3f195398fae04b2a9bc00f016954d60839533825a1f54a98c7e111c954be40587dcaa5b0ebc93a85f507ad548604b9520aa5723043e555298cba190c15285baa9af04aca6b8138aa430324a9087caaa4f1cac8785525821a061c09c87e50fdd548e2d883d6aa43230405a551f813202cc0c387eb0f7d547605080f701b1546e36b86c90669546635786b72a2f4b6c927d24f06a9545613f8246aa274ba43aa551185b20cf417b550f8e0a0cc2a86c1ef2a170404940533f80964cfa363c4110ae203cc36340d381a60e42a84c4312a0f14cca2355058946127c69c55038c1e4b6aa80d37b0b5153fe3598354a9fb043409b54fb81ce039486354f9813a03227cac0f301d23e52a7bc03f008601047f854f588223c42a79c31b029d53c63da884d0be153be04380d6a4eb105c93a54ed843a08daa75c6e3183553a636f9312a9cf012c0228460a9cb4c9c9288576a9c70a541b554e18d8a0db2a6fc49f098153760b5814ea9b703e406e54d98256535e3eb87e2a9ab208417c54d385b2521aa58c26f267552be1718385295e52c2a68c36906d61b3431b8788a9371934a4d54cf8f8a1f6aa66c2db06ad532e04382d4a99310a422954c7a676531a447c88f09fd531e44a84fea98b1bac39954c38cc20dcc3b454c18dea1dda630cc61016952fe3278758a97b04640a554bb8d62186c289430f867a0b6418754b9852a0dc41b354b79222240c41c54b58d4e1d52a59cc8508fa31d2a58c70b070a1e22a57c63706dd52b63308768a9570b8c36d543989e650e2a54c67b0e1a0fd42ec54a79146529648194a38dc21d5aa50c2e504b5527e30a8754a93b128428a549b878216b2601cbf108fa300aa4cc27f05a9525e98a8642a92b1d5496a8776a9271c3436d54378dda50daa48c61f0a25523e0508038a91b1c042ef548b85b21b8ca43548982d20522a43c5930df623a214dc29b06d5521622c8642a9071b8c3ab54818c221d52a3fc1512642046c1b4547d8f7a23e2a3dc7b70f99135624f84d4a8f31904161547782de053aa3ac8250d7551ce2188564a8e309ec12f546f8d7a1b143c4863706cd51b630b8772a8070dc4a01546b856e190aa34c16b0291519e32e85bea8cb196c1eb54638dc24f7c960924aa8c3067c97d545f886a511aa2ec19f28a9516e33083770edd516637a84f50eee49442ba5457852a0d9aa2ac4350a5e14aaa29c6e109ea1d5ca28c8fb0ae91afe35f8496a89f1b7c3aa544d8a6e1dbaa25c0a701bd50ee250943aa86f1c04a1b54418dc21bd427a94410ae951261d983d2a88f198c0618462a48b491428986130c3651163aa92d50ee5510e37488e8a8771b843a992450a26242ca1d5441915622a43d59237287f1d543078772a87b48dc289943b8c361dcaa1cc5e10e6550de2fa94338bb21774313930928664aeaa1ad2d50ea950ce11285baa8630b6ca15542f875e0fdaa16d3df08fa4f269e48902a8571d54a14d35306ad509e32684f50dca127ca12c3c1097e11340d18884911b223440054238cf21c1c20c84210bb1508629a8766a83f440487d846b1f39507613e92baa83705cc1a65419a5fa144aa0bc3c3108601caa0ac6590dde1d9aa09c8f508f5440e88190fb099a40ca2dcc6050b710f4632d83d124b15046473890aa7d719649f5540f87824fdaa06c0a501ad502e08c940982da0522a03c6eb27595016144860ca8070a541b6535589ea1d4c9aa5401850a0d329ffc4d31116227a9fec2690f6d4fee9ec8516a7f3029406f52a78c9a4a9a9fbd34f24954fd648592fd24951d4e97e87ab0ea54fce1e084f5093e1b9425f53f18f421f2a9f7c13b27db1f843d453eb8dde49629f4c5350ed54f9e05280d8a4cf499c2ba53e58b524f8e25f888711754f862988766a7bf193c3aa53dda5821d5a475c47d11d54f6e327939927b34b043aa53d790ea22829eac5370cbe1db29e4c7ad0ae54eb632f85370ecd4e6625193818852144a9b4c6eb0e694d9e143860ca6bf10ac289534f897e4d0e441889ea59723e4962d32b24794ace3279312a54f0f042d4487390e6222c269529381f6037293ac3af07f549c64518512a49710a491e477b8e861dea91ac03d1dfd48be3a6936693871d1496249098e9e49d247ec74124e123de3a0924a898b1b9c26248f580ae4f22479c599275923c687e93688ea71d043a945b98b3216e2477c6f9268523b63a7923491d719bc91745cb8b26172a472c05127311f262c987c891c30a144e148df8e864e0246bc04126bd23363a2934e919705b495948c98cc64b2a457c743115d231e2069292916f135c95345a98b2216a2095c03f025517262c985c8847b010411e4239808208e211dc041047508de0208236878b010c1e243c380860f0a1e3c043078d02de01e80b6816700f405940b5807a02d205cc03d017104ee028813a8273014409c413d80a204f209bc051026d04be01f812e818f013c06340c9809e0322066c04f0199032e02780ca849f014c127425180a60942126c0530499095602982548793010c1e4423f808208fa129c05304a504b601f812c87c701541f143e580aa0f921f0c05507c10f9e02a83e68eef1d0c3bb48b591fa22d23dec9090f791eee48487ba9113242444447a591ae1e9242ac8d710a9204e46b88129013235c40447c591ae1f12458c8d71191) (ReplayFast.packedGroup 6 0x4b2b3bc0f70142035ab3ac0eb2ce7026405956718b32167ca8a566f81ea039c6e6566d860a2f6ab35cde305e6396ab34cecf0ae23b4ab33c26f04d2394ab32c04300823982b31c413081e3bd2b30c21d1cf1597e07580f31b7155263db87b30f861f5caa4565d88b60f62b2dc03f008637a2b2cc0fb05a9595e78885711e35595605080da9d3f1a14ac14e719ce23a7c1328e849ce309cc1348e70ac5b1064b1656539bde15c46f6565182124dd274ecf0f0d0a3a727ddc07f1f75593e07580990166062e0c5820cac9b16642cf961cac9749ac40e56499d663ac42258daeac8f169c721564582ae04e2b21c8550fcd381602a80511c095906725963f9e1e15c478c563d8b32167c1418246a7cb19341e093e4ac7712341e08ef4ac733bf425c8f1cac6f390c25c8e48ac6b0b4c35056338b3216741eb56318b32166ca0293672c2158be42687b4ac5b166c2ce84db07f558ae78e8f150ae2393ab14c5e31e4d3ae67358df305e63ae2b13c5990b36351c6a785e31a950d5e485924d06ad58962cc859b00fa01ec30656239cae169c75856219c963adc1ce8e9cac3f05ec049828505020b02b0ec281048d586e37385a705ed586671b8e3105e6375ab08ce4f1d760e74751560f84f2096ab06c289069958162cc859b011e02343064fbb8112040407e88f29ba70ddc377876e833306740cc8038911f0d3417e888f0275175602885d51f1d374695a899d8cba49624c9c16f09c605322eac0531f46175418f8fad1ba201547df92bd1f0e264c7e392390dda1c947de92b5133a3f2a4c9d2bd1f0e014c7d185d5063e3eb46e889930972374c7de499380a63e8c4c982f31f3e1bb495a4dd39ba2015491c8fbe8bab01547df84ed0ba9287e1d783d68bab37440298fa300aa3efc9458fcb1ba63f1c50f808f0122053401981110baa097250fcdd31f8e01547df80531f464a2c7e58a1f2c22053250fcdd100aa3efc01a803302220fec2eacf8700aa3efc0298fa30baa1af491c86ed2c0a3ef47cf84b90b4e287a6e9c0551f7e014c7d1928b1f9637440b7814d022248e439486ed1f0e3ef47d692b5133b3e7c17985a7133937460298fa300aa3efc6e98dd11f7605bc27184192c1a053401a95a50bae0feab06c059065a0ca418f87350ba60eda7ddd60d1f3a014c7d180551f7e583cb0480531f4601547df8dd31ba23eec01a803302360974277809107f53eee0b580531f4601547df8dd31ba205340a484ef03ce08b47dd825d04f209ec7d483971f59583e029960f1f45585e33b82d4ac1b01547df8dd31ba2585c277960d00aa3efc02996091f4513be27484ef0db5585e0298fa32c2e01547df8329045a582412e561784f209ecb0acfa9073a3eb2b09c7f70fae04aab06c0531f4601547df960f25165834b08c16d0e75583e196831f0e6d58360a6928b00661cecb05c27b04b958262e985d70e6554f6955953d02914af60b492bcac0f09e414385dcac0b091c95a82830bb5580e174829906cd58062ef941d0bb157fe246848516e557f633182c4abf703fc23055f98e2e1c8c36d52fb833e14bc97d55f781f250322d4c3c10b5157d637b92daabe700cc12355f18dd6530aaf7c6730bf21a6aaf6c1fb0ad157ae3e787f0abd31c1419952458dea128c92246a58946578a351c6a50c4e1a8a477c59311dd579e0b5814aabcb1b6428d852524660dbaaf1c7552bc34b049af489b91364d7aaefc2d90dfa1ef2aeed0c721d20e5c86955db82da053aaecc901114e1a1aaebc52525f5575638294aaaba7109c23654ab8e9e52aaae8c25b0661573e96d861d06a95736171836698e717cc6395475aa220b64a3a55cb913a22822d4c5a9089a22ee43688baa4a70f6c20f9252ab93107c1ed55c78bea1ce2ae2d35f2b87228c481875891c721b447155c18cd219242468686ab7f1c3c36d55bd844a4aeaaddc435087e0f5245ac8b511b556e691b92daab6f1b2c39c55b5833e56ce2549454864f56b40b7814b272e136419395aaab63052c1c4814cab5f182c00e8092ab5b046c08e95ab8e4a1c6436d55a985e608daad3c14d2b4b047408d86daab47005c007846b01920f843e9c8510fa55686017959f81f256760f280d6ab3756243d4559982de138c0a555978972041c09755958c4e18d42305593a91a1832233c4670c5a117a3e0c0f30f821252ac8c2e50699563e174829906d9563632e85baab171fe410655898fc204da2e8c03d01de1ea2270c5d109c20feaac3c8510fd1561625c83ab0785560e3da881b059d5556aaa8802ab030f0cabfc8430f8d55f6a65850eaaf70244046850ea9970234a655579826e0054126556daada04b2abbc7cb118202caabac2d5050a0a1c39d5573850a0b52a2fc52f28bd55c620d83fcaadf189c31a8462aadb210c3ef556b8212547aab4c1c30581559e0e681cb0589544e3239512aacb10243db556381220b52991d26126465586323955f8dc61d52aaec62d0c820afa19bc26d008201440ac933a865f0cdc366832eaab7058408384cd0275556626d850eaaaf198c2325555901a093aaa5c7d90f99549ea93954aaaa7047c36d5551820e04b2aa7c229048d55362d98246aa9743bc20990e8aa9304ac00780b2aa8f54bc11b55458dda16eaaa1c323062e1b6aa9ec3290db5549ea9e952721d555062da83d6aa7f042409640a7814e)))) (q (q (ReplayFast.packedGroup 6 0x190ab09d61322e2590c8b7841b1ff60554028803f0642009cb6f9727010e03843d487b70fc21f0c398972121825ad407c8f5922e65aec7d2572782aa014401f8321003e4a24b9887e72e4e4ceab98c179218205ecb90c105026a591409b84c705fa4a2c9dd56dfac2645c4b21916f1ff6055402881350642041400f917509725b7cb90928902fa5cbe3dc97252e5b07148bb5725ae563d62b90c4b902aa0144190810501c21ee2b6fc15500a20c8408287b9003e038494481772e49584e7fd80352dbe584c8ba97212e355cae0779172ae4305540828033075612e412385a1078e213c3f096acac275b7cb0982fd026a00cc3989720ae530bf409a8027003e00cc070809302f65c8695d93baadbf100cb21916eac273fec0aa803f2c2645d421087312e4245dc2bc850f02f25b7ab93c1792e4b4304b91c0f322e55c86210805106420414013801f098e04ec3f3933b01c214240495587ab0e0f92b21c0352a81584e01980352e36590c2d0824686430c848b1826722760984019961304b55c3692b8136ac8712e41d5955b2c860f1ab09c32122c609b4888827522f200cc13085f5048d56fe0bc96b4aa9b00cc95d825b05ce56faa9cc4ff2a722242190c3210e5a45ea447c5d304b90c861908261006645e4134970e8b63584c1064321805a009c00f8033006a3a3c74982e72e1a4444131826f227645e419085b10ba65c649e187270db516c6b86911104c644ec190826f22f20b9c17e954d208601c40368261020a3a3c749917106961c9c39892ad22ea3fec266888f2ab612e43f1916f118201a401a8e8f1d26107c1eb83d30b62111436d8121210245dcb8fc45b2dee3d62b8ec41f07ad5c36382970cae3755048b7571988360feab86ce931d1e0b9cb8686db006609843768246ae1b0bf409090812e1a5c56b8a9174ae2f267412357158e5e45eab86c06d2a9a410c08281370fc21fd43f188c100d245dcb8690c1041a5c462b89172ae1b01940e28f58aa9b09847478e932e225c348b1831f064644ec134826322f25534888570dae223a3c749826704da09d489d911122f20cb4b86571184c25c448b1971382da0d32b88c2610066099cb87d2bb22755c362d995a4ae171ca4ad257098ae24abaaa6c0332a9a5692b83c25d22755c1604b80b2ae0712e4b80c3d322dd5bfe1d7841707a55bf620e850eadf707048bb56b981de5ae2b7cc58322f55bde04c80b4adeb10141f0523b82ae48ec09c56f382f25bc607c8218acff14442b2553b82aa54ecb3f56ef863e5bb613d834cadd70774a5e56e9883a024ab73c1e304315b9604b80e301915b8ead2814a906f1e3c41b56e18e625b7e39593b8adbb10641fb56b783e25ada18ec31d06261b6a4a3c283251125164a389450125559602a9564adb7007c0138092adb308a417656c783ea5b1ab6bd5a52d515b561d883d4ada7239c45e85ccada3116c1e956cf8e061c041fd56cd875e49d41fb96cb8cf6176ab64c15d2a7d5b1e26f96b6ad8b16d41ea5541883e5502b61c46b01915b0619592b08f7300fc3dc56bf807e058420887b8ad7b07dca0656bb812e5ae622580b4ac6b195cb1a56b782de52f2b5ac04501fa024a630c40b01d2112c04b8c61092d5ace3f887c501695ac61d983d893ef19444fb56af83ea52f2b56c4cd02715aae08482f3025516ce2d992b4ad5305bc26f814aad4f014c20485c70f6a205412856a5806e00cc1eb808f02655a8e045808907ae5a8601b8246ad3f01040ad8051082a52c2b4ec157021a48ec09b44e789ce04740a5569b82324e5ab4cc47707ed49be045926ead2f096c01780d6ad2b098c10e823aad270a2414085baad2311dc9f3553582aa54d2957c20d255e04b2b47c41708ee50bab44c09d018d5a1e1cc8ec0a5374a6c12d56639d1e0e74755563b9b7215c46dd54ed9dd615c477352b9814a4bb272dce270ae238925f3c63b2d0d163eb4486610d820ddc3b4878b0f2a1e5c31d876f0a6e14c4b47858f2ce20b125f0c05900b6546a5efc47d1137128444d4bdd8942121444d4bd980ee0b5255acab515ba0dec5654ab586fa0dfc55a458f8b3216741ec968f0c76096436a86d7037202ec0e582ab28064ae4b488bd925da048c2c7828502da598c1a64bd98b3216741ec8995133e26944cd963b131d163e6f1815d00b24bb4082812b0fb62024b49858f1e2e39d4a768e5a8b1f163c2cc859b0e562f64b348be7184630ac6128c0d18321d1c1c082e126221bdc37284a128212f662cc859d07b22f7c5ed8be117b258ec5ee569380b24bb436b86c90662050c1c856918dae18ec12c86d50b36167c02d929b04ba4bb40919663828605142b352b9855618ec12c86d50dae166c2cf966b050a1cb495c805b04ba0c7cb31566bacd63aaa95cc2ab25715a3e31d82590d921b5436b85990b3e1b0416182bf037202ec0e5964d2c7a091c897873901220234976850f09be048ab44d6890cc20ddc360876f0c760714b43568d8d0a391ab45cdd702c23922b44c3771c755a1e162967105855a1607a8e46ad07112c07780b8ad030554b3fc107026d4efe36486d7067243f40a193beacfb1f0c10487b6accf169c72d566382464bb2b2dd6631df6102c7884f17acce3c5c73552b9acb63b6c72d8de31d8e39d476796672cc605742d38053043a03cc95c567b82ca05746f756798fb6) (q (ReplayFast.packedGroup 6 0x45c27080f306421ea4b83917102264204b6d8f59004e007c07b970f22ea05d4b90c41901255c3e19083070222410c44690c1006a045408b84e102ae0144079933b0ff65c2e2b8820cae0f0c1c0889043020a22348608157022642043f0813705fa4e0c42d96e122f20c8401a8115022e1384b6d8f5901e6009c00f80332d5a5c1c8ba81752d863e9407b8093083a45bc1d583e308d25474101916d06125c3ab61c09d2d855b8601a8307022a045c270888d218203cc088904302ae014419081051d1e3a4cb8587a90fc25b848b896ad2e415c2e01a8043008245bcaa09110adc3106c0828321060e044c8408111208622348608035022a045c27096db1eb203cc0ab802700664e0c3f0813702720bf4263888f07ee4eec23492a529f203dc7d244e18802104c202917909c245c2b6dc03d01e6055c02896d38f66548e460967489c33a3c749840b082245bc8ba952309c21b6aa99c71d0e524ab2446d6fb060d1f7617e9706860f45cc18396d302d622348ba8ffb2dc212e48b787dd00aa013c8b88fa5082e03e4b6d47dd9ff60c1c08c90812da622348ba96e12a661f748bc84152e1600fc19080350f662304b92808b01fa5c0c7ac9735888a5bdab92cffb005a0c1c08c90812da622348ba96e1097245bc8bb970b0fba45e420a83212a6600fc3d4938302d6009c00f8093038a105c7ac917101325b0cb84d59d1f495b8618396d302d654cc3ee9179111a45d420a970b1ff60c840828027003e1ee40968055009e001c3ed91711f4a1f1407c8093082e45bcb5c9734ada754cc18387dd22f222348ba970b1ff643048b996d32e1245bab69c571020a4abc2b8803f06425b4c20b91712aca562ab69d1770ae2046484080352e060b1c2228f590132062e0c580b4ad6b160c10c5533a2e603cc077973521813a4625c916f22ee105c1639724860f1f748bc888d22ea1054b858ffb064204148218051060e45bc25c87b92a6613348b884b5a2e603cc07780e921823d647d2847703da5472183d0430fba45e44469175082a5c2c7fd84b5060e430420a84b500a200fc190917301e615c425dd33b112a140225ac051007e0c840828035098e13348b8841707ee5ad423487b70f7245cc43d84f52e06111424a4307ae6a5b848b88417208601443ee9179111a45d420a970b1ff600fc1908105006a0c1c8b181772db6038407c87b30f723e944609736860f45c420b8415007e0c8408280351d223a34a9c84bb096a0f5c2d0917300a203bc2e887b50fc2213409d85ed0be20bfc18283070cce5b4ab70d04300a21f748bc888d22ea1054b858ffb06425b84aad87e122ee07147ac85d122e55ce64288072adc300cc17e92bb2dc154c6a9887a8adc30bf49dd96e106995c1e2e085c72e0d5cdeb8180972e53111405a56b5ad3245cc0748fa4911b1f748bc917308265ad486080f32e5245c420c84f32e163fec01f8321006a136c1fb8469111a410c08c908108ee3e94027947b29f12236079803f064204147488e8d00a21ea499d87b90fc21f6c09586e9027204dc24f86fd09a60b644465733a6761fec1065729a2e63a3c749972920865cc68bd972f8e421c54ad2572980aa1f748bc84091ff600fcb8583212d6a430407987a90fc2041409b82fd00aa0c843ee917908125c2c7fd803f26761f6c082812b067a49e48b156b5ae161f748bc8ffb0642009c00f817922e6104cb94904300a24f2c8b8972f2d6a024c7ac80e101f217447d2938308d6025c064572f883a45bcb9b803f064255943e19177038a06bc7ac908101325ae29e5c41902f2136c9e5572982f2009c00f972922e210642718093042e143ab94c11921021f748bc917302f25c2c7fd803f0642009c00f80352e5245bc20e96b501263d6407080992aca5cae3e180b5088a0f4ab94c05502324204209803f06425cb47ac971b813203bc78596b8ae173fec0aa816102be410c8ba91632e033a3c74996438e3a5c2a419c46908d63e940ff80d88fbb3fec01387dd106605740b090c12c8645d2b70c16b02ee4eeab09c4cd2d1e45c2419c7dd1ff600d4419961322ea5b7e25c916f22ee107cb685613804e584a419c7dd004e20cc8ba9613ac865b82419c1051ff604b43ef887f1066140c2089172906720cc7fd8321020a584c3ee91770416071486047dd9ff65ccc7ac972b1ff63d643ee971b088a20cc08283210f72100401a96df2e015c6e4198105025a1f6c3e28e8f1d2602d404c90810242047cb8d9721ab5645d2b8dc1050642584eb5f91728fbb20cc7fd8321006a1f748ba8161097245bc20f83d3088a45cc0778411246920ce028973120851f76b0991111ff63a3c74987dd2b5a410a3eec42106420414019813502aa1cc48b182f302561f6c3ee8833068e0bf4b9493bb111e0cdc8b8840522e5590e21095be858f12e4b81845b22dd0af615e862f058d584e7fd96132086590c01a8e8f1d265504b90916eac873fecb0990432e665cc4b8d90c12c860c84082972eae6f03bcb9ad72d1eb15cce0b0815f22ea1cc48b15731806600d402a80532e6645c489d81450836174c1fd571b806a5c6cb989172ae6701540299171111e44eab98cffb2e125cc48ba570981e6057408284b92e115cc6b099727a0863a3c74995acae4312e4ad69174ac87590cb6f916eac27590c8b796132dbf102c8b942a5854a) (ReplayFast.packedGroup 6 0xa149b6430d91ce209c18645bb87a616ec1eb43c981de112c1e4957f01715c06048808f257600cc0a656fb80a2056c3db56f9843a08e2b0bc0910116585a9e3c0fb01b6029c9e356e98e0217629f3c1f927cd5b862da8246adbf09d4b25c1670f6d590e32b869eac27010c42987b7001a0f0aacbc0fb2819562646085d6aaa300ac1eb55478c4e18dc15f553b815a02ac3215531888a5bfa984d30904b5519633b84310caa190a9ddd64b05f106960d28038a5cf193c214844ca5571c247445177a8064a5c8b8c19b032e4bb2840c42708993fee973868a9f4b1b0c36587369d2353e4086970c9d1f244c9934c15848608ba425d46508c5117e22f84630cb6287a419d2ed24720ebc36d82e90071138607c93e6896b078c29543e78ce61a7a190c1072a750c1e0aa9550858f4aac27386da857313b40a5411f82da0c6c0a440059d1e3a4c08f9043000a5cc48ba400587ce131c425811f208604447fd803f023242040028091064200d427082b92e0613d48b9844522ee0b1c7ac80ef2dee1f0c3e387b710ca015424a830722e10ae6425811f208604447fd8005011a02241908105057245c402a87b92e4643040f48219023e410c15c9171109601540888ffb020a0c843dc97232df2430215cc84b023e410c0888ffb0642041415c84b51f4a013c3dc44b5806a001404883e7098e5a6215cc005023e410c044802d22e603cc074970921810a9615c82a487cf212c08f904302223fec01f8005064204141f3917109c230548bc827d05060a2489d911122c6014c1798833025e1f6c25a933a9067001460a917904fa44ec02983e722e220cc8ba84e11096047c82181111ff600fc08c908101220c8401a8e912dbe5c0c3d98f59088a45be46096f6982b0f9c8b884e11096047c82181111ff600fc08c9081000a02441908105006a30548ba953122de4eec13b913b00a654e474897030f6611148bb88c12e3d4eeea98916f182a45d41f3917109c2212c08f904302223fec01f8119210200140488321006a44449dd8e912e0611148bb845b1eb25bdc3e187d90f6e5aac029916304f644ea9ddcc1522ea1384425811f208604449dd8ffaaa63047c8218c1522ea04447fd84b909c2212c9ddc1052a7130562f083e722e2047c82181111ff6001404880351d1e3a4cb8084e322c60fdc1fd96cf0cf656942ed92390dda09dc8b791110b4e0bcc60a44e1823e410c08d811d006a13848b94833823e5c9a1f3c11f2086046c08e8e8f1d260f9c20384092c250f9e08f904302223fec425800507ce44ec13b911104f6458c08c90812d5602240168833023e410c0888ffb0faa216c00283e7227609ec8b1827722220bcc1f080192a8d0f9e0028089005a0f9c7d280d7023e07fc82143e7823e410c0028089005a0f9c419c83322e50f9e08f904300aa212c0888ffb007e0c841f3801927760f821f3c11f208604447fd80052a620f9c2e3917905060a24888916305e6551e425811f208604447fd8321020a551c0955531823e410c02a884b02223fec01f83212777216c3d480e922e5212e08f904302223fec7478e9302c2057c8ba964322c5047e7478e93023e05540ac815b1ff6458ca99917490571f34b44411f823e45d4415871522f520aea989163000a047c8ba8135064204147478e93109609f41418725277644449568ffb05e60d1cac4882aaaa758bc2f6484baa62212c26380050122023408f91752aa6212ca9884c7000a0244046811f22ea1c8428785812771554e39a857f0a1d54c608f971488eb0fdcb6583fa82430484aa9411f9096131c0028091006a13348b883f708ea0fec08f827b05125b3c2ed45d7812e54c208fd163109613348b88035000a0244263917308220c8402884b52dc242040898ffb007e4cec3f387db023e04841fd8135020a3a3c7498137277609dc2eb91110db60bccacb923922dd5b8642584cd22e200d40028091098e0fdc8b984112d323e9423484b500a204d4190810529f21f343f287b7026e0104888828104ee4eeaa98c0e30169212e8b9884b02aa05640ad8ffb22c645d47498e8f2a6516ee32d85ba909754c47fd884b2df64302a98c03f00a2001419080352dc22024a9887dd267645bc209917904fa0a0c144913b2222458c10e82f304761684b8e553181de3d64425972d2181212e0288321006a055c42590810242047c0898ffb007e45cc07984e12a615b863f388e4ac2745d4ad591789097212c8b9488d843a0932425c05102ae0414b2287e70fc623040028091064200d407991770fba45bcb688f592e6a0f4a3eec04308164cea002c00522e50c1e23483f6803f11a4a7c4005911a430418381112086044c8408117022a0c84082803501e61384b6d8f592e0e010c8b7800501ee007c8ba85712476131cb09401f804e007c0ba96e8800b5c1c00296e122f200d41838115022e138444690c101e6044482181570226420408280331f4a5c3c8b896c308d61f3442587e507c61f7409b570fae0e010c8b78035082e0f4cb83804322de0c84183811321020444821888d218200d408a811709c25b6c7ac845b22ed5c1e01a8307022a045c270888d218203cc088904302ae044c8408051064204143d4933b27061f843fd8139098e5c1c8b8970f1f4a53e423483f708325c2c8ba570f860e0444821888d2182055c0288035022a))) (q (ReplayFast.packedGroup 6 0x5fb638797ecb0b30b6c17d5857943e1172c2ac8e930a7227c28958518e16613e3c4867d0ac9613631b82c2b097195c160584991fe220c2605503aa061d522e6c66d0b99555e2979556a8fb0b6ca3e955ea5834b04a4e58478c8a1892c22c3d90845610e0ea81db0146069ac20c0f901b15c1eb838beeb07f0b8cc1ec19f28055e9617297a4b0770394106579386fa0d62baac641087e110412c8038ae0f309c23f8bfcac0305a4baa43f587ea1c3433d9600a47f19b491f45f38ce617ca9e9c1a3113a1644326979327a54bde97b924a8be717ccb839258b073228c9255837a04648ac25c920ab06b49944dd57d9afb2500ac19c8e930634bf4a48582f8cee1a7a35dc7430d7560b6a8b9746b0570dd499858178e8e4934c0b55cf8cd2191ca1a5519a4ca4d7a35dd5190d7623a49ad890d2b9d54663109518b05360845b35827a3c6473c25c9010b04b107cb195823a20e46f41ce9196b0430df45e2581f8186075ac0ec0e52d395e9e2c9842b2f4d558e0459562b037067c91958198e160e247445817afc6239ac0ac5f30d3d01d624f8074b02710c423058118862511a653c3c1194d603e3278ce0b01b0dccba25267a4ce26eabdec10702aa5ef29f6d3ed0271602e1b99456b01305e410c5723852a5c8ac03c4852a41601633c85d8b0072fb42b08aa4b00310741ed48d591aa4202bffc83b26a15ff602580490b7d5fee1c39364aff31784a5448e388a2238c345540f8942503abfbc0bf03b55ed63cd97b4afeb10d423157f391fe5fc644184beafdf05142568122afd71d5c412c82512095f660c98392a67b0834029933c80eb1d041bd82e100e95f5617086e12fa95ed63c88bd52f6a1504bf057b5af6a1e4437086470eaa23e499597eb17022eec4dd97d8afd75ed43c897eaafdb19ec2ec57eb8dc2191c3aa88f92656492c5dd57e982ca593abf3c6e10e825f9624f979aafc7188435b8354afab127cbea57e18f222a8abefc57b0b06438a8b3d17f22cd5f762d383c4afb7104cb9955b78d8656dabecd50917255f5e36286cd0e715f5637e88fcafa70cf417c57d180b601742ef57cf8c820b022dec5bd12f15f3612688130fcd5f2e1a7838aaef71284bbd57c981e2560abd8c42908a145febd8917eaf8f0dc4ba157c5844a096a2dec65d0b795f0e06497c1a70a0832bdfc7f50419062e04c80eb031543b61cb839d21d95ef6a6c8136af77042409545b1821205742d857b9807e010c26157b7850e0b52bcdc5932f355ed63cb97b48f4f20543d357b58f222f5a78fc035006e3c7a411c88710455ece23f9080916b1b9432488b5254d1a0e1e086e50b2210a4324889d03461894953868308995ec61cc90c8af5f4d6447757ad91765322400c4bf110e2002bd5c5930cde1892bd4c4a90db55e9e33788ceaf4b0b9c01c57a38e1e1772bcec66b2f395e86311835aaf3f0f5c233579d88fe1a1aabfd57f2eed5e6e37c88e8af3314ccbcbc0c32add5e5633c87070bb55e4e1458624af23044c099578f883a0f4abc6c62d0c820b12bc5c049008a0af2bc4c847073d33b6324864519d95e1e2188462af0b00d40d357838242069a946c65525195e062138452aeff0b8ca5c577d8a66030c0ed577b88561462bbac6e507825dd4bbbc4a12eed5de644e81a327a55dde2148518916b22d43445775ab9616b2bb9c6270c6a1172bb8c3b107b15dbe20e83d6aedb17d4bb5c7010bb55da61d883d2903f207c42355538826554abb3c17502650fce02e83f300715d9613d825aaec7178c6cc54138c6e18ec3209412aec305bc0a5575f89421462baec3b909655d6e0c9975985c60e0c1b75419a5d6128ca0c890aaeaf195c35057558222052aba9c6f7246e49ac96d861d26a15d4632586df0b555d3e12b822eaaaf10d40619556ae9b195cba5c295057d5d263c886ff0f115d1e3aa88f924d60df437b93510c3a50d2b84c8f90c3a5c22ba2c2952b995d0e2969460ae83067cafec2e306d9545633195fd2a2a0b0a9fdc42927f550d6a1a92daae7f0b8ca0155af8c1256ba3bdc5930ef548fe3a1923eae4b18f4b92571f8c8e5c7aa9cc1612a715a9e13496a697b301ec5ec52af82ba4abaa94c5992a511b1e0b286c6876f01741db49c38852270a1e4c40b07915b7e20a96dea477043491d554da60e5532b9ec1570419568e07495a2abaf146caeb55198c2e54629fbc4a127ed503e372940e91e718a4479573b8cd257d2b55c15f2d555b0e07496c2ae6f03b405a56cd882e5b32b56c15b2d595aee07496baae6b055cb27573182ba04b2a90c0e32a4156162039584ab5309b4ad4552d883e54b2111c59704451eee2cb87ba875b16541d657158cb65c52b70c2832dc15b1620f96c4911f09f444756d1883a5b427ddc6291f75374e32c8dd297cf18a45f3569183f25a42b96c173026523be33788ee98e7194463954fb81d253ea7cac0f51f2953ce0b694f28b971bcc2e548e582aa23923e4c6f30f9122de1d988b6814f03ec05345d5809e175250fc417143d595607b9654ae4f1074b19542f882e50ba10dc62b04354f3e11293cea56f105c95b523f8b2648fc9885725824202b40d35723870a57329b1d2f926c6065c1b6571fa86a57d2b8ac5371ba55c3e1bb876cae1b08441078092ae1349ac1aa5707adfe1762b81c7952be155fe420835aaa2f183c30a9516a6db) (q (ReplayFast.packedGroup 6 0x3a567568e95073a38facb0d7b50f39657e1799122a98b1414a62595d8c8e4c0acadd10732b348ac2b89226b2af465c8fc839b220d654e0c99952b2ab19742fa9544b2a70e0c171829506dd6546a6a8754a4ab5e9492a594f8c12182c049594da6922daaca5c07d00f2143aca4c67700ba015cca3c43108f565163798b6ab28719e438397d0b28319dc316869ab27f17e4b744825904a0bea4a3c049128d64f613d92ba9423284c5088038a7e34fc4064593b8e220b9436d57c3812e5f0ac9cc39b239552260889488ae430174b905937833e490a400c6e510014e8e21588cd27464b3ac90c16d2d5d611e8e6900d0972477abd3c6e929a55d1e251979a861b0b64374833d061953863308373052a53843b7429b81ae503414d5443b242243a737c2db0dc639ba967c6f9259d1aee24f86f50d7523f625094428d6f1644c2346af89461d1cbcd83532f4d115635a86a90d5e1adc47e444f88aa184c227524f8dbe5d1a4fec9fd326e1ab49275937a5b61a9c4fe544f8c9a513ac9ac8a3122222949ad9916a59f19bc9675933867a468a051c0a3007153a632594e8af531d34bd445cda6b21732c98c12505f561be35c86b10d565c261be951730de5c243aa48d58b22235255fcabf13762ae2b30c0532cc11e4e3c98e88b25f19d499c58e78c9611f4c7352d78cc64b5ac96c783220d64ae0c98b0a9177193445d92a6aa03192ca8089bcb24f649c22e59298c96578ac93c1cf08c1648ec9192a6b24b09e416a44e183be1382c91d37b261550f6995943cb1ef26ec93298f6b2432274953591f8ce22d7ac8ec669173d22be1bf88aeb23723e4c8cd26b246e645e1be94fea5ab4b5499358a78c961d7245dc8bb314d537e27a94dea7a710a433889bb27a62282c8ac37f26222daac89d23d3223228ca5b54ffa64e1ddc30e94fe91ab0f0432688d4b21f023c10c590b893e642ac86c19528a9447e25083c109854096812911ea9b3041c0aa94d8b21713d425f48d588fa2352312c429094219341e087430b2263c4925940f1142227c44e81a30c4a220c9538453089a19b4261826f082603bc0b085eeb20319141e099012615272e32283c10852492c24689cab2131bd4a1d59078cd24c9ac82c4850eba23ec92d5903a9964d72c80c86b2f6563fe960875cb1fb4dec3aa55e38942578abd7d7af114160b637b982cb1f7191c3ae46958d2a190abfec6632ff963e61be92db25aa528ac7bc6710ee5637621598dcb1eb19ac5c958f3a5ca4b6aa13c47d084e509ab17c675271117beb1785eeb1e3492cae5949ab1df10641fd58ed8e061ce2c75c64f0d621a9c9ec9380b1d34b7ca5b877711461ac49c053898ca24e22c73c6df0eaa23ec2bb53718cae4dc2c72d53b2f05638e08c98e1814a069ac6fc46b20cd63763389418a7c3194c3ca86eb27c1636e23e925a821f043c16e842d885a10bcc6258d9890a191c2b988fb0ea9635e2ff92beb1ab1e6c9d948e785b21ba447358d3a64e1d4c48558d18d561d52b30c2632cc155e63f288112af1633e04b80c6b19b54cc0994149829e052438195a4b1971074025805701f64db29c2c0e52e7a4e14b4458c9a32a3ffc25c9186a3570e6c8d5412f8fb604babd6d2a707825eb2a61d4c30d8a5f62c0dd8a10a62606ac63c13303a163163d287f10309630e3359512afb35f64a5c58c18cee4ce2c5fc4a326bd62f6ba8937b137962ee08387b8b17310a4312549fa49a1eaca4f9350aaab098caaa57a78e8a5e9ac5bc40f2fb94a363a6928cab471014ad158158ca26052c3fc6f530fd360e3a68d82a9371b94a4d45cd8de61732c5ac65530254a9e37292a699db191c676574f85ca5d3ac59c2292c3962862988375033e0db436298a111d962c6029959a9067017441958af82ba1ee2c56cbad179e0f7c5c858ab8c9a629ac54c6612e1d184625094910eaa184430988e9113e48f2c02c70730095ff623184672ade10ccb8e93388cb31964bfe58a787824202c52c9013147068c84048d5884e2352840c47d21016286316876eb13f19ac2428686b13b0ef42f093eab1374cac4dd5899824a0752a6bc155020e535ac0fc195303d50a6a1487568edb14d43b6589785264aea1eac3af07a9625633b847ab1271ad49c05891890a1a2ac47c48d0c921a2ac46c6690d0d574e23e95d2b02b19ccc0a54978cee525a188c05300a20c42c45d237264932ee242848d197562262468beca7eb4fd496d5887aa3261fac42d2572d11620e20a87b6aaab0874aaa823ab10312142b9418b8896062ac3fc67125b560b6170838130590a7614e82ad0c8561f63388b90b0f7044cbb358798bf61c3433983ed0bb120062c883c1100161de54894a9153961d605e843708c561c632d92f930e200e2c39c169029961c61e7845cb0df545ca1a549389424baa6c1c59b2925338e6c183c119c5619e0139866b0db046c0a8586b8cae1a72737ce6f06a94bae97586110c2e50d2c0fc52f303d61a63238754b0cf01e40995865850a4a92a26c65f28990fbe1f783bab0c719a43388d1cb0c3016402b8204a9ab535447f5433a4b25bfca1954938952524ab7ad7392de9524647f88f911d24caca48585fa5aa4f32c2ed24d0f56527c1aa571f8cd25c7aa81c8c101714bae3a088e711d2242c47f950291bf237c93292eab0b719a497558338e8a1dcc48698331215) (ReplayFast.packedGroup 6 0x3b1c25c8de28983130474d53bf9bea59447165373aca238529a6c63b0dae564a0f3c72d0e62079c36486310c721b542cd805900ae017453f847b09e2285c9a68a4083cf4dcc39687310b321674b8e81e6a6e7182439682890c6258d49524e6b810e0d3218dc6310c521a820d0c03b0c761b5c2cf859d13122d6c4c5837b16e206841b741e7a9ce2e8a01dc58f26e62a1c73581e7063618c4314803b0e5a246c07f86a0807739ac01d831b0c6218a4a838edaa6e739ac18d86310c524dcc9df9507855e1a7a9dfc03b1db54dce9df81e7051239ac058804500760c6c31c86d50b320d2c30481cf036e030c05f852b24ee4dcc5288a311406192cbd653bf9cd6541c07f93beaa0f65ac0f354e7ac7237d2735c31b03ce5934a7393bf1cd62f5a9dfc1e7063618a44c5891a9cd7079c314863b2c9a0c6c01d82c505824d146df8e6b1e2e559c397879b1e364efc0b281611c9a06fc6f953bf80763c6c788841101de3a14029803d03ce0cecb3092350dc6193c22593bf00963beaa73c63b0c520b4c160491b86961cb4ad742599c2a385c1ce8e1283cf079c12c96631236073cb10491b9236096472ac63b0c520b0212cc03b0636395412c517781760b1272ac3710dae1b2418d891b055e4d1419893bd0721079e2cd859f1caa583c0f342599db61a6476f41e79caa546c5f086c90c6218e431d86d70c520cc40f394e7072209648bb54e7aa36079c0d6973f0721395648d8e5526ef18a431d82be9cab246c2f24e5384fa096a6b0c089011a086253dc1790e6d28b613682711ca9246e36486c1123658f439c491b863618c4314891b2ce21a7a48dc04917c21b2431886290d821824305872b2c6a1a84049939f2a35179631d86292ad100ee2f2831b0d921b042f0803b0e6a1e6c39c8be10c6218a434f951b02de246c5358a7b2e4e28b253dc04904fe4dda516c6310c52178418d869f0d02166c2cf960f2c461784b2d951b05fa1b2436b833114ba28b2535c59b0b3a138c1fd4a5d8202660248dc6c90bc200ec36087390c6218a418d869f2a3605bc2f287350f361a0417e859b0b3e022c0488401083a106448d960f330259c4b118a2d84ea5994a8381631402014c5168e651cc603cc2e385ee945b169c10e8ef51de603ccb534a019ca6169c73d491b8d921b5c2cd859f2ba1179618d86c90d82178401d87350f361ce45eb85990bca141c6a38d610c6218a42f0831b0d3e546c09a859b0b32365437c8d87294623fc44584d48bcb00ec2cc831b0d921b042f087390c6218a434f951b02de1792363c59b0b3e583a2f2c2d105a64dca01dc5e10c520c6c318869f05920cec5eb831b0d0218e42cc86290b36589c025803b123600745358a7b0f361cbc2f289bd14ba539c4808905145a28040d187af078262ac1d38ef70d8e3bd29cdd39b1379589e2cc8bcb050a0c6c5eb85e12ace1e6c39793070676192c36f93bf978a0b2436486d70eaa24143d783a7073e59a4b1f8379055e06ec19c8aa303fe4efaac9d17106d9559e31886290d35546e2cd859f2c1e546aa83d6471c615086b348e3aa80b073ccbd53458c7618a416082d1260d3eeebb18d96928f0a0c4a384212b253c262cf859d268936460ff96a890b3199c5e8431b8b32166c42c831b1b225014398872d2c9a107c78e8efd1e2a18e47849507199a3b7c2258f23039e3702784c63b0c5212e479195671be9383e31486c12841364642c831b0d921b046c88e0f0e665ed45d14e0f8e5e58c47934d9186921b2436b86cf0b32166c3608d951a8e5ed479393b50a1614141db8f090b8e4c1c7434a5f85b60bda18dd97d063513066ee84b91d2d12ee042807d0d921b5436b86cf0d8207040d793c48637216436486d50dae1b3c2cc859b0d821304b129605280a1cc4cbc8085063658ac10c8f23035e07a40f681c503824f1218dc8590b361664260964d280a107cb32841b08021cc42f08bd50c7618a46c38a5f1b1630ac32286671e3a39b478482350b1e3644ab08edf1202229c34482c9059a0b0418d81c31c9d0c6e0b2839b09763bbc266831b1c1d13065ea85990b3613046c396291b15130642c8f2709824ed22f3c48d300d13065ea859b0b3258c46ca85e7186229bc535964d1cda09bc279858f1b2e558437188ff11063eec93b85071ac2589c24f97e705e213027ddc59914da03847dd8e4f1e2a08242469235017e3702b18d64d1cda169cb938efc90b31b2436b86c132e65814b2c997910b21cdccb3842106620cd4cbf96313303079c10c597f8d921b0439b85812c21216642c857b32fb163c3ce41e18d921b5436b86cf0d82079c0f093c490b3163c42c59798b32166ccbbc08b0112183242cc79d32ee1e742cc99732cb25ed46a385e10c7618a4cbc88592ea208c415f82c132f7070cb10597991fe26f2cbbd7b51aa159662cd859932e62f5436486310c7218a4360828726ce596420d841f084211ec39b858f0f3a15ec22e97b5199a340423f8f0ea68b06649a2597586ea2daa751c6851d4565ce36486c10b1e1cd439c857f0f39598eb318e3a9d3b3a74790568d9c9a5a3471a5971af6a353acb7ce690b4e3be2cb6c6390b3218a42ce846307b15b4e7218db51c4203ac0ae96d2b2d718ec314964d057d65a639b842126cd4ae608c92b8b2cf1b242cc859b0d8209f439b996588421832cb1d7b52c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x367e02c805d09e1364608681388013002477c4a6b80ae523a004c0091bd20734763469d82224bb2089c1111b21005602b811280172304b39400980121a74758827104da3a5cb388e6080131a74758815f0012380c08380151b6a29ac0958eb9001529ae34e8eb105e6398415a8ec6802b0024701810700a23bd434e8eb102be00fc077800b02560bcc73096712c7a3a5c77d965b1d3d002e08380511dea1a74758815f007e166c2ce87d50fb61f8499d84012cb6101477983fb098e04ec17e83051b3e39ea004cef50d3a3ac40af803f14d6002c3ed8e430012372c02787b3100a388473082f30256005411b40a38b3e167402280a29c433bd47218a6b0012372c34e96711d2e013c758815f007e58f474f8efa80133bd4721800b0fb629ac02c869d1d62057c01f859922ee3a5c0048e6100924ae471092b52c7a3b1c73d8efb056a398c6da88c11ce9002600587db1dea390c535869d1d62057c01f82f30256002400a8e78a2ef1a7475896711cc25aac71081f12b2d390e07080e901de03cc6e58db51c863bde050959c80173ae401f8ef514d61a74758815f2676002c00388090f8a3be4ad480b31cc236d4b3881c5039e598a535c401082210145358ef69dfb06b41614ee588d20f82755c2732ac939d607696728d3b00fc73a8e7b00a63ae49cd8e9704ca1a74721815d1dea3aac77295829d5745dc77e469d8d3a3ae446094e71d5636d2a73d6731c4206bc77c4b4b82122d2a9cdd39b055e3b1a9cdc03f1cea39ecb268e6104c63b94029939b1d8e5b4c0dd8ef89d733bd407780f31b6a390c755c1c31d8d39d613d93069c570bf4b40469d8fc61a7473a95688d3b00fc73d80531d563ae470181551c563b943d98ef501ea03cc74b8e43050a1a72a43c4c711c93b967728ef4a80b038cc674ee58822596c3988ef69d733ae47728eab280a1e0c77e540584020e4a75cceb91d2e0e6c721939b9d8e071c77c51778d0a1cb477d4ec183ca086275cc28502da0d34755ce7b05fa203c715964d111a3982715c2691c563bea73ac31f05fa5a047014e6380a609a43d94e2b8e5a3bf2706c1e9029d365600880b294d729ac7794c63850e1a643064b4b82ba04aa4e3c19125d926b61bf8b4a898b18ec314917683435a1c755403b80760de40d08aa283cf0dec56e403b83ce3b7c0f3803b1dde0dc41c641e78076166c4d68c650b32318c26285e10b1e31a432589bd1202229c0f382c90d32365463341e78c7618a401d8599135a318c2c78c69098a17844e389bd12022274ba882310582079ca0249c7898a00ec4d68e2b0bc200ec2cd8c650b32318c36f98bd04624ddc164869918ce27163339512898b131401d89ad138a271c9a6803b071a3b02262c03b135a2f8c2cd8c650b32318c70685e318ce1e54634803b135a166c632859918c6178c63386c903ce1b0439c84f3137a23fc4418901113a18c431c86290d3e0b249cd9727324e31142628c549c1b00ec4d68e0d1c57163c6344e0d807626b42cc8c631db626f4480889d2ea208c4706803b03ce3ae45f14e0d839a3c82700d4ed1c7d37ce36485990b361b04cb487349bb3166c2cf827904b9044e023859f0b3a02940898038935b37641b889ac9bb300ec0f3838d1d5a0cf45a44d9f8b36167c6c5c27d04b926b676089ad00760e324d6c1e71d56362c19e89ad2699362e02c805b1b15365633386889b1738041828e7483cf00ecb1481e69acb29b478041e7ac66079a6a3cd47082a104c7864d47a9ea3c6a536cf110b8e39fa34ec17706990be622283d88497023cb1941e7ac9a38ac0f3833b007618c42cc86291aca318c1258125283630c414282d90d3a1e546cb86e32fd60be2125cdf30e5e37cc01d85991aca318c2cd8d9514da55a40f38f172cca38341258e2b0d02351cbda8d871bb2398ca738d9f1bde12f425b8f190ec6365ca5185f111fe2314a43880505b2362aa73c4b909fa37c4a78820b038e375a731cdd91bd23bdc0b08ef929e2082c0e38e429bb3103c20a8ef69b17362c6ec96951d0212e46ed4d8b9cc25a5473d4d659be6166c125803b2ad22804ae8941b29ce398c2e386c90daa1cbc6a597b52c4e362c77b84f51aca5c4c27855d18c6218a40f38e2b050a1a7aab4c59b0b3e582aa73ce2b1be61e6c6f9803b1c1a092cab48e8529ce5744b14c08f01220d32ae8c59b0b3a0fec2a783f8a9cf14e4cb74e858c7218a4c934e639de6169c7314e0dac9a539c7428e0d04961664a8381cb037a65bc725963f1b0d539e706824b2c9a539cae856278b4e376673384b91bb157462cc8d472cce3b1aab3cdb51b7612e46d14e859c561e6c6f94e0d8e5e37ce71581e72acd092e0f38f270e5e092c31d862905020a1415f81e71e363bec31d8629050a0a0416081e72c4e07246f9424b83ce3bec78d8e2b0d0200ec2cd859f04ba3a14ae8834d00a6103402181e7067600ec2cc859b02a605dc0b9816d1c9a37cc70684b91a8e352c62a8d5104960c24be4939aac4f12e45d155d183ce3c9cab4c7951c575934ab48e2b32c665f2715ce2b03ce3b6a715d56903ce57443b181bb039a1e74397856f32c63bec78d8e2b2ca237caae8d56903ce163c3ce99631e4156beb1b8dd6ab273c9c77e85a71cd955a60f385991e4e3bf473685a71795079e01d828903ce58141a655078c7618a416254e79da6) (q (ReplayFast.packedGroup 6 0x36bca8d95671b520bccb364deb90ca369c07082189bab03a46dc4dc590ca369c0e08dbc90cb2194b2f4dbfab0e2392432c0f310ca0abc767406b80d601a442685ec9b7707f406b4db787560f826a3d7cd026d219607880f31d311f1ea6796f68d3b04249574589880a4cea00ac4092675002600497270012609400a42f99ce20aac78b4015802a45dc17c801504c24c1a262d2572d010be6b268f16849703ecb5e4015a2ee00241258d47002a012c2cc859d05f23c342c4965d2c9a36ec0da8e272db6382434e81cd0989162617c8e7b1e06162400a8f0d01e63c6cb3d8def007e55949cd45898012166450f917706764a9475882f91b76005478680f31a8e3be42c484450f8e389cb3e96f68f8f092c6a382f9254a36ec8bb833b1d623be42c48445002a3c3407981b52cf63bfa17cc01505f2082c00a82f922ee00246a38e7b1df236fc0b285990b3a219401f87b300e623043eb885107b200241258e7b002a15c4780856f02ca012c36486d5088a116c6dc87c7016a175c28f800f00263734b988057257207e427a84f11dca1592432c01505f215c48bb80090496351c73d8ef902ca0cec2cc859d2cba0f647638eb11b72111424dd16f0f650be600485990b3a0be4004824b002a16642ce8f11049600246a391771b7e39ec93d8ef9002a059419d948f1dea3ac46db87b300e6230443296f7093637ac0da8e2289373714b198ec7036a022c048849b0d021a1416a8e149b8b11a46f68dd5093611ac3428dc51bba03ec9f34db79df200540b2833b1d6201cc4328db69deb3bd4004548f9a8e45dc73d8ef9002a059401f87b727371fe49cd4db79b7236dc24d846b0d021a146d08dad01f655ca9cdc20d002949ee77c801502ca0cec004804b0b321674b1983d900fa116cb2f8eb10f6601cc4608865092a3c046dc96f71c4a02d42eb927b1b9a133495c8e069d63010401e8eb09df3376477c8e049e235974b2f4dbf8012166450f80151e2203ccb2b81651a8e3c1c02a92a51b7e00f4b9952a58012092c77ac5990b3a5972779c1090f713b1e6f681b51c4939ee73d80088f8f005400480eb1cb61f1c04c803d0b321674ab287c325493ae6144933e9d6336a4b268dae8d3b016434e4e4d873a3ad271fc16502ae38226ecc05500a639f20a1c02d0286035a5c5cef51e09162675880088497376400441e182c63ad20efd7c12d1100560048b8b002a07842c481df037a65b20efc0f90096092ccb681df2d69162600a8b8b0b1200240f09633011e03e425dc1ed0431078600a8b8b03c200246e78589038a58cc045808f097607a410c401583c200242cc859d1b8e5c7400a4c638b32166c63140159c9a3ae4718826f0082391c2098e3f2e4e39247798e3501ea0054b7d8ec6802b005470987c31c9616642ce965d07b2369c22280992e6d3bce2ce8e471de603bc6d385992cba392a779ceb91c621b1c7198e3f2e4e392400a8e4d1c8e104c137804100ae012c2cf859d1de6369c0508039020a04446fc815b31620bf41828e37050a506a779ce3300a6384c7268e47082638c413780410b32167404c8ef30f662304952d72907b13bceb938e4902b63b1e95e8df89c7f393472384131bae3b1c6d380ef1de638fc0af81611c6e632c7244e3f9d7238c43638e3300a639341378041009616642ce87b3118238fc70982f92ded38fe3638e3301f6015c2cf859d014a4ae401c8df9020a62c418496bd1c7d3bce7638eb91ca93b1e02b859d0b3e012c050803901ee1b5436b80d703fe271c0914eb9ac9a4e6a722c0552469376631c8eb898030a2495241df8b3e167402b80a103bd2e2e00497271715077e01c86d50dae07940ef812297170024c1293b494db0794b0041e1801216642ce81e117165c74b938a6d0b064ed2536c0092c6616742cc971d011e022c03e972707b203140048a6d00961b2436087390d921b5436b86cf0d824a0460081e9278a048c05e92ec9acb1604c044c01938e08625c5c59b08d24adc722846b1c8d0786004859903c23bcc50f8e44938f063c4e347c78b32287c78041e180121f1c72381e114db06f40e0996c83c3609478884090c720f7431880c508f6166c6f681e114da05dc5c58101180235945c64c0180964a3c6ec841d05fa0c7c7868e072ab61f8c460948e97173c4431885990c52166c34f8b8b171a178c5c74a6d9dce18e41ee8631018a11ec7598a6d072e3a62536ceb31bda012c364859b0d8259c473282f31802264453682790e7210744f041e19bda18e431880c508f6166c2cf94e72c1e35940f08eb32ce239941798c0083c3166c5078101009616642ce83d91e1e3b1c29981e12501539e01f8f11009e031474c966f04e65c9c78681610f6e1f0ca47c5990b3a0f64787844508b6175c6dc539bae4e45de36486c10e713c9e0aa98ba8fa320543e84efb880e592a77cc31f2ad11f1e00484051de6392cc1280e90b321674b1983d9088a116c6d38097016a1f1c43284970d02558cb464ef39de6002277acf19099a382a779c5990b3a3b1c1ec80c532da071c2999633011e12ec31d932d03d24d72763c639038a3ae6a238eb18b3216741ec4ea38f0615a274fd3832d853a5e7938ea31e2939ee2cc8a1e9cf3160c78a4e618dbe5402721c16b2dd5388602c81190145380e09c87e91bd321fc2804dcb81d648ea6dac6c90daa) (ReplayFast.packedGroup 6 0x4a2201cc01d0071024e00e8092a9eb36046cb98f11aa1110e33a8392815b02b422146d3803a1b4c17582e9052a525a967d2cf25e261faa76c25f28e2539e13e873aa99f185430e92d50ea9531625784a907fd52c633886f50ee64944c6d54a18cf2096aa49c159026d18463a086108b1301542c448fd8e8a23f277dc0551df54fa602096608c7f1b94c9441a58c7e4fa2055c0ab03491a7602a869c9bab5c9c6ea495788fe255a535c04f14d5493e325924ea9231b8c52f41e786fe079aa47c59f3275447e372911ea8cf1934bba401382aa004a6dbc4031b6d011e20c80469b7703ec6dd488d84c62232a0bc0e52d110fbe25583eea82719a4c7a540985ce5fba9fdc6e129254fbe3a29490a7d318bca09517f8c5a5d522f9c6510be51a0e3a28682a1db43b48bf53e586fe5d4a9ecc6392e4904ae32497b280430074210828713c1004e083812a800f112cb0987c3016a001c0098020a7ab0eccb8e53b18ba60eda273c4e72a794e6e18f94088b1303cc2c4538d889626029b7d0e70732468a9a5c7ab249a0b6caaf861506a94c1e37a9708a5c3188c3108745094223f4c2952d1833e23b2963c6eb25c11dbe375876e8e1b1c34be852c3a8c628c295cc6270c5a11ea35ec6bd0d8613c2952c05d00b212a493dc70309e1481e03c807704310a6692595cb254d069600e82990349368e10e8da2a3ff11e42398642a35b08040a551ab89be51da8abc7230e2e5692896c0f925013b9e0b684e72a8605226d9c0091b66112c773510d8caa57ba34ec4090cb1126e01e849a87c3039434e41df81ca077a064c7cf10c2032400983e0a02f00f407787b49ee30a04af9972c9e37102c02180f302c61eca163c1e9058d3756a99972c908b03ac0798f7c89fb015427e84f52de917262e4884508d9264e19794a10665261638b87230241260607596f692fb102c20991fe92bb00fc01e8f3092af109c335846c92972474878839721b124761ce91aa8cb30104a5845bd83ba57da275c15b02710fee246847f19010fe6309875881971e6c3514085803a024c9b682870e69020e32885ff2a8901feb0783348097007402c93b0809303a423580ca808f138c4c9803507f501168f88f71089647aa011c6e127b25d7a010c0430896102ca0b401d8042255c03f8083003a0b5402280490096198c90682c0804324744ae801d130211fc3358f1b130a193c2138659129600840248083004649ec4808875114e11b434383dd0bc216f4c02825b12fa171c8864023803a19644a580470092012c0418085225a405c17991ad240e008c39693611baa1832011c6590096252c024912d008e405c17991ad240e00243a5891d0042008c0418085240a0fe4c02979526c20fdc95d83150e4613aa1fcc0210046012c041808504b60fe44be91570b8e47f2903c04b0f06481a93dc64f2abd16f6024804b0bc2169c2de520d8c82118248ec91d0cb145be0dd9196a1531784bca491d8ac22472793c2f32151007600e8658931310d423046598cb2262200ecf1b0f1e007278dc07f01060ddcbc5894f05a93c46c5592c313753bfe33087669de30c749a586da9d1f1bac3cb93e892f34dbc106494f8ca61bac4a74963a6b63a3a4a9c2f31ffd253e3ca87688cb3254c4c0894f130a19644bc804b1de2258c3ca91cf07824f544ab4ef1929e0ddc4c2495380fe020c34082d5129e26141bb978a929f3bc4340894f1e22252c4a98ef12ac223e493582db129e198c340807f008a012404192d106aa0a2c77f4f1180fe011402480830cc60a5477fc2d5058125a6c3488f9246e641a4a7c9691dfe3bc44ab8963261623e491b894e92d3255c4a9894b25a20b6c77889630dc2191c98986bb12fa25a46ea89793202648cbfc895c929f4c7c4a74ef19de2258a781c673327d007632b801c9e031b84af14ef193023bc4a5188f924d648dc96894ff12a53bfeca9891c9de3195c7784ef58caa1182772c2d91c113b3e48788a731193b1e33486888ddf194c3774eb38ec616143ce4eb1b26a4e026eac04900963752312c6e50c493a660288f269cf71c042fc87329cf319a432394449ce310a4a0c4e3580a24fba713cf83241a112c9144e238d62234a70ac48d2bb138262c8938c9c0f191c3ac4def8c9e4fea03ac6e100e937b637086472bc537ae32399049bab1bb4a334dcd87be4b1a6e3c09701c655dcc674dc58dca4f92377c7952e1d196637786589b7314d4c544daf8f2e53126d6c05b00b21b6436583389b5309f420d85d30c190f5620b83d49b4b4aec9e7822b0581368ead48da1aa5e5aaa535c0e90fb916a632685a882e305c44328a6b037a072c7254a6b82e229ac0d588651b42368a535c17110ca1b5436b812314d6368c36a86d7024605c40e28da514d607146e74da581d23c3a6d1cdc701d2391a6d0c171008a038436a86d700ae29ac09189c728192f6eb428e3494d701142cf859d14d512ee25c832082e336946d18da101da038c077886501c200247238e071b9a3a6478686c71cfe36a4759951b060a12ec0b88ded2ce212e473282f317b536a60bb84ba9b4b368407780e31b9a219472381791b46038425d4a0180120ef42d38a012c460c146fd4da39b4203bc4328e791c8d36866e288651b4e37546d081ed1b7203d46d686c71b56368c6f5857d1b79368e6d18da500120ef40bb81792ce2))) (q (ReplayFast.packedGroup 6 0x9c48a057c5844a4ac200bc16f2ad1003e9ba84b9001e005cac04cbd997a33244dd8cda94f74a0453d8218af73489c7c0844b24153bfe3c586eb2f723bfabe0c1ef0f115ee63c586eb038e52b2bd9cfa908d6462abd6cf2f08d63de280dcf8708d6406ab87c26d04e2445a003c40b000d40168028f871fba3f647fb81592e1d55f68c1957d23ed5e962288dc708dd5e6630b9832af17191cae248dd91ba627abc0c0e51f614ffe25193ff317d5dd632488a703461134c4e8686ac5f1e3cb1752f9a5f24b8a6cac6e3256508fe2cc865d0c8508f63a2848d08521a2c46d92fd31262342034c0130fb61f14404823f047a01a46ca5763821a1044701556584ea00fc0af9564aebf18e4318847aaeab11acb6187d307c5552601f9548aea715c4bf456d5844a173c02d841f0b6a0a7497c96d4ae875694af35539899a041ca9c573782f2143aa3ec74128f94c1e16d86e3260d49a627a926930b544a689491a705e6404ab94c51f04095bd65a0855915113eae01796f49ec73eac6e38f62ae4b18a43b34be385b60b845f14c578dee1bcc37a8c56ae4315c484f571d8ae2407ab89c0fb01255c3e1828e90a37343648dc8571236d3ce680f8fed0ae24082798d70f1e7203cc798570f81de03ac7f3570d886219ec23d570980b2016c19756f5805a0bb2b75c05b04fa024ab69c4f32fe1497e372925f2eed5af69349906ad6b19ac3338b8cad4f1b943748c30ad2b2f0423f8b88a6874d0c92554b387f652cc65443fb87f631c42428c6aa14f421484f8685214d5a460f881d0a1a309d4b6d50ada1a242b41798fe4ad1b188c1aa4c3d8b4e103ca784beb987a0b645f5568786ea3a3ab42c6130d56144ab3ed65504090c36250830cacdf0b6c1aa48fb8aee23ec3ac566d870a20da13dd2bb04f609f439a53e387824f8ca4d53e586fe1bdc17093e52a2e23e43ac46bb8dd20b6c35d401980320942b34d06708963d0ab33cf3d0896407ab32cf4f21ea112c88055c38c9e570c9cc56618cda565a60ac2931829597e1d983d6acbb14ac08b8132acb30a1414082bc87db09e418f804b24fa0fb4b805657807a03b499d564b81f25a42701c15b1c05591e07796f6ac7f0db4ac786d705d6525ab1cc53128b5185e30d861730a958de2ad856102955606b5c844b2b0158d60868186ac63166437686daac4f60e439e5623b2a61bcc54e54bb8e7a1ddc99388a3297555e614c9439281d551632e95449a8f00fc0ae80f10f51004613295790f9a031c00780111a8d587e0ba96fcac27137cafbc1e92c0157ce07197c1280952d637b873d11461d0c25085130c36187c96d88e712151cf6488877712221cf499347658e0217d437687348e7b2444c8394b70e7a19c4b0f473d8eca1cf448896128ecb1d9439e891129822eb23b2c73d12224c449ab8bce8e7b1bbca5a873d2bee1d943b18911262220fca7f95ef32e952d6af98911296957de39e95f31222253ca5ad91d264d1cf6488990712061cf4afb93250eee4c9c353860f0eaa52d2afbc911298152d65e98b9126ae2eb239ec911264e2444481860f0e7a52d43bb55f39222240cafb96230eee4c9c37a95f30e7a2eb49ab987cabe7588caf9894eac472444c8393250eee587e37a8b8f1756157454f560b826a1352afbd8d30c1e1d72af9d5f31206528c4889907262220fca7f8777264e1bd4b0595f716d5582e2b785112c160dcc39e560bac1619942cd930cabe7240ca518911262220fca7f9325264e647caf98b8cac2761f4993560b86ea14e2af9d9070eee4c9c37a83752be557dec8f8b6326ae2db2af9d87d175a4d5c5e955e586ee253aaf1c2772f89495e92b96e481ab0a5c05d819101a9576632b95ee8f4f014c3d3888caabf19442ff869e9fe71d14c5c40bd817a557a7f8c71514913cce01e8041008600fc7f98f3308b63fc24d0c6e31341575e381850531a94ce6bcc9338aba31bfc39b55cb85020d32acbc37d25b6242c92688f78f561d5c35688f6a5e30dfcc434f758a6a1bba79dc2d30d4529d647792f1279929269569766944716d485949f78bfe27da4d0c041007e6162411c9a110462924acb8a750a6227d6330876e9343565c1bb8a74904727d45b589a105b6010401f8a2309421ba4bdc882305f529c6995924a93eb565c53a829506ea00f4021803f134229c44fa80c30a6e5c5479d8f752d4a5452538d59714ea288c25086e92f7222140d1803d008610a422986492e0629c2ad4c4a12f71565e020803f14461b844d094a311fe220c41097b90d720bea9bdc64b137a4decacb559d807a010cbc055978082010c36f85acab0f04340c24e75860a5ef24e3c0ed04ca3c2c73a48738df20f7c337842b094621cc236401d803a271a8b8c01d22e14d3600e934c9e1300747845577803a653aab9c01d2e1955a600e9720a4ab007492a5461803a5182ab3c01d3035525e00e9496aabf0074c38555b803a5e92a9ec01d2f8d0fce00e83f2aa5f0074ba15363803a4d8a9b6c01d26d920ce00e8832a5f7007497d4199803a0662a8dc01d2c3d544e00e95e4aa030074aeb53c3803a4f0a479c01d11e54f1600e93c4a5eb007497a443d803a10f293bc01d24ed4e9600e93a493c300744f048e1803a2382919c01d246548be00e922ea62b007498a52f9803a4be2976c01d25d94a3e00e928ea52b007494a5289803a) (q (ReplayFast.packedGroup 6 0xabc0e78e9c91e71e44abd926f01b21a0416a88f29f1b01447c64fa792fa4464b994989883a5da206cc79101b124de89c903b0f6d1c2e0b7934081b349bc06c81ad0e5e1cacabd868105aa1e0c0dd8ac281b31dfc06c81c3055e1e2c390872f0e561d2c49b816f2e5e56c438596370ab2030c29c90bb16f647c41cc91b4926f1e0c06c82a70e960aec32181c313121cac15a95452af61e2c3978471126d3d868b390ed0736469a49bd0c904be4bb415789370aaa10c4793c53915874be485d4937855e44e410282b5215e4a642b2843503923f9c7e88937207a2b0c80d49898e56036415a9545018660024bac225294103663bf80d887ef0e6c1ce8f608767041ca8f40d987660364340926f0cc626243958ef32af61c8438a874b08c20fdc16a8fa687ef62c47a640d98f060ecc3c587210e2a1d2c8be81cd0a72071c28d85590aaa1474b6b80d901bb0ac44ba40d98e5e55ec3a5872b1de61c8438a8f4d24de0374a11980507ee00c406c8f2716f6451480d40dd8e561cbc9378ef32af651ac06e4f5ba22a4474887826f22d124de8588ffd126d3c9eaee90d7226a42b41cb8f2681bb3f4479b90c904be037489c903b1fce42c47ad903d15872b0c88d50b19ffa25f27f3d0b11fcd45f693786810f061cac1d98ef32af61e2c390872f0e963fc40e9973702f2508c10c917d03d262e2c5dcf7b1b8e3f02c5cc1d33113081c864825f16f66222238d42308e162c6bae80332e2d4be68769871236942ee85d90fe9e3f120c2488af487671cac39787150e425bf4b0f841d0e9662c4287807902de62e4aa28a1f300a16ec01b957b076600d497c878313263c7ac5cc74b0546115c0e958b1883a60041e9954507620a8ac4ec16f0e1542ae855913521bd5d7e1439228ac5b58b4baf5859b0b2437ac49d02b21bd622681e8b59169a2d545a798e716a52b0e56285e31585613681590fe99c30a841598642997732ec68c8cbb08fe3382a3bc6290c760b0a385c74b029651dc38595a4a8f318b4a3c4fe18c4e61327e8cfd11fc151ae20c83fc85470a8ca3557cf85e64fa28fec66308c545161ce8f62a09341248cd830922893e9e31697ce9eb73e9c6e38f5aa24f40acaee5119881e10248fe4f6f9b8e3dba815d02b233942be02180412232449c1cc90aeb0e361c48b35059872e41628d2d5dd234a406ac38c685223546961ce839b234942ae8558fe2af0b467480482f3224146a617991b4a17f074c83ac2af03a9400678f814721d13fe68008ff89e4f3f7c79390be9fcf41d47f34fa180aa014c0278fa09e6f00fc021803d1e6d3d36b8b954f30e13cb67968f4ca2a7484c2019204a0570e648e14f8d80aa3e327f0d02b1f9e05647f051479ffa2b9289ac6812e0e1214c445045a08a446e1cd839d2351445688e91149e5b03c47964f4d9e5a03d40768f4ca1d300c4bc24325845a0c941765059a1de1a14874406985e601a2825d11b04da09d489a503da07a469482c830522a540f68a3904b060240f28a3c3030612451a976d6770ac25952882ca99091a2a3a864c70b132542d613882652169122e248848b15c9048e09192ec9e3f167478f50bba1921a1488250b1952211fc5474f8980a23e2283ad0bb21a641d46d190b0b0b361648ce497d81e608343fc87fb0f6e16244be503b80a240ea7cac0f11f295e060799780afd75fac7ca5001873a0e6c8004fd182ba3f42bf5c0f52fd54476139826b04e2374488e588d812e00f49ce51159ba24452c38c59f0db537466e89138a22b09b413a9114a1af42fc34290d6b0b30e748b95855833600e28ddc409290d40ee02a805320753e26029804f1f11446e88d826f2375614e402823ab073016c13c8092a157433c17990aa9d8303e40b58ec0b067123424289e6aa97552ca0b41f7814a07dc0d3582581de03cc7a754fb81e653ea815c15f02ba055481557139efa5c147e1522980ae5c4a90ec0e11e52015c0495181a10a3d7c9c691868bcf179caf9447188e260128bec5610f3945961828346a18f431c91484092429431e209840524393e6e7d495211ebd3cb679680eb01e63d6a796cf4701de431a794cf2d1e523e6a7fec48d090a2b7a794c0ef01d23ca27cdcf4d01c63e6a796c0eb01e603947964ff99ffa3fe280dd165073245f2802d01b2009409e81390671f1e5b0c8305045a2d20e648c05041a0820e648224ffd87323ff27e8c16302ae3f42a7dc0e51f853e56a7d8f951f4d606e10a82170125601e8b590cd0732460abfccc5725b50f867d490cd1ffe0f8484257f18cd2623462b98f2afdf18ac31e8462ad2b46dc1ce9100a06305748184b7b8d0257fcb4a8b7aafd7039c7cd5217880a485abf4c05d082e024abf3c1f931c13e360278f8c8277041c09d503182c205548184fd782ae05947eb401580aa00529a0c11902993c6e3eb8f1a82a313b40a852598caa4d02779c65d07871bb492c400d82ba5b2477987db001a21541e1548780a200fc3d487e1290e143abe8c6810f395f362e38305137d5bf60bc96fc8c671d2c319862b0e921e74395869eaf932d941c08b5098bb0dec62e571b88165c6abe3c74b0e9a159aac0c40b075656028a4c4190a1d36de314863908c11f4e23596c30fa636da8a0c0ef0f521edc9c187c32dca11f405a5139a28244e41398265229144e68a0913904d245a28a0c26704ea) (ReplayFast.packedGroup 6 0x7ec37f87890f0a13cc3409595083a143c0bd94cb1f551d9e37f80d9019a07ec3c486270ab21a04abd926f05aa3e0c375876903761d9a55ed84f0f12147cab74785819a49bc47945e795ea2af2066c0cd0bce15e48d3920d0f0a454a976d02b24f24bb28a9c74b2056454c9a0c7251491454e3a5902b0a16036493c80c325d93e9e4be97331f4e454a941cf8d218e4a0ca7d9732a5f34364819830521794bb623392a387ae00d4bb352798dda43fa906c5e7019a15e4bcb9748a34f033406191a68cbf119c32f941508c610cc1eb51a78bce15e42c081d2a19310d4a3945e78bce49bcc0480cd219205ec287841d01864bb429785650862451e3318460a193033406190c8a2330cf43ec8b4aa193179c9379809019a4bb429780d9019a55ec340926f05aa469c2f386ff0e96159433e90c90cc623d2864c43108f6198c230952d24721cd22f3c5e70186033285ad20d233140161ce91068c231b843084fab929655f4866839922d5179e06685610ab24be406c957b0d0249bc16a92a31f561e1c10082030712401493c85e6a00b198cb0f81cd28f211822f3c6630d0249bcabd82d501b207442f390b1324e0b0421993cf2dba40ec79b8fd1222a4014843d0b505960e747b291b12e36421a85ad1472285401687a8f4f219a41dc85a971a8bcf198c06c957b0d0249bc16a91a70e96115ca1786430546625c7e88f2d222a446480290c9073a3d942f38faca193445c842916b1b46450a7d5d7fb0cc64a8c37f926f2af6652c3a593610f1218dcaca841d0a1e546c0b790c9040a036c018802d1f560f5c2599630a5f3036495192ed88ce587c0e952a38dfe5bf4aca97c0a5331b0436b86d527894a1e33182c2a507055c0b1904ca0df41bc823868520cd48368a185c72315479606181d29f2b3e54bf547a7843a1e9a8b4d19122ba46dc8338fc301ce0564008514584ce453a84ec50d0a161bfc3928084819b4274066857901b2479a87fc735255a5cb284ec0cd01b242ec84e80d9019a43fc2aa8af523b927c620e83db0a1e1bb44f850ff81b214e48f3509d819a036434085590a9a55ec93782d5213a05d4287842121fe0c9a84ec5590a9a1a0406c957b24de0b5484e80cd03aa43fe29c90bb8dd652b284ec0d92e6e3bfc2108f838a720c9a778cef10e69383e7e495211f01021607f92cd00f602123b5c6eb0ed533b685d918c8e0f03fc042435d9ebe3e0c3428f7c864b1d2c9b087072506177c1ae954d0649033606680d9039a33b42a681c92352351ebdc8a8e99db03340e68ced02ea1a04ab1850e99db03348a2960122d215bc29f85490b0233b40e48f7b21fe4194b9a909c99db1bfc06c874b19da383c2454ced81b207248d497b902ea1bfc3a58133022e0454b188ced1a8e2b7c5768f0115c546a60ba978f006a04ca8b4c0cd02ea03642878421064d4516066817501b215342878421039a0c9e193922689171bac5244327a32e1a1491640cd819a15e42c08327055e074a193c0cd0af216042a4914509165aa406c922701b21d2c8b491970d0a3c8c193922ca2d303643a597490c626274ad6872930e244226a3caf108fe2b82245c1d32a3a03642b791071f9242949c2906c819b451493791690aaa0334c0483770a7242fa066d1690aaa449c06c91690aaa49bc37f9145309e11a4c0481d32cee489c06c848b232e64b42ea8fc9214a408c1658d47013a4e0c0665169a4de55ec34082d5228a45a40e381cf2352159428880d91e5a407e80f909f2ad63df28d4d14515e9469e340859b0b32659474b517d95ea44528b4c0d9228a459e57a9226a2b749bcc0451458a9a15842ac91272289451e0298f371ebe461c8b5908504ce5c6a8a2c0d92245449e1bb8538a2472dec913511da26246a480e511b81f6021288cd0d920ee42f49438da31fd94456b4a9190a2134424866507f8d0a46927abc051007e1ecc3d487d70fc2004cb40833d1eae5b6c83f50bba0ca46d48ad8fc1215b056485650b18c5e4832857d727290940aeb9388b69097119c018843710953f9e28f8538957b40f455e4ac1886e02ba55ecac115922ae455e8deb157522de314863908b911c61cb90c081b322dc06180d882471b5c36a812285670444c3940d9916e1e443c58471039606f4397872b01b21d2c3c1902b0aaa3c9c15082b3215e3f9c8ff50af8e4258b47f8502b81b222dc23887830f22072c0de872f20562bd4c26502b916e11c40de878303624af4b3e44718f221e2c39087150e5e1cac45b80d90e961e0c3bf902b28466014bca84712e6e42ac8938f270ab2155457a50ab85420acc951502baaf61a0481581b903564b34561502ba4de40ac2b085550a7260240ea502b8e9642bc779957b217642c42ac81d50a363d348558af5205542c629c8ac3309a0aac85850bb8e9642bc779957b24de05e410c81e9311142c665d91cd23ca169c89150afb0022624a944af59ffa451c23f8af4a15b0c1400848b781b21a042bf926f2af622dc16a94769fcf068472548b78e421d2c7f8857f0f161c84abd926f0efe1df406c86811fce406c29c8663215e074485686810a72198c3a5953b024255ec937841d08ae22dc28786430db601e416a8293057a00e41e7954ea15f198cabd926f2dfa42b623082d528f1406e7f3851f0ab260240e84fe783b60764479c1792dcd036606c872b11e6)))) (q (q (ReplayFast.packedGroup 6 0xcca369c6d70da5001e07780068917057424548f38b0223ca5f1cbe317d53a76323989e9b5f07c4c71413b82aa04ea6a3c15d1fad348613196f893ef1e6c4fb4a5d82d62972561c7031b5d0916303824487df10e41f749758e864f4a425c08f3199172633785c8893703ac24d48338dc66542245c0eb2f85117e3a7883283d719049b141a79a4211fc67440d981b2069c0f581bf304507ae0d386330e421cac74e8ff0834f07ac0d381c3304507ae0d381c31f721a043ce872b0f0615440618f26834f07ac0d391bd08be06b4245445fa32e46f4138902302be3e04852919701da489c26d84df243641b402a8405311a5b6c7e496f3220d069e0d3868106ee156c3ce43638de64bda0d3c1a70d021cac0f583770f3a1e0c1b181ad15850d8e6a38b7b1ec5069e0d386632fe9069eab7850703d6069cb7983630862117c23d436386ee07ac4ba41a7afde141c425902b03d6074c1b181a70e4a0c9a0d3c1eb2056141c42597ef03a61c0c0908371034d0d8e38187210242069c1b190f89dfb252c4a9d1171eb6254c8b5497595422a445498ded152d07ae0f580d98e5e0362245d005232d07ae0f581c30916608a3b0c3770f39122e1bb876083d73bf479189750aa6122c77e8f8303d61c0c79293409dfb122c3b0c6810abe1e72245c7030ec207ac77e848a8ec31d840f587030b1e1d245244efd8d825c92245c749091525d60f584672fde1074b1987031dfa4d044ba4efd883a58cc3908ff09be71d64370984883d715747858efd20b2074c0f58df29e173bf48918efd20b2111491385d5204646f48cb8f81214a383c49b84832c8e00fc138815f1e1542769bf89809f731c84a2d4f6fa23a42727b1d18d1ede0e5c7b14f6f9ede3ee21d8d447048a0ec284ed01d29ae41921d8c3b12edd41fe26f82049de33e048118fc920fe41b2763cef11d8d41fe92b88e4a0b306b477e81fb32ad40a68c897b31f35406eb0a839d1b8e3d92801c94b300d3d6e82394d71ffd33b6801905919d937466e88f5a9dfb1c84340855f1df9400e7e892a9219640a47ef91bb21893eae83f90449f1b0274b1a4efda8b61e72778d615073a54847b24ec79f3a54847a74df3a37a465c1cb91f88f8f03bc3e34da986fa2d726a3c1d302f2162cb784d27a5ba4b947634ceda1ae434a55ed5fd072527c60ae9002848b0914aa24975a4f24a8a49bc0e901ea3ea2056c0ad22d123c6693842b1af11e162da92be8ed710a4011476982ba055c7ec41f78c6e189c77e40d98e620c9a066d26f01ad0216042987b019902b6833915d060a46da042c7690e521cc406c81f7015a143428585790dfe1a0404283268ed303340fb80ad0ed206dc2c0977c8ed31a0406c876903ee02b42c080cd036e42749dc476981b203340fb854d015a06dc2c096c70a925474286850b0ade1bfc34087350dda0f6c9dc92cd0556098407f983929ee5e54a35928321cd02b60fb850b0af2153429f86ff019a1d2c05687290ed21dac815884b2f051dae0fb80d9019a15e43b4853f0a9a43a4bc7854d1a8d02b60fb8579015a55bc2a680cd0a7e1da4874978f01b2351a3b4c1f70af216041b881da815b07dc2c0857903b603340fb85490a7e1534ba4835f21d215e43b486ed2ede119c0568f372dba1c9436085812d8e3f4406c874b01ba5ee4796835d01721f0c863893700b64fe47c68103246a09849d2476983ee15e42c081db01b207dc2c086810ed237ccb0847698e96036437f80cd03ee1534ba4835f024214fc874850b0af2069c425978f1a8d1d9e0bd850e8bcf03940758f2e83ef07dc06685e70d02108428797370e6203640db94cb277107de06681f70a3e149c8fe85e70842143c0fb80d90e621d9cb9b85550d02532c8be41f78dfe179c39280cd0e961a04210850f2c0a1d9c2b2867d03ee1da433198e48ed319f498641f781b2179c39280cd03ee06eca56853883ef1d9c37f80d9309e159433e85e70e4a03343a586810842143cb0281212e6e1cc4b63876b27b21da4c7281f7308611ec6d48f2905624414676476b86be076a3b4c7250b3217d409081f70aca43a4c7298ef25711d9e2f380cd01b207ec0f18731084213cc340957b24de0b543408faa802343347ce92f92066004485e45e78bce030c3b445e7819a1da43b387850dfe03643a58681036e652cabd926f0372179c3b588f10e520b549dc48f19e121494778476b8ed20364066926f036e06e43b5957b0d0248322f3c0d90dfe27c40668ef3036e06e43b5957b2d8e1d2c340984f0f1214942aa92cd2a8e25d4aa78f4d11e21ca42f347698ece1e1437f80cd01b21d2c3b490c9157a1e1cca5957b24de406c0ed851f0aca454c8d3940d08f648e48a35153a2e24c3280dc1bb23f91da6937938520364e14937957b22a61e1c3b387850dfe033406c856503b614e4375876926d218b40bd9569281a11ea9c2d1530f0e03343a593850a4a147c29394150d82037406693850a3e03641935415aaf6652c37f80d90e963c247785385a2a603341af80d90dfe49bcabd87870ece1d2c3408565234e1bac906c2d51f05469e39a93d902f655a423d824b03ee3a5c09051538ece1e1437f80cd01b21d2c3409361309e1e2429285550a4e18c4a35994b2af649bc4f882d5077606648a9872915ea46928a9c7350db605ecac847678ece030c3b380cd01b2) (q (ReplayFast.packedGroup 6 0x251c65448f591ea35fa511c37d16d9257625088f5128e3474c9a935e928f1d4c48ec90b297523d62508d2b11ab5784a51489b9b3635346598d7d094264d49af855d1a5121aea318adf0c7e2b9a303d3c929451376575847d15f111e633888d488e721acc5544338bfe5544abb40d1894212fc4408883265623fc4dd89bd1a490046068858f0022034415486390c5200241de9927086616642cd86810a0e4d9c2398f211e1e65bc2ad8cba88e7154429c44338d021e7478a8009077a1b242cc859b0d821a04283850901a64d9cb169593197503461bb80d08763137423140d98bae54aca0240d380ae446a068c0d30c0e156c340879d00220ec421b80d108f211cc07d80570d02558c06c80dc81a3034c26d84df0ab61a043ce8011098e034415781bb036623d2068c0d30a9e0ec4340855b0f3a137c008843709b611a426382af01a210cc0e98e0f23525ee2068c1cd0a72111406846078762034c2ad870887631574069435d8862649a069c6810762034c2a8879c81a70ec41ae80d30c0d1c261b883908c0f14440088437098e2bd488084df20ce055c8b381bb039e427c7858f7c87630d7400880d309e60b241d8866b15210ec657a83b086bb517c1ae80d3086510de0bc935c8867004434094cb26ba0ac4a2382af06e21c0c31e86350866119cbb786ed31ca292485f43b18c1a10dc584435d8d020d743ce87090e5614bc00880d3059213cc26d877f0bb25ad4549843707622a6221bc60d15f62c6c44d8b2287631214548435d839e07340dd81c701a611140089293098e137c26d80d19e520342069c0d307620d720d3c607034e121466043b1802203ec02b8681098e0aa4ab180db26da0ac4018802d032202a4bc797670aa61e1485f81e516f63dba1aec0d300221a0415482af06ba448c390879d0e5e1cacac6874b30023fc45bd904b236a3f047bd9131244a480c80e804f01c6103c0af82f32a910d762a9853881a7004434080d301f6036c16a82b1048a00c421b976f324d034e008868101a624741ae81c308ce10745ec957300420ec248ec0110e56141c1549447055e551426ec4332f3d0d7606984c706ba136c83f81b70366137c47a435d81a60d74bf78467083a13740fd81d326824bb21aec2af0021034e34081c7037641fc06987830f39034e0e381cf1e5206ec0e68445098e137c26d80d181a20d743b487f50f7e08340699713017210142428f3d1e8633b479748f59f92486c913846b1de1224e32392e91c0d18363238ffb1c0d03669b68e5111263af2008c68101b2004431486392e4e18343b1879d0aa21e16c9385388c1b00443068e968c573a1429c460d81b206ec34080d90022581421099792dd6166431889470e62073475d8e871cda38b46d18df4802303640e380108c0f12340d345bfa8a21d62241c4051b7d11662029754872b18ac31e846086bb1da49c187e1204e04e4472810d1fb9004626f8010864b0eac20183e481a7426cb7b8f78815b1e14aa7401181b206ec00840699fb2413482e9035207e102cbe7401181b200440348553224d01a61ae873101b207340e780110e56131c22284db1e5a01a406880ad0406406c81440ad92963fe40569046802303640dd84df01b200441ae872b039e131c0348fab15e902b67af8f25210901a67be906722023e0484f401189be0d7400880690d02108430680d9039e3cb429781bb039a11143958509098e034405684db02065c3404999430ad103467f68f4f20ee3c7c81940ad8842142402b80930d02183406c852f039a1c94398872b09ae136c05685690cf20c92056c4c70ab64c3c95a895306e2034c48e401189be03640e6835d05063ccc13e8261039e1114398872b1fa203447c48f2d015a00447638483090a5cca068c35d0e5603640e7827d03761cc488a8283039a131c1b0839501a10d867f690d9206642cc97c82f32f7903461ae827d09b6022406c81cd0e561cc414181cf03763ccc297845901a211e41b04459a07644547e8908686c3116447a406981b214bc0dd81cf039a0d7403484df0c0e1114398872b0a1210842df836102063b1cb758093015a121449c45bf9fa2257488090cd1fda43647a790772066591c13880510f865c6c3ec90f52d56288a1b0c0570cb617d4392842106c216fc230863d086610dc9db8f370e623f44392872b09ae43e492a82291b1640ec843911486c31cc439585b501a3115c26385690e963bf4a258787215d01a606c81cf0cb60d7430385a1088a10c423085b5079e137c23480d9039e07341ae87310e563b1c0688fed21b23d3c8598069206503461ae84210a12015c04980d101b2073c0dd81cd0e4a1cc43958703098e254cb4a84d706c20e566e18e2f1bee3c94708436180ae156c8ff86db24aa0d841ca891c9d8f3b1c7cd435d81b2071c1ae4ced91ca03243f3435d89be03640dd8ced06b93e0e3fa87f70fc22304a9b813886bb03647c181cf06b93eae2a791269f07442426390a720de3e060ab810d1ec704e47add5230fc53c966e588e5091a4272676c0d9038e3c942af8cec9e3f23949bf96f69ba30434b224ced89be3c943a580d9039e3cb40e687210e5e1d8c284850709b61e0c3bf85510ab6469429c8f1f19da3f448228ff91f564104a438dd104ea09bc22b82a3221d3c9e1de97f29e4b03643b197d09e170264a924bebaab6) (ReplayFast.packedGroup 6 0x306008855f164102b61bb80ad002203044a980cf0ec22c1a4a9c5510159033e05680cf0ec319d43c79756819f03040568761294623e400880cf16311d860088b2e819f4cac4dd855b15f103062af80ad8ec203049f080cf018202b427989531606251eada854f16122bc4554894715c1254e060854f015a033c5858ad116122bc41be932512164d2c55449078c9e11f447d40cf81821d849f080ce8eeb0df454640cf815a033c54c460787823612067c0c1019e153c30380ad09e60dc43adc75b0dc2528c47c923724d6645c567942d15991d6e56d8aed15f60df492392512649181e3b080ad01822ccca5189010346033c577864f0c0e153c57e4607a10262ac1de87fd1651033e06087610caa10d429795b3036e118a060c0ad0ec2030430380cf06ea2c045848d1315e24d5c0818b050eb62b82067c0c106ea02b454b8761015a0304303877515224d5c08180cf2876518c3798ae8819f2cb40678aec8eeb344c550460796160dd44a940c1815a31740608377160611ce5808ad107f22c22060cc5d0ec202b41bb80c1162a1d0c27984730c0e1dd2239cd1316450306060819183222c6c5798ad329464d5c1be88f9120e2c5a0c8c671163611cc56940c189e603040c88633894218cc1fc9463159918ce56d8eb115d9064627981030c6503060608655032131760568b0b06ee3172377c5370ddd3176056876112a7254c58e8b3315fa040c623d46315dd254e58e89bb1146240ca518b3292971d64b42875691731bdc97840ad86e202b2443c7430de650449a443638dd24fda067c66d06c502b61bb8761015a154c06746b398f64f9462340cf97462e6406786b3110e2e5c1fcd86f06fa52ecc9a890b0a261eac1fc4887991631ec9ab810316d631b43add2df26911ace2ae8cfe819f19c45d08d1319160df4acb93250d4e1accc2e890a815b154c05640c181a217e406040ada75e1d8427980cf015a1d6c303877519aa35c46868c9d0c9e1b849ab837d262635b23bac4a10eea1b84a5188ff11f2220c91b84bf077a1ff4443837d262222e49ab8ce2917332e41e08d18910f329c638477599ce32ac68f867726ae36242c9866d0de61dd4aaf8d848eeb128437283c10c9a497c40084bf06a63fcc44246078caa040c68f8c8129460df447c92372622181c68d475b89e61d6c3ba88870dc2528c47f88f9110648dc5b2837d30de4c4425f83bd0ffa22e49ab8cb70782343a45cccd9078235ca443c7751a2a195c33b869f0e5622e23bac7750ea6518c4858da929751dd625087751d62157465f47758aba321a3adc4f30caa040c3198d1518fe528c1be88f9246e4c443038d108c6719542408c8728761bcc5b586078ce617e434f448189420df4c9a873d2976144c443890b0c4610949268355324e1ab49bc4103a7a21cac1fb40ad819e02b45d889bb1a2664d465540ad819e19c427980ad0322040c23e8cdd18de11ce37094a306fa1dd20c8c9bb17be344cc9a8c76815b033c3b084f30caa02b42ff87fd077a03043388190815b1d8406780ad09e6195439580c10ce21a7c31a9927077a06465dc86e1294623fc47c8883246e4bbc25f41038c0e15cc65188a906fa622a060c3e701a102b6351860b0e6219543ad821b0a121c0c28384c70d4218d4c9393d508664d04ad582110182040c26f82031326252c056895281a326ecc7b99353289033e279876103221cac06780d11bee19dcb2140d187ee345c69684a101a21b84a518f270ff90fde32a982e81a3195434f86350cee649c69683bd01a1033e5e2876109e6033c2398d8119be0fdca51864f0ffa24041de98a288e726ec5ef88a3294a33da1fbcd811aee337c23994a2819f11a40c8872b0ec2142428384f30caa370c04187fd077a0f3c12286330d3e605495b80cf01262a1c52886e11b15033e1228445194a1cbc39584f300ee038410880c1020655bc06781bb039a090c12d803922725cbca048fd120760e348d28481246a0fdc9338c5d1e950fde1fb8ff91eae3cfa6e1c7610caa064439584f30d3e18d4c9383bd1b861b846c58bba9b8736046cb86e51b1506460c887610a1213cc6e1855d1bef345c69694631981370e9e88d171a5a285c25086e1294623fc44184bf077a361cabb86a29b0f195406095950d4120fe1e087fd1b0d06463b08dc30a721a8c10d85090e06141c39287310c1617e42ff8df72aee55cc32b80bf1492074c0c8818f21f205fcb538df7194a0b5c36c954f05820a2c94f829306b600e4176883f20020cbc4518379137650a46c04dc38a1213cc35185ff1bee19542f0957701821a84aca83bd1b8537de5438a6f0c7e29426e1c4691b86365c6bb80d18dc203426e1c6e51b1639846c04d8b89424d3c4dd4ca5994a32d46bfd4a71375344e97f93010ead33f691b8848997717d4779476186e21d824a3c6e328591d863b0801109e60ddc4a3854f197625765838b21165e2bac4ae8af89977154c4a3495d8dc250b24a3c89b128d1d863b0837112b932a61bf94b492bb501c008895d0aa656cc0bf8b2f16625e4c56c495da80e00444ae8947960e2cbc58c8b3115b22c841be894692bb501c008889b913623d62ae88d591aa353c67e8c8f1a6e10acc3799350a25235647a895d11aa0df465048d586fa128446a8c8492bb23d4370895d1942344ca5186710eeb533c3ba495d92ba))) (q (ReplayFast.packedGroup 6 0x19ec1f585fd2dd13bce08e975c9de305b4ad34ecfa7161402763c6712b2d3af6c918d249d6317841e14e978dda1cca743c3bd19753a1633d976a9cc31b3439b4e51ac521cea717c83f0ffa0f3c01c4e118dc637ba707c90d121660c447e4e05aeca0ce257ec49f15f917261ef85c88bf719cc2fd96429bef1b8ca3e4dc38e021bb4ae34afd8dd22bf26dbc6fd05c223a26c7c6f51aad36361b994e286af0df41ab932684f74dbc8e5422d845a09ea6c5c0e7215918b631686350d35362636186cb0e6935ceca098949adb351c8188fe89ab7179c0718f9c86c70554a9f83632f75329e04e80e9194e3e3423e96b29a9b381ca518b069a8700241de8db69a6f2a341bd8a8a993b327487044dd9ffa1372695d72120ed180e7a785711ef918063018601012534a66d692769a3f026404e8f2e9a3718b431a869e9a23056c0b08fd49a1f1dbc3ce471b8e4e1c6c36d4ce39fc2590a66ec62f0c6e1a7a238d0db08e2433a659c7170e4605b4b7140a78e9a14742ab80a70c8532b6c9c917a822b5cb408a95f8994f038c652cf8d2bd653e264ed1c50732467a647c30329253236325980e98f70f6c1ec80912d4131de08696ac98df3bcc12347138e3e1c4c36d4c5f9d9e641a62ec7ad31b511ce0d38472987b0b943829630981f1b8c3708c1293271c144c94b2f8812483a596cc570eed2c5e37086df0dc6303a582c66925ed2c0e37595d495fb0b6cc0b48df8cd2237a56ac1950a5527d6246926886b327d41ac494795a22b5c1e08acc86b30d644a34607834e363a1acc35928c2181a41fc2430105181e56a875b06b2607c2ab8607192a32b46558c7119024f3448587ab26163232303cad506b206540ea8557303e1d6c8ef90e3211e4af482a860715fa356c6748d43099a474ca17883f23992bf69f2969d01e64762303cd5919ce350426691d3285e47343fe860695ab1d6c56a875b072260848e34af98d861b2c3994af3aaee1cca578c26f18792ba61498038943b09cc99d495d8e9a4cda1acc359128f1e748f34939a996500247ac3d52f710d661ac85670ac61d3c14a86570da658fc0fd945691774e6444dc8a30e791d8638293b288671824219435986b21d6e8ef90e30ae247621acc75b21c62f0c5e2837d27ca471c1ac85670402080c82a981d1f691d6e64a8cad19563274c848c8c8c57195c98b447399ea11f46954437a1da3d8486a419189425e62069c4210d3d0346004840f08063c1a060ca1d14aa0f044f740ad8182163c05640c181a2141c0569633001218e42cc86290182287452a83c1324e27ba060c0d10182141c05696330c6218a400880d3032211cc395872f0d3e00240218599055210dcb2d8f211d6e412c725996f02c6219452994f088e702b40698f22832302b40698009098e00740c8872b0e5e38a47908eb7081e09d426f831b8012010c0b88e0b00a21d820c8c0d309b60c6a069c0c1015a18c436a86d70d9e18a436085090e06141c0e681bb039e11cc2a9854f09be4f1444d872b2ebe1a82068c0c10a0e02b431886d50c761b5c36785990c52166c36085090e0613cc0c885530aa200ec26f854f01a2073429781bb039e18ac1b78379128e034c395889b278a24ec49e94e91285034e31886d50dae1b3c2cc86290d821a6c2f080d3278a24ac49d88bb125118ae06881cf037614bc0e6803b0c621b5436b86cf0c521b04279875b0e5618ac44dd2930d3d1d6e01d86310daa1b5c36786290d8213cc0e6852f0376073c069862ba78a1d6c49640d381a61a820c8c371018202b444d862b0f1e064401d489b815a166c26384df09b618ac395872f08e6226c02d8be11d06382c7828f212f9a3ada44dce0502e20024021801d1c163c147908eb71c52100c13a876182b204349f64633a692645c5b5462b815a11cc791431b815a002436085090e06141c263801d0636034c6e78f0f1c521f4c782431b815a0c6c06044738a0e02b4b19862a81830dc405680c1002213cc2a9854f01a214bc4ae40d192423c22060c7610022157c44d40ad86ee02b42a883710c6502b6239837501a2030449c80ac818303445cc847301a2157cca980ad14b6298452189b911ea266a056c5070a1202b446a80c091eb1bdc1bf82d927f5030606880111642034406080d1002211ccca98c5f1a7e36343708d6f0942363c37b837f25d60b64613447391ea11cc06880ad0a12141c49c88d491eb0ddc2af863389b611cc78180d111ea18ca4a9c257007123d652d8a6112aa295c37996608c6711cc05685090a0e2352239c011178203461b880d10c6602b4284855f0a0e11ca319c6330ec3004454f46338abe03461bb80d0890319dcca340d18ec202b4284850701a211ce49088d4832311cc27984810c660fe40c84633a94623fc44186e115a612843198d13097e19541ae8ace89032c2456d8b1b0c66195424040d18ec202b428485070aa623d406888d512aa286c1fc8a2881a3141c28480ad0ec2154c47a82d105a62354ab489551e060df406883f912e50346527962701a227fcca48a1486bb0ef41ae48f58a0e142405687611316235616882d301251d861bb80110ec22c1c3b08011165e2354a518ad9144623e491b926b29fd23560088b308ec300443b08d4f1a9a323c1fc85531a6d1d862a980110ec223d46be47618022157446a8d9b196634a4067d9351375) (q (ReplayFast.packedGroup 6 0xe746ef8eb52c9212e40064a538d321e72260ca2d1e1a00241de96531cb6003425c8e4d0981003e00781732f22003c5298ddb2c824af46fc818b8012392c7878e29031636f26edca531c6607340074a5394a6378c7254a539e1a593417c8009008616644328ddb0e5a378cb208f191cd23c840b2826f0b4e294cb994de38396003a6eece670ae239926edc00f03963c8a36ac009077a1b2436a86cf0b321b041408f4c9baf15941c385629b57377400449eb9bae0022007c2f900120ef4786800f116e59044f580a3a0de00242cc80c1014604147098f1893d73f3c007c00f05f200241de86390c5206e4230858f1fcd251e00483bd0c7218a4822400f801e5084007962b0e5a27ac14282f900120ef431c862905521d8c3c281cf0d8e3c5c6d389471bb5053e276814e928f05b46d38009077a18e431499271cfe1b5c2cd859d2806232c7008dab09da0ffc2ab8555128d36ae786800900860ef42118ef9243a36aa6edc2a90e5a1b1c78b8f0d1cfe00240218171208236ae3d988c1001259ccb418e249b4f58ec6d3400f9c36378c39689eb1e1a39fc00480430552073c6ed800f0d8e36ac78b933c9bc7416470d49ebb2d6073c4f54bdb90ca2f6a50cc20129e527ae31d86292c9a0b0218dc0090b3227ac50c83c1146d0be636486c105f21cdc8bb879b2c0a37ecbc88dfb0d821b2417c87370f3645dc18d856f2c7a541c8bb9625014604146f14dfb85f245dc18d963d2a0e0be48bb963d1c7e18ec18d86c10d921cdc3cd960503c23c342b786290b36167c0e592bd026605c4082966318c64a6c20d8dd91c6e38c46fd8ecb041a1fd43f08dfd2d5a098c7334e3f86361b0436482f90e6e15ec0ea4e179bbe3ad4b288e1685f30c6cb2682f92a0d38ceb2695069bfb39f4b568e809bf737ec1318dfc85f30c6c72b8f0d0ade072c2c6872d2c9a4af431d862905f21b1c15f42f99bf205c417c8e3e9c6338c41318e329caf0c6c72b8e8b276a15ec0ed4e8b8ade395c396904c9caf593472b93b50f360c6c9bb8e49850a4b32709d3751be1375e7248dd72ca2384a72bc72d0b1a06e472b4de380123b4c9ba8de29caf15bc3968009277e3c7270dc0091da6378cb288e1a9bbb3a6c9b98ddc86373cc40d98f3120ba45dcb1e81cd257a0c6a516ce8b145a09ac72b505d9e624174786856f0b36167c396964d039a4af4bb28df902e23c5c71fd0411c6d37e671f8df89c6f002402197331c95078671b81e11c913cc68388f3120ba1e6c83b400f9e1a00247248e47001e375a83bd17732f25edc8bb963d1ca941c62b790709e1b0024205840d1e1941c60db81cf1f9d3cc682e856f0e5a3cc48388009077a596c83750719e6215bc0db8fce9e6315ec82e4e7facf65a2a6edc00910ca3cc47248e47001f003c6d34947807600242cc837d128d36ae0048dab1d0239fc0078ddaa0df002478c8f0f1be2003c6de505d8b1a07342c6856f20b3073c826c0091e3a10340048f1d1e2a37d40078dc0a09300241de95ae9dd700247758de52ca23872822c7630f09382e1419964863705c4004859b0b3a3c647148e691d6e382c206826d066e04343f3831b2d5a131cb8c8f049c6f059c0b28e369d1728b47454df99c92056c6fc504180a601446fe503f81d2181281cc4152df540d6100960096af2d5ca5950319b522e02800c7e709d5181623586048d2b47cc2b891f689bb1374800468f8d1e1a52702d7c71c0940ae7f082bd28f24b641234e058ace4cd42b543339c0a0cca814c74f052a1a5c3214d2b9a56428a813c02f004a00b414b949699db440c67650238d22037280dc6c5133a62ca802c4130822485a800caf51641004600880849ffb287cc094fed9fc251e423d4fdf82c205947ef4ceda1ee3fb47ce9033283e33b487d4ffb84d200527fcc20120052fae3888bea9fdf03cc3ee4fd99fb24124827830522953dfe1f996068c07180c7bf4feb8e063e942784fe984ea45127ecd04906060c0481c4e538ba6394a4f8cfd902c627c27ecd0d502be3faa6b6c57121b50f9e1fb865507ce4ada6a3c6551a36118215dcd471ad90a9e15382bb0c85370e50f92392fd24adcb498dc29faf287c12297e89fab487c80e84b924053f3e0048df11c52594478c4fb9a9660df42394d6da06235b40ad8fce9f373ee47cd9221081e48027e9c1071c693ee62088fb89f8300fc0208fee9f73102c20992089f573eac8c9826522bd3eae1348273227d3e6e206841524093e26284850701253e062fa83c29ef70f3caca4f7980a2013c7c54f6f86fe1bdc9c7931c8c0f467482891730c0e3ec27b0d0710ae242327abd3d712ad3d3e37b98f69e7f1cb49f598b29e67163c79949ad86fa26b26c5c5712ec5181e6c5914c88e711cc3034c0398065c1a79bc387106d3cce14a86611fc251e43214c038ade44d46014e6b811239aa67ec1611fa52d5e1bd95ff16ad21bec6d886f11d522a62428577115622a497e8cfc9b9b1be46e64f2da49a59ba46ed2d30c26237235fc4a327dd181620286be87a31bb430283d09e4f5ed469d4c658df21bf46324f2586fe2d424a9c6fd1dc90fc638797ed2d960fc44a94cef937a33ba582c6f5160930e61bf8c389e3f10ac2148c6a9e171bd41be987f15fa242a443c593110d3c261be86ba9e0f11fcbba47998f3265c277ed775114117f661d939287d7) (ReplayFast.packedGroup 6 0x5cba18ec009063925f6004953289df00242774979801256924a3c009295523ce00495d491a70024ad648b780124ab2432c00925c51e9e00490f88f33002494b478d80124a72321c0090c851b6e00486da8f0b26ec93293248ec72c244dd8afa8e130eac1f246d7b0d255843708c0a8dab1b349d946d3807e560a367d7af317d18ce47c923724d618ca364d3e532291b1e32b829502451b066a492a71b2501fe019807e8d3319c43368b8c8c774c445da46398cd24b547034631a49e31f2314c6c51cc1186620d936a8c2f1bd458745e5af6a2c2a2cfc0090e4e3b9a2ced70917d5166e22b90ae8b331e343cc458f8162356a2c2c2d31b0d02b60ac80ac89fb195c36944c18dea319224dd2df31d6234a18dc04f22810be620284fc847b192411e4259807a271a0f0c16512f1068601f971a82e3010457840bd88b602f2091c74f2c7d034630c8616815b099c8b2403b880e54e2007c6e527c5003602087a6801303440068123034207840d480ad0076003c02e805700fa00340b8800883c302b401d800f00ee003447981d8834302b4004803b001e017402b807d001a06ac0b8d7371c523c146e78f0f098e1f4a091c03b0b020032068c03b003a003c03e800d01831604b9b40ad801a02b4068403b82e2003c00680091b6a07146a1831b0b32048c060863b038e1b5c0d7836d040e1b2490381ef21fa163c29c8559007626b4a2c8db313d1048e09185830019048e091817180120ef445b800f00b201746da8b8b0635048e091863b001a06bc36b81c706da18a4360800f0d921cccb1287370c621a84a8597c10076543487e89ad1ddd048e2be800c801f048c0078ed68247003c00680d1838a2f9a051cc1117e60f04617400f801e007400681790d921b0405181230e6a162c0e181ad037e49bc10c86c90d9e0342091c00f0e5e02b479140a3801e0034398872b004207842f2400f801a06fc00780a3001a071c00483bd116e0aa42cc81c31e323c847878dbd1be265bc22584b9198d028e00786c10d92028c39b8c630d32558a068c1ed03d24a62051c00f001a2384360872d02021b240bb8af32ac5003e31d862901461b2436087390daa003a056c1c70019028eb1e863b0c52003e16081c3001b003c0688259001a02b439580a330ce2f8402d80590b3259c4b35898d133e280476d40a3801e3b5c051800f0981028e12c80d12ce2003cb35800d015a1cac00483bd0c7618a42cd859f2cb6028c0ea81db1c424a6c73489f11d0605c49f440a38146034400796710c762322051c58f001e0be429c80a301a2167c2ce8199001e4d3405682592ce259ac17c849b0f1e048c0d08201072106860d08e3a824702ec091449b8f3a1e0c2aa8c0331250be6006857f01590966068800f2ce2541c00687310e5e18c4314869b1c9203420f0c6c90c621664314859b0d821a84705873481a30034056800f0e5e598a056c00f1dbd028e2cf859d0a7206640e8400f8b361674006801d31de028c39580d1015a1cbc0f081c904b20aa400781b30012392c7878eb7209636f471481630896126a0f0c00f0b361674006801d31de02b412c82a90012010c051872f0e5607842c78e4b1cd227c4790886515e21a04008879c83c302b4051800d0e561cbc007859b0b3a0074c778259055215bc0048043077a392c78789f1209625f2056c00d01461cbc007962081473c8c007c1cd001d007628280ac801f00241de86390c52003c00686c90d82028c39a8585003a02b4042878f324e00242cc89470ab22c1c57583c116490076051801d0d921b040078735001a1614056876300761e740dd81cf05f2073c0dd81e085f31b5cb38863b06de4d14a8789ad1bca39dc72e8e1d1b463ab20f0d94b0d921b3c384820104064a6200ec00d0d921b04051800f0e6a16140568009077a18c431c85990c521a7c0dd992703c2007495a800d010a18ec36b878306de543c54f85611d2a46945ab8bc0803b18a40e7801c83c318a4318800f0d3e003436486c101463acc39a400f801a1cac0f081bb001d078631885990c52166cb3882830d426592007c0a3001a1cac0f0859b0b3a003c05698ef04b200247278f151cda37d47168ebb04da3c6cb5541e1814600343959610814706ec051418b815a1d9a051c00d0e621b54397859b0b3a003c05698ef1df2073c72a86c71e2e00240218e4f1e2a37d47168dc102ba5c6a00ec63b0581003e2bc800d803a3b5c00781b50019007600781b30019003e00e9641001e028c8bb963d001a06e4a8340a3803a00340dd9640803b0034007917705f2028cb1e966b1336007455640a3801a0be40dd8009077a3c3445b80a2801b003476b800f0f0a0034b2081e1055e062a3c2c00f2cc6003c8bb863b0c5258f4160800d2c8207247e742598d8e3762006c00d04b213060e58be684b30734006c00d001e598c36086c9001e1cdc8bb8699059258f4b3585e105f2163ca1085990b36308c6128c0d184e30a437289c4801b1b04364800f0e6e1d8c8bb82f900120ef431c86290f0a14440e784612c7a003434c8a530f06155412c8da70982391cb0c8c0289832194b29956b1cb50966007800913d63bac1cc8e16801b003c0f0800917b628b40068da704b2391c824800684b300241de84c12ca6396c6ee96492d561f6c3e29674801b003c4f58dab17b63c3400483bd04b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1741f848df8cc2330c65b842f19160dd43348b77283210943cc88df02fe18dc1b682d716ea128c37a92dd1c1e2ce2661ccb716f2253ec5085310c5e4b1a217ccb706ea322c5bb894f069e27ecab38cdb2d0e339437a877712221eb448592fd121a222c251851531ba144c664842f09ea516426a926d0ae6082c0868405030a125c43e87f0996f2d7459c8c8b16ee1aec5ba4c8b8ee20dfc8188375151e4cc45a64c638f1657c2054d44b0152037a628d3dd0a25312e32386a4988f0cbc2604c418d22190a59ac2db0dc65354ab048258dc6558416d882495d30b8459a44c1935a130214bc29715d10326074846b019130e6b0081d098472bf45808be38f3657625d9d4492c612c761ef93fe960315e43cd86d50e0a14cc29693b3162e2c042a298190a922a4cc0c86750e0a4ecc4358c470cae1a6c2f0875512024d6458e992317652c7665b8cd911de333a580c79b0daa14b4299870527662c5c5808b1d17c633349ed8d310a8e2c2a5f1c63305c60dc4a01945702fe0de4a5b88a3265118ce58b8632963b34ec69a8cc30cda1bcc327944496031c149d98b170a662c0458e82e317c6500c0bf949d1146240ca318cee97c7588ca1d4b1d8c66518c5c046338c661d5a580c70527662c5c2968533160227dc171865706e2500c48481b518f6609a4fbc9f716392c0638293b3162e14b4ca98bbb13ef2d944d4d91b0ead269e5769579164d22e632b87988dab1b541c9854d1aa51b5657e83930a8a14b429985492c5e153436a8ae116022c5c9ed8afe8dab21ac54b46b38cae1a6a1c9c53507261acc599853507261acc6a88c370dd214b46c084a10a6633dc9d78afd0daa227c92546d58f3630dc63494d31b321c049d985471b2e254c6b446b3872614d43598b09072614d43598c530a5a34e42a58cff117254142a38d2e8d670e4c29a86b3159214d41c986b315fa14cc5f1837f0d021b544fb8aed0dee4fd4611861d1352269c3128c2e97c71acc1c9852d160b14d458d46b3872614d45ac85350a660e4c359854b0dab128437b837f310e32fcc3e86f727e91ace1c9852d0c7714d45dc461186fa30e21c9c6b307262e8a260cb5b06f62dc21c9cafd072618ec3598b050cae1e6c29985472bde2f8c30894630982334a12ec03704b91ace5828533072618ec2a586d50d66310236acafd07262c1432b879b2bde1b52582c52d177614b431d8afd07262c146284c478c9e192c66b4b05af92195c3cd854b0a8e57bc6258c571d8e2d9236ac547160918ee57e879b072614b429981930daa4d94a0183790d8a0b5c3668e7b0e664ecc2f08b170a8e2eec31d8c5712161eac6238d43093e4baa623d3df19851b5657e839303261e6c10d853326ca195c14a837128060de436286cd0c5239ec39993b30bc262cc15f868f0a8e109436a991319962dd236acba318c62e021c9cafd0a5a14cc1c986d50cae2ad45dd8c5116ca1b843cd95ef27ca310c9598c5a8dab0e4c57e879b0a662ad432b95ef188e1b546208ccb0a861ace98286b2988f311c5854c6385322f2a36ac4a119c2322c214991287272bf43cd83932fb21b546314ce18a862c12665d2df1659322e5a688b916e5318e32b829506e25f64a718629316606e41624b0598ae50ea27ec4fd2fb12bf6631854d18c614b429a8c8b19c22c146c08ca31afa34e457e85471aa92bf61be86f525ba242c57e8c1e960b322c29a8bd3191614d42998b7f0a6a14cc6318c8b19c2361c6658b05272a32ca582cb050a8e3262665c6690a8e332a6c3cc8b1a0714d45eb4cd199a2637465f4ce1991614b429a8bb9191614d45e98c6332a63382665cccb1ce234ba670c5350a66322c5bf853519162f5c5d08ce10a6a14cc29693af09422d6498f890d0dee1c0c5a386e929a63b945e78c6d179133865828bac991714b46818bb71a0614b46318c8b1776151c5b28ce10dea2e92670c6692b2d322e6708d031b0d314662893e51915361e2968bbb1b0e1b84792971f16a1361e628931f12161eac36b4d0398c6340c6adcbd5173e151cc848baa9a07318c2998d031ab62dd4c84854716ed356e24d8d038a662e04a318ba299c3654c6314c6d8dda17d432e9432988331049f28c6c98c7318c6704c4b9896340cbea8c7e98c7318c6a9c5351541318e6318d530a662c1ca318aea9aa714cc2a486471526518c7808ade9a87333cc918d5298c7318c670c52d152d32ce670924a98c714cc6318a8f0a6a32cc5504ce191462444c834cc78dc62aa2659d46309362c1a631c53318c62bba632c2991b2d318e585853528c62cca613ce87179502a60548642984b128cc434c238dd20dfc16c84a101a24fd22e4c6f90b91002600490268d1f00243474c0b80123812601c00920452fce0049028854f00241534beb80123bc238dc0090e35029e00480a697cf0024659471380121c4a5f0c00919c12576004895c8c5700243154bdb801257e208ac00902292c0e0048b0297170024b7140dd801203725abc00921fd0a9600482a4854700241514b2580125d0a587c0092da929260048a4895f700247f844e78012139a578c0091dcd2616004898494a700248ab429d80120a72516c0092a850b1e00482c69403002492a49f180125ea2425c00910950526004814893d7002498649c780124a324e2c009278d267e004946482430024090498d8012) (q (ReplayFast.packedGroup 6 0x465a2e6d7051f51167eade91168a0b09bc134911722860c649e744638822101420591952316461c23b84db285d0fa607991908727058c0ab815d22d6411c7ff833782225cb2004c657001104be083833705e604ba1afc289251107ae8db8f65236231847d6417d872607ac017829506e2563c0c981970cc60d7c3c6842513d6580c997817f1192090c97d80c307d205f452e81db0a6e3a8cb6393c10a090ec6b8e902082fb0dc40f582952b1e064c331839307d22324121932f018605f40ed83b1011e4d720bec66306e207acac78193005e4cbc14a88c925f60d7c4f581970f1a0e4c1f4817f2c06090c114827f0a6e06bc2cf8ea3084a27ac282856913d60b243a797232192118c0be95d11fd61cec36e841b0bc223544328ab91592630c563459f8cc60dc40f5958f032600bc0d78295032e0d7c3c6853725f627ac1c9842502fe580c4648243045200dc2828ea30e9e4f0438e87290db6135c259450597322c8c58a8b1f0c96008a231c4f30f4e3e2436e82d310ca2ae456498d9158d0fa61b8958f052a232412180c3036a0fa21c9c1eb052a0dc44648243018614cc1c9977d07d35a942334393955a085c1b8829511925264997435f8186198c31a835f0a66118a1afc37103d6563c0c9932f052a2324121803704fe4bec06195952d460f5c1af96170ad10d7e33a82d483d707ac0cbc2eb032e500a0f5c0c306e20a54a8a81eb25b22324997827f0cc60e4ca0186cd05c60d7c34898d68727030c1b882952a2a07ac96c819703363dec01c435f83d6532c16a8133020257ec0e883cf30a90cc632885ff0ffa1bb4556879b2766635cbc7924900563cec9d241ad955a1e6c28287032bae0cc456188bf0e761b0c36286dd0b3e0e4c31f85cd0a8a14ec2be86a3035a2ccc3608b0a835b05dca008d9f11c20a1414a81ad11965cfc18c84f102fe06a41af819703360f541f48039045e08c4a7a98471bde34ea2e6c5050e061e6c19888bf0d86367c1c9873b02ee167c36295d7155a17342be86a3050a2384a0098790c660a540d688cb2e7e13c40d588f48d83518c4fb463f84260e4a2e6c5050f360cc445f87032bae2b0c39d859f072615bc29d8547164e2c6c3618d9f0d462384c3c84010dba131c58483c10b9a015436043938a0a1e6c198873b0e0622fc3618d9f0a8a16341c9834b0d46151c6118ac30c7e14ec2a1859f0dba575c5568b090e4e23547cd84c70ade61e421183dd164e17361e08b1b24961b0445080530b9a29da393c6dd098e15bc1de83db07b2105c2008031006a1af49a3939b1f422c6c360c4290942492c9fb88a1113e068c44184c302c2140444a8b270c9a0a64c78844d08a603bc32c463f8a0a1e6c1988ac30a8a151c2c68c231665167e19885470a76150c56195d7155a2bb4571886b15c106b61b781ad2b990cc629d8331155a167c2a38ae28b3f3dd419885472bae2ab42a18ae715da2b7c31f8ae086633dd43cd85050a8a32e41c985470bf22c0429d8b050bc2575c3818aad0436150c6328cc30e4e167c31483310d821d8a198c379066209242e588bd25fa1d8a393c5e10e06269c36186c50e4e1dec1bc95e89987352414c8d92934f1c0c4d38b0898cb31946a846c19142227436088a31222330a65cc60b19721824c0d85050f361632661ccc326223192662c64f162e1d52661cd5126223522582c6091972182cc0d85470bf214143cd858d16022c1265cc5e12bae141455692a50a8e2c82523ca471496286ca219310964324a44968935053224ea57bca691452293c14c89fe95b7280c5188a51053229ba567c961130e262c4b9930512b12ac64968f0112692ab60618aad0bfe1e6c29997fc955b1e6c99c4aa781e65f6a4a0c10d061204da491c097009e03ac01e831b2e65131618484c5018d219617e8865003a1424a00892332662aba491c55b124664cc5534923924664cc5564923890a4772432d90319720bf4be5894105fa24e437686dd0ab60b2439d85e1050e2b3caba92cd32ee19e42a8892310ca0dc4bc6823115622b6cc6198bd15ed2b6e9e08b2095632ac4591833d23712b3e5678ad931862b6a65cc2fd0dd6250649c95d09247137429c9226904b00fc0208941104a248a645cfa3060a3e3a5c5d39f1715133e45b972c8993133c264906a899748642659060983310a4341828b2ef130361bb927297fb1e2c92e46e5a806490492146459a1e62a2067c55d0a8e322c2a98bfd181a033c1be990712164bf43228d19137634f2322c6e50dd619141be990712164bf4c318c1919f6492c65c8cb78a6e516a60cc37d320e242c4878875034610ac60c8cb686a70d4c28c4cb786ee5134662847f2f49306697e89ba8dcb0df4c83890b0f561b94c348bc28dcb1b7c3728d40981b151c2a9855d19162ff46b78d6b06fa641c48587ab181a35c436f9868981b151c2a98c8b1ade0df4c83890f0aba2ff46b5890b249a1bac1be8c192cde0a2c31183770cc234cca26977919a92ff6c318bfd1a1a35bc1be9907121e242c9268c19269659bc6b886232e2a3c1c66a4bfd97fa033e68e80cf1a7d2ff65fe8c0d30c60df4c83890f12164bf4926966f0c4648f467d97151e0e3312606c37d320e242c9a58bc297fb2ff4215837d196e30a4c898c0c996f5c546068cb317dd322e2af8547178922a64dd88a311520e6c39e43f1afda) (ReplayFast.packedGroup 6 0x23040449195061a411c0628fa90b9a43340c590852302362c26384cd2d1e462a0c5c0c507c1011e18690470b9a43343f18047043a23946e8818b1ffd08761869047008e02248ca80c51f5213348c584772ca9011e02385cd018a3ea41019002808f17348668f5f01d61f8c3fb830d208e055c0628fa9008e08340fc8203210a460c0fe809905fa0deca0d821c81131734866830d208e055c0628fa908c6465c0fc8203210a460c08680890fc604dc2cf8f5f013232b41bd81cd043b561c10e87ee8113465c2e081cb0b8223040628fa90b9a43348c88203230607e47539181073202222e0c7ed0fae23041869047018a3ea42e690cd232207e4842810d09e63ffcb648b4b0dd2167c7af80992c8e4e349fb81868b3f173486680c51f52080c8cb81cf1959118e8c8830d208e173486680f302ae01440628fa9008e07e41018463210a460cb9e83992d3a1fec8b582fd06121cc48a191990cb2167a186c0c503fe3ea217fc1cf232d0316062908503f6031484285cd219a45bc656424f803a143a10ec5cd219a3ffc0ae801f0fb21f94b6497bb1ba207f427a833d098e0bf48ca916b02e705ecb14850e818b05fc2e690cd018a3a9475094170f9a1f2c3ec87e50fda0874124824f208e08140ab8dd103fa0de437e81731ffe5b24bdd830d1f1905ce0b9916b0b9a4334a0b87cb118245ec2e0970f222e093c82387cd0fca07f417f8dd10dfa05fc062820506f204340ab87ed013a039402781df1f1a061419e84a30bed170615a85c08bef131c403801f0082235c3db835509ee20ec8ca888b2c3e134c201918682e7173486694170f9a1f94127904702e607f21eac5712321093e95e821d0b9a093c801827782da5bba127c5cd219a505c7ff87cd0fb20874023832b119645acb559117256a1d9493f424d860a07f210ec5cd219a0274a0b827722860f5488b87cd1022098c10e824f0df617dc126917a82e70bf40b98047069917de3e587ed0f9a1f642e690cd1d4a3a847ff815d02125b24bdd96ab030a061c25088e706f65e221eac5cd219a505c3e587ed0f9a1f6404e823107aa3ffc0ae81092d925eec0c282db0dd20cf41bd839f103e0bda1eac2fd257a411c182916b06a305ccae542778b9a4334a0b87cd0fca07f482383d504ee04241a843d58b9a4334a0b87cd0fca07f4823815d06a34af47ff42778b9a4334a0b87cb0fda02743e68811228622340c381850fca07f482388c10fb209dc1bc8399195a0d4495e8fff2d925eec25086e9232e0bdc0e7881d1ebe4cac9c0898084ef173486694170f9a1f940fe90470402460a0fec15729f902266ea916a808f0224360804703f64212044c633008f011c00f957b003a45ea023c0470676022482385cd1ff10226023919502ce0224222826100a217348668277118226047af83d50fce07f48cb43d5808e043419d9493060a539c8a14277808e1734866810d00a2059c13087e3191e524c8c183050406450c7d4827d04ee03948cc9117082a01043d941fd88b646447f79186811307f4044919683fb1b747af85cd219a09840ff9191208e118cb6d40898b9a433436e8f5f008e058c0fe833b07aa02247fc904687ab3ea42ea90cd277207347ff83d508d25484245848923210f5613091910342104c8c3919907aa17dc95b46dd808e17348668727232d07f60fe85cd219907f636e90852316011c19d8261040e1d8c7af878d1f52464420296db03fa411a3c6c163232210144914727840e1c9a3b1d197040e011c393c33b039e4ee236ec6dd03c6433236ec1fb040e1b06023833b200507f60fe900287c307e47d44047808e0f848cb418b83624212023d16b0b9a433414491991ebe011c10081fb208e4214360808984c25b6c8c840478b9a43347af8281222e01040448091011a4a3c8a1821d051209848c180471f52062c0ff90468d83104c8c8418b84c20224048808d251e0a2414091172286087402085cd219a3d7c8c180471f5203ac8cc815703164654b4f87e7128207e4842418b8122007c0c58cac8b8359d47af424d839a465a023c0eb2286014c8cc8097018e1f34408824d049e0bf418485c1216a411c023919502ca620a31fc0e3098918ce31990848b9b45ec0e39196803f465c00f81f38c7e433206fc7c32ce5007e2b783930d8242140dc8f5f01d608343fb88c10b9a07cc3609085003e411c05294ef297a150c06f46c1872615bcb278f5f07c3073c8bd41f3803e411c2b781f303e242141f08fff02ba1b040e7964f1ebd1b0600f904703e607f465643e1803e411c0f981fd039a32b20f9c1f3210a0f848c881cb0af23d7cba9919487c33ea40f9908501ca081c299856f1ffe0f840ae820d0fea4e0ca7c91912f665bfc2bc98c883e7007c82381bb03e632b200fd191003e465c0e58f5f003e1b0486680f302ae15bc10687f50fee1f8446086dd2d7202d48c384452dfe462c8cb81b50af2421463b91948dbb465c04c81b52109007e36090cd01e6465c0ab856f1d4a3a847ff8107003e3d7c10692af0fea1fdc3f088c10fae5914b408013093e0bf437e82d90dd21ef444086d509e65a0c25f401fa32e007c2bc9194803f1b0486691970ade007c0dc9084803f13cc7ff810701e65cf43fa923b255e4e0c26384cd3192007c8c546c18afa465a31fc1c722f5007eb47942f1f5224dc00f4633835e))) (q (ReplayFast.packedGroup 6 0x248440f823d0cd61bacb1c85630d6e27a44f698350ef11ade375945b2c720ddc33087430cd61924213886517b20b0c7f0828b0e1a21241ea97752f561adc531484994960df491f423d8dd601dc03d88490c92516c1bb963910ca0b5411e4865884e02c40dc81c508a261844338379311508f6330866b0e923ccc16189d313aa0a2c454823c9093237c4e78553305627a44f68f4f1361207e3758a03084e19acb1c8a3114a226ec4e588a12eea29ba393c78b0dd61c9c246881f10631bac65b481f94061e9e46f855d12511db6360857f1502296c3b699430efe29e43d38a4f103e250c2b0855f142a28fc43984f51451207e02e8057090a123450a994713fd1e9e2ac89428edb15fc3ce47538aae2482360c57f0f2a1e3c2efca29150e01747818a790de6296c2ef8a3f0d82652450a98f7149e154c49046c180ba3c0c53c9349121e068c33686f3005601f44ff83d325ee1ff45278a690a9e62ac50a45dfa6922434445866d00ba015c27a8dcd142a6254212843b2832293a2bfc57f0bbe1e5c3cd86c115021d4c5268541127d1d4e9a4890b0ea6289a360c6c10eda293c33686f30f4e27fc97b8a288f4f1e9ca848a148f4f28a4250951926911e360ea82b503a51db62a089428d834d2448587ab2ac21b043d3853d1332126ca84898e8d834d2448587ab2ac2191c3b6878d0a761b0424d89988f4f55844c8478daac2265a3b6d34912161eacab08647121e21d41ef89570d83263c4ca8f0128be26622efc7910d8115fe2bf87910f2e1db42ef8a0f14f214f42a18a4b1472642451245df80ba016c38085df0cf625823b6c05d00b6285c53f867b291915fe2bf87970f3629e453986470eda28922bfc57f0af6650c02e805b0f2e1e6c38085df0bba18dc31a85f50e5a1b04234878d130e25444bd924f12aa511c1b892d1159d1e3602e805b00b25c2419a83790db20b8c99284f112161eac4c3878d147a276c98389a48f1b55844a6476d9e02292c2a0893c8ed7151c49f4763973237b452c4727996e60ca36eca3d09ea289a360d7b5146115a62b4930f0acd1ab61008af08d2b4f243ac46898c9e62943ae46338cd662422fbc42b0d5a1ae462845e783ae61ec0ed45cd85b62ba22e0c6630526190a2cfc4310cc6190a2c7c4a30b2637da282c6e92fc913be327867127be24040d1887524c613666e393a8891f16cc36d4481a8d655c439944638ca2635a1f4c4a1085250921bac3750ed90f8641e890f29fd0f56450890f1c46144a00cc4090b8e00641f2439384e209d434443638e22367c500432f8d2a43c2186c1d503b2097607e8218849b22844878848843b31b4aa741f38c9e1daa0e4c11928d106ce277931882b310642bc9558827704ec7db81c71f9104ee7db8f9d02b204ec12e41598bce03c4157801e827701647c78107007e055c09d82fd064204dc0ac87e6827704ec7d6807900f60d320c5c7ef0311056602c8f8f02aa04ec7d6805d1f7e016c7d180291ff63f2c0ac873104c63f1c7cf84b906c5056602d8fa300ba3efc02c8f8f02aa3fec7e5813b1f5a175499d8407031504ee02d80591f1e322c186813b02b208747c3415983923cbc01e830d00ba3efc015832f0b1e056420484031f963ef4aa0824d1f3d0566186805b00b23e8c7c7815903e604347c981b31f6d0cbe0e08fc8839307247db413b865e3e7c09d82b51f6d04ee014832f1f3e0c3402d805919163e8c1338f8f02b201747df85d51e5e00f4c338f8702761f9c7db82a9003e03b4b2b801508063f2c1b1d6e11f790cbe1798f871f6e07347e4430d861a01647c7805d1f7e13347e384c7067601e403e850f30ce16047c38f9d05e658547cf82a91f6d0c3618680591f1e016c7d1832f106202b2197c05d1f7e3f0c202805b00b2322c48b8f8f099a3f1c7d1826702b217542c4933b1f3a16044dc84870926123c4d989c1090226c2186cfc300ba3efc02c805b06760cbc7c784cd1f8e3e8c1338159015a20c448a85891f3a160417fc1ef240d093602d80591f1e322c126825db0ce3e1a126c2f3043b536409d41f384ce0c1471a418b8e623f1a062c3ab008601541378073108662dc24681708113014c9fe401fa32e007c0f9404781fa602200fd17b003e45bc842401fa2f60bfc0449195003e3d7c0238175257a411c062916b043a062c287421d811246542008421232243448cc40c58112465402392bd208e04347af839304ba024420084211eb646448cc81372db609bc13482fd222e56f48a14047843a3d7c04c817f011246541c98fff0212011c823824d04ba10048c891812db61f0c3df87e50fd604dc062818484bb02248ca801f03161d9a126d16b1ffe011c823821d049a05fc8c09190849b1f0c18687e503f9011e7ff821d02fe02248ca8207008e007c753816f04ba45ac12683e902fe02248ca8421083246448cc918b230255943e1425d82de1c743948b8b02921364516421d9ebe05fc0449195040e007c20e821d208e05bc95e824d8a1e00740e8421d821a02248ca841d077a0fa41c9801f031655ec3b3961f22d63ffc10e8137049a0bf48a1830d2dee1114c0083d30eca0972186d1190f85087608680990fc623043eb87ed2dee0d8c0c3418b821a0e4c2638f62818b0d041bd916b230614143989198811345ec17f8f5f22de42141ea83932c9d011e8c8859f008e) (q (ReplayFast.packedGroup 6 0x289a02cc059124215844b040598432013402c8983090e25dc242892100ba48542af80852742488a02cc54900b2153449540599306151402c80850a9a08f477f89430c8e14fc558423db28624f41ef858d0a7e14cc49a98bf1eae24a202cc54d125d013610c823d06fe013441b805926ca248202cc95506fa0162026c23d106e0dfc10c804d00b3015c02e8a17312a10ecca48d730bc219dc9c48ada809b08f410c91f300ba47bc2028057027603a402d915500b2416c1b1837f0d0201342198c7330ce405401f81550afe125c302887904ca098c460801f2256175c1558f728aff01748f7840500ae04ec0748681086615fc3e694f9212a63a48fc851f0d4e292a2bfc05920b6055401f805b22aa02242ff91fa886700ac03e912f225610cc1eb91ec8867016c8aa8263008201748f780570276016482d804d075610ccc3390148867101407481551d3201cc30286e110a24acc1f1437f80ba086411e8057027610cc1e9848706120dfc4c3892112a25c0cc0c857e890f015c09d805d00b2121a1bfc23d04320dfa243d8df20c10dfe1bf8921106e015c09d805d086611a4243821330c2064c2bfc98b06fa2552243c05700b2158c0ca8205040e25b44c58977288225921bfc9210a8e4aac02b813b00ba10cc2a9898b12ee25cc1fc837f12aa654c4a84433a3e611ac8f7423d847a0d8eaf28986847b248402e8f0306c60de410c823d0cea157c2ac9819070e4e244b0895512f62544170864b137a1b7ca1588ff11f225b44b986af12fd08f611e898a87a7015c09d805d00b64564235915c86c7086411e805700ba625421d8d730bc217fcca48adb0ac22c8217fd1b708d646ca11ec771043208f4a038aad0bbe1dc455682fe847b017478183790432015c11e8d73312a17842ff843b2bca2bdc1b189f913da27a433698d286c7291c96f94632692289211ec771047a0d8caf285de86c708f47ba8a15035a08f402e8f031eea358c51f89ff14f20de4337890f26b208643b8802b00fa23bc2f086a3086618b42a0852d06c60f4cbdc44338ce2293c9fa8a28847b017478183790cde242c3d592fd043201e403b802b00f601f411e8433137a0f4c3fe8a45141a26ec5104433835a017478183790cde242c3d5802b00fa14b41e987fd137a486c51b938714c50d8e15782a125a20e4211ec2190ee21d44243805702760174015807d0ac657b4263853907a6429490d92270fa6482a10cc07900ee0174015807b00fa15fc11e875106c61e74781821906f2121c17f892108661a7c337890b07a61eac3fe89bd148a63a44f9469f80ba015cc4a855d084a1a7c52589ed0d4f36544cc469f8d3e6444289469f8d62128c3bb92df16ed10ce52892c314050bfe17f848706f201747818655329257b406184330ffa1184212869f0c9626f447c92370cde294450b8f0114611a7e03c807700f601f45378a4532262882219c07900ee009c015807d08660f5c041813303a20aa434f866513164c9c48592fd0f56252ca518a1a8cdf4d249928a0e890f517c1bc805d1e0600ac03e83d30ffa121c49085570aa61a9c3378a0f147228944fc942714c51a9e50b8a411462280ca138a6e8cdf4d24a748911144227cc5068c5d146d121e5308a57173232343709312843315fc11e83630ea21e74243807900ee08644c5805d1e0619bc47c923724d64d24c8b88af137e2dac38282e321f919be3ac94a30eae4d9430786a72b2e274a27cc4a118a1121e3a8879d090e0174781807900ee016c02c807b00fa251449e86f30cda4d24acb890b124e1eac4de893b01060dc4ba295cb1fb22492243c05d0ea21e74781986102fe06540c9848714fe5e4c5b5448782fe262cbc993490f6227521b1c23d0afe0d8c2ac85550aa21e3c49f8a99125624bc6f5892c86c71dfc11e857f0f1e0d8c243805d00ae24d4495892d0ab611eca3190c91251121e49f864715610d8e3c78783047a15fc03c807b0abe0d8c24382fd0699121e2bf823d0f061e3c2af83630e4615843be994300ee01f42438a13136628245078a070c8e34a44a385930df2128c4c88df713a1121e2bf823d0f061e3c2af83630e460cec3be994300ee017402c807d090e290c52689b7149628cc3868deb1a52251c1ef899913aa417c1908b34890f650c2438a731472312c37189a2890f25b42c9807700fa1be4251848714b226e43238d29128e266c6fb89d6890f0f7c37c866f085601349d198bf27fe228445184f909ee21d49ac890308da23bc4de8485090e09a448c94f086c71584b848363138226d44d989b709465e2a1b1c5613286016c02c903d06c6284c5048a0f140e1bec4c895610dc60b6435f43638d821c341b18a3d090a28d2386ca43090a2932360ca73090a295a1b1c76307be1bf424286dd27fd0936012802b1b5a0d8a11ec6c10eda260c2bf878b047a1bac3868a0b049a11fc65b89ee8e1b2984334875314860ddca2689ef0852506451a855d153109365308a0b06ee19a4a2689ef084e1984b1c8b99148625d4126977514a908f63c587270dd6262c65b823d0dd60ddcb1c87a70cd21c342ae893508521adc1ea470d8e1a10a450d926914651c3633486b7121e0f54c2d8a328d6f192402e80570346229c228988f01620b247f6423d8dd620c411e8a1713ce19a4b1c8a051412272c92584291dfa283211ec8310afe) (ReplayFast.packedGroup 6 0xb7c45089bb27322e4c1d2c55d175d0b7e324842903463064613844c85bb08741bb871f0dd642ec3cb944d05ba0b7c1be83d5085a0e946598b98874b19243349419091a589c1d2442d86fa237c5ba84a107861a040678ae487ab0ddc375944d043a19a431184290856237c3bc837d12164934b378bed0aba2a921d2c73d2d7a53941d28c5e878749c439e43a5914621b40b2841509fe082c28b97b10016224216fc37721761baca268797043a2de416f8357891a2ec216fc37d172e0ddc85d8797043a2ec49348ba505be19243348b4112e22e1c4b782db084e0f841ab8875114e1aba16fc55d152d0b7638f8b6516c20ddc85d86eb289a1e5c10e82df07860e941bb90bb0dd651343cb821d0cd20f5416e8b6a87ab52a42fa8a99159a272c56b43c3874a0ddc85d86eb289a1e5c10e855d05bd0e961bb866121761baca268797043a19a446f8429249650644508c9518321b0464b42df894219a478f83fb0a26228c97e82df122221c4992846f1b5219246e389c285bf0fec78f866918d632041ea89cb2eea320a16ec4a10b261bcc9a492f7121a242c4e489cd17ca23f497e82dd05be52742168512843b0ddc747821d2bca2f0210ed5e504390bbe6108c0717ea2f7c609412383260a54091421d86ee1afc5cf876b0ea614dc2b7821d0ea20f0c177924b0ef90bbe1e182ef0ed61d4c29b821d06ee228c1d28cf50eda1cf21d2c8a50f5e22840d1856f0cc210a414c940f07821934c7897790bc213cca64844d04620a5405885710dd61c0c15e87390aba0b2419d8fb907490f0e177876b0ea614dc1bb86610ec610a4925940f31e2228427a80412ef2359c51d828b0c490bbe3b587530a6e0f0c26382ef26861d8a1e1cbd5043a1d4c29b876b0ade1d441e18b770eda1cf4451877d8aba32f23b6c37906fa4d9463a43c3ac4e0de41be936516d90bbe3b587530a6e0ddc2638763178e42ec3308b452496227c27a87450dd24fdca6f83bd024a32ec1e18bcd0e561cb4177850488f31d0c23c476b8ade1d445db476391be33d23a9c56f0c891d4629886448e4f0934b18464586ee1984322421d843a2c6438fc6eb2c71087610e8b0706ee1bac35f944d15d62cc45119626843b2c1c1bb86610e920a5463186eb258e513438f817f03723ccc162827f15d65ddc451891116620ddc375944d2c4e4d241bc8bcd301a52e4380821c8e3f0ddc375944d18c60a545838d8d06da0de41718ac70e3e33d4a5a8bf08e3f589c5984713916e04ca386c37d16c11c1e3808c6c8dbb08c495a90a92ea11b1e1ee96ff1d621f22360c429091a5dd235fc78b21751ade29b876e876f1c4c20d871f0ba613a41db46b1882210549094373852a0dcc55e8d8c8d5f19a499389110f5a1214237846d310218cca7280e72d12101c0b282cb28f505f60b294c6804b00940be4297804a0a5a27ec02509f91a9e01286c68d3f00947c4466f804a38ba300c0250c01197e01298648c0b00945794359804a0d622efc02511a9177601287068aff0094c0d40bd804a02f2091c025024515a60128eb8815700940554549804a56fa010c0250041132e0128c008993009448d4497804a55da243c0252ae510f60128a0088670094a30442f804a556a1f4c02522fd0f7e012953c87a70094a9743b1804a4db20ccc02503310dfe012951a86c70094a894291804a5402131c025267d093601293c2847b009497a4221804a10f210cc02524ed04ee01293a481b300944f0409f804a2382049c025246501f6012922e80f700946754079804a4c5201cc025007101de012809280b7016c835405d87624a1202dd0330ae2419a02cc1210965015e37193db09461d043ab88ff11f24cac93588cd0c46015c57588372c5e0de4573966f12a62b34b368ab680af1b8c3ab88f9265662fc56f855b0a922a64544956111f24cac47f88830dc62a54ae188cd151e1094061866308c20ef4c858a92809b360c2b440498992132a014d151060a468a013c64d07d1009602c898b009208640268059004a19a4013807700f60b544bb897300ae2564014848d0852126c4b083d5130e0ddc35b405780fa030c997895507f2261c29b865e80930124a2f8958809300a43a98960805308640268059004a192402b813b00ba016c1e9842708fe3c4c90a80292f3a17842e3897f00571c042ee40298cd21d0c46d88d911a248dc04f8221263e641c9a4825506fa204414840278432013402c8029004a00ac0248959244e11fc0138960809314b44b2897328c62562015c02b0a6a261a015d8a9130d00a610c85330052111402b813b315254240618a1501b200aa014c0590052262a015c05d00ae5eb47be4029a8be017410c804d00b2009402b813b0ade11142998973244e486ccae840501d2125443b93830091009e2a58920804b08f45408db9047a2a045418079004e00ac03e8a59004a1d4c6068a4d0266289c53283d70052652c36e9837281e14dc217402986c6009652c823d15021d245418027004a00a40158a110ce2098c52685630dd64eb44fd8a2725ee2f7cb1386f709e60de412689c084c714c4c54423d9506009c01280290056098c52c823d142224fc6898a4d0aa628f49e689110f5a0dfca2f89fa86ff636c513423d847a0d8e2ae893e847b2a0c51e86f5127e155c11e42638ed62a0c51e86f5127e150411eca4d2876)))) (q (q (ReplayFast.packedGroup 6 0x1764b7f91cd184614e2111c04d19ee192c965875481670a6401386e70446169412988f9016608de026875519ed02ce12988f91102219c14c82230b4e009c11a85a500820b6c37385a10852331417784a1299208dc25f844d01de105416287b3118259cc059809b2afd0b160268a8484a70a6411185a7004e08cc2d280410b424cac1298429058a28bc1778cc51c224e044808181030612940d187a3089a114c3e180ef01650b160138299044629c4129c04d199a16941a78cf7258a188c162422397020b749958223051a0a3c3118615004e0b6c37385a131e228bc51582ef198a240447f889d104216b417d82f7077e057c129810b8216042428c42538f4a59e2111c5a1044612845ba825311f20d5a129c22309422dd43268429145628bc25384a5004e0b6c14c86e70b221d1493588cf05de39bc3aa835b11fe060c410949105f609d40af812d0faa20343cf87bb0b8a0c041294223804e0b6c37385910e8a0b7411187bc85bb168445988f905ba526c1abccc505dd0b764ec821e8447009c16d926b04460b741aa42238de20a642c887450852193446785c3044663c4177c04d1aa1088e32687450b2210a44678665004e4cac16d82990bc21b9c2d08cc50a324dec48088ff0302060c44e8821293616b417d82f7145e352c1df815f025a176c3ea824904461e7a16ec34f2061002e00587b283e70f0432684290dce1d540f9890111fe22740d188832936114c9738237046a026420980ef27390a6614c8b80858b40c47374129868a04a4419429985322e8a126c3712e99087e0268cf6804f2fd410f8026846f12841e0911f02c212fa10fc64d18260f0421489ab135e16449258299281e63c4450889f1146178413784150346220c481844d2992447c07781610f66201410f8ff30d06199461a8237137a30da11bc5990ca61a6a10fc21f046d009e6098bf51856009c27984f5182e1c0c14c89cb0bc230d4a318c370dd61e54399402797ea30ac7888c0709421684b5380271b8a09342f09463186a30dc32986770f2a1a6a126cc2b091a2fd2122c5790da908765b0824d058a2db41228b63043a2dc416e935716d61bcca1d854f16c90b7610e8b71151a09145b18b5f0aa6344c5b242c5858a2d941228b630aa62a32162c24d043a2dc41228b63151a191c981855d16bd09160268b6f151a08745b88245248a2d942ab8b6116be617ca5142458dc62cda10ec21d16be1584546421d843a2d9c2a68a8c843b08745b28b611376228c481824516da63ec126c2dd16dd091610e8b6516c226ec45189032c5e2da47888b5d16c21e3ca51940716dd08762ac8a8c809b0ddc35f83770cc21dbc12680bb0162013416e8025032e087434083770cc214d40dc81cb2806563c6c686cd05c600e41bc82c505920aacab192cd1272091414383db2fae13ccabd83ef1efe1a0433f8799084a0bbc5bd97852d7a2fba177c6690c922dec47142c585ba09340dc8d8d06f2087429a819701760ddcac7803928060b8c36c86cd0d8a0dcc0e280bf016201343348025129e198497982c511be1924177824518da5fe448781a326b2229c1ab83bd2e2e1784bf895c1088e2dec5d880792832355c36383ba86af1924229844f08520d5a177d54f31660a0cabd97d6858b0b8cac780390db21b3434082c518f662cc1f78b7b30b10b161228c6d0d3e157433f92d9076a0804278424d809a0b740128295032e253c10e868106ee19843a48f33058a558ca65827f026601dc08081db03a214d40bf819303360bbc121824d16061c1c164866906ca243c48588a725fa0dd45d8988f15c50dd6a4e851708522dd21b2c6690ee64d2437b8ac485df0ddc16e8197043a1a043a48f33299604ccab182950cc20b1413f8077020207440c9817f03b614d4164804d004a253caa7980b2fb20de4581849d046219a4c83890f1216227445392fd0a2a2e5c571949b311e35aa026c2dd009a530c16e804d2fb20d9416e802505de31ec10e868106ea19143af819706ee1d2436682e92a9e62cc13f82831e661ce405d81c52af600e41f7847330b10bbe10e868106ea0b74322875f009a0d940128295032e253c1bb86612e96242416286cd05d202ec0e580392ac624e496683db050e1ce4279957b07de11ccbc282ef18550dd616e86610a6a0dd4a7097b53255013616e982b0dca05fc1718365004a065c4a7821d06ee19843a486eb2d0e1dbc5818909037208c495a8f33059209fc12380370966013442c842d172e337c6bb88b50bc635ea216cb0b15de519c594436585ba253c1bb86611ba614d41b2982b16060b8c37289090336090c126c24d0acd0d9616e8025085a0d945c0442d9ba614d45e24365843a0b741bb9273085a10a42468681004a5f643668c6d169219241228295032e19843a485312f62113405883bd1e660b1479f94cb05aa04cc08081d106ca624a298c74510d22e8c5ad8bd109425e9a216c2dd129e2eea16fc2bd2aba06ac29542dd86ee1afc16f82dd085a14d4c548f270a821792216c2df05ba087434086450a622eea1eac8b70242074216fc2dd06ee0b7c1ea86bf06ee198435b8e8f19d10f5616f82dd043a1a042b78bfd0c8a14dc5c042df85ba0ddc85d87970d7e2f145a48ba3043a12341bb86bf085219843748aa305be2f4433383d517961b04450924a87ab178c2d442df891a) (q (ReplayFast.packedGroup 6 0x614a11ec1c91da2101c02a805f0b2a1644021807310860f1c25c80c7a57a378203cc31f1d5209b472c80c7023a36741388e8d161e3b1411285cf0d860cb419481c90e6e0edc76482ad053a0b1411e8079098e38644e28ecd0fa63722162c29d07d25d720e4cd9d03920b14739831f1d52031c13a826d04e21b0c08e8ed91cb23a3495a8225161e16bc7c09308858b07241338269046b3aa4119c7311db1072695e8de1007e05bc17e805f0b2e164c0e48e7300a6094440687f5046638e426f82351b9203943d484010a1e15bc02f983a846b137c11982fd0b2e164c0e48e7304a220344078053257a378401f85952d6e386408487a1013236c40ff96b71c72378401f805f2ec200d40ea96d11d8a3b34079840b0f5108ce26f82fd0b2e164c0e48e7304a2203c02992bd1bc200fc2ca8e431c3204243d08095013a567c6e441c9863e0cac7548ebf039238e41198e431c3205bc2ca8593072e3a3476e810104f2162cab48ec11d923b3422c8dc88467072471c832b1d7e0c7c75492bd1bc200fc02f85950b26131c0a384e31d9201541198ec508060f9442d87a901c23b542c39808846710741118227872e3a32111c27901b107762718ec900aa017c03784092e7107261958ebf063e066e1cc8ea881af03cc76640c79b3a099c13a826d1ce63b6472c8329065a123a037c5950b26131c2718ec908120f92036c41d00425b841418037044e152494396c480cf0e6475f405f80be38e40ab8dff02ba37840b183371d51017e033805f00c637fc0aa81a91bc1018e0ee81c880bf08d470c82231bc205546ff81611da20424031805f00da165c2ca80c71b6203f403788c3101a1e7c04e8dc903ca066c06b8e7280df1cc476c806f00da164c2c885ec818f38641118de102c23b443988ed90212018c02f806f00da165c2ca85930b2202643d088c50bd9019e0338ed102c208ca033c0c71bfe05546f0806700c6017c2cb8595035206f470c8db1021a02643cf87bf2ce50a6604c8253837a36c211bc09d03e706a470c40c785fa019c03685970b2607cc0ee81e51c32372404e82371ce609443e880c6846f0c7c11acea902be08ce6f0822383823b520f9c2fd00c6017c03685970b2a164c1118dc903e6041408c81111c32378404e815f0f423aa4407831f04a239ca0f9c2fd00de01b42cb85950b26579cacc84c71d920f94431881504a207ca111c06f00da16542c980f90286579cacc84c71d920f94431881501ae07ce739831f1d524af40af8de081af165c2c9825105fa035c016939683370c7cad0993c825742c45604129895213c42a98af0824f109c3358649034621d426c8450804f0d1410483a08047009c0118aad154602ce0138025178a049c2ae81290b42009c5d18023024e1bbcb538b490caa12840598cb51936192c3aa98ff11fe37cca29817f11060494103819b01860742059cbd705b6195425085a10e8a192c3aa88ff175e254c2828b5b17a217e406180b282532e8c09384f50749049e01180270dde2e8c09389bd17ad049e5c980b7b13623e2011c023004e009410e40b39ffa5fb2011c5a117465a9c013810b0c962a8c0938bc50b425a9c325875511f2049c095804d0f3a49ac47f8883018612842228b4905b604a4011817f0302060c0f98f6d0166371c05b81251f6e1f0c0e887e5040e07949aa813920ad07ce33183a503370d74c85412b8c963c045c941278eaa23e4935932b11fe220c0618663042614cca848127024a074c0bf80232ef60b6c60341278942130c1de8465084a48f2085c04d17ad008ebd080228167198c26183bd3025009e05981271926009cca98b0a804f049c5ba80b319260a640138c5505b201346a8864d085228bc373833d1066513c48088ff11f224140d1882126561ebc17b961b021608c411a8453089a104c077812b1a9e1a14c5783a6825702c414a86570e7d049e1298223024e10a4026829506e2492c1e088a1046e068cbbc812b0cae366a093c253032e0dc414a804d044610a414c85e10b42049c171940302fe066cbbb88a1046e5de4696865707e23eec6cd412785de009c25082230dce0f0414c825305ba130c09395a9009a193421480b30bc216443a281f305e234b41628c690cf652a416c87010bb235a41ee95df12a61bf44598867113e1ffca4d94c92eee0eb4119809931890bc61118237249507ce01386e704460a6412982dd2b5201346cc8a7d03e50bbe2508223004e1b9c1e0829904a60b742618371052a013421485910e8a178c17782fb113a5de4a4d865705e2366c47e88ff289d0bee37385a10b2224043ff8cc505b231a2177c2990bc6094c1b8804d04464e4437d8237189e319cbbb817f0d4d0b761b88295009a0f0432684290942178437385910e8a22144408883113a068cbbc932b11fe526ca6486270cae5ddc11880b102fe0af4a01958f05ae1b3417187bd2562176c16e85e30df6319a16ed30b1b31094e1118027009a02cc65a829913c627940f942378b42228c4818cc4844702cc14c802718f2088c2d385a3009a33dc373875511fe2084a888c4532a62bba111c0b318f20a6401386e70446220c47f82370c96087a111c6e7009a33dc325822331fa16b2111c04d19ee192c1b884a10dce130c14a874f0bc2164428882f10eaa23fc47e86f1044610942158cc10c5633d42f18cf30cf6) (ReplayFast.packedGroup 6 0x1bc70c8079836a3b52037c7e1003637fc02885970b2a374408684cd0f3e3b2404a809d013237246d8847701ee036a027c84f008601e40278ed1097201bc6f0404f90a61f0c766804f01f203f46e480c7ad7636c2027c84f0086013c6b2406b9086215c00d8dff00a2017c2c98591083255a4130807301d203d46e48e8d2ebe01ac76c40a188163b3203cc8430fbe006c6ff8079060e378203cc84f008601be00d8dff00a2165c2ca81bd035236c470c8067813204343cf404f803637fc02885970b2a078c0f68e191b920434070401b818e01e403780631c32019c76280430b2e165408480a103ca3724027809d0f3e1e8442787cb04763b4476a858700365cdc20c8ecd2d863b2200dc0671d8a1654021807900de018c70c8109014207946e4804f0b2e02743cf884f04763b4400d88510b26131c27183251d91028603c806f00c6386408480671d8a017c2c994dd098e028442e83251d92138c76884b92ada08ea050c07900de018c70c810900ce3b1402185970b2a206411d8ed109c63b2402a8ed50f4202640e28db080df019c76280430b2e165471c806f257a37840ff81f51b92386402780e5013a04243d087cb2d1101be71c8079291237840338ec50b2601bc768840d09720474427884310b61f7cb6497311c3204149908151098e1c24764406f80f23674050939680cf01e47668119023e019c71c857123563b42033c06f1c3201e408c94891bc2019c7468d9d29ba51a4019811b02823b640a681451d522024b7087db03b9050608c807929ba131c0b580671d1a3b342ca85930b2209cc20986850bd6230c42d83e5029e3b2208fc0790232522476680671d1a164c2c8811f29ba51a408d8141116220240a28ed904e6104c34285ea828b00cc6f08d9d029a3aa413881452dc239620a0c11900f2047ca34811b006653740378e19291237846ce87db02823b640a68ea92dc20776b558e58829b12b438d4141912a046403c811f29ba131ca448de1007e019c7468ecd01ea017c139841303ba1404768411f8232019c7468d9d1c720e6c1ce8ebf1d523b74529811e80df01e408c94891bc200fc0338e8d1d9a03d402f806328165a6c9908e391d523b44263857104e210440378897112a202c4268589267605140a08ec900a6396476c8e73044a223a08cc0671d1a07a41008e3907363afa070c09d0f3d02864c68edc80df017c280406780de053403384c71c723b347688571082203cc76881e11c71019e0378e391d9a0534768857101e601e402f85970b2a0acc6f0803f00ce372402780a1020a046470c809d044502860338dc9009e01e41598de1007e01bc71c8ecd029a3b442b8841101e60384754805f2b16017c6ce96df0f6e3b6413682671cb22c3c7394067844e36c40378e3901c23aa40508dbb00cd089e03c82b300de3b340a680b1044e372411e932103a108f61599690844f38e403c82b31bc23b442b8848b08d211aca178ec884471e7cbdf414d80de38e40708ea91d9a01e46ce816f083a088c76c84df11a60532111c16f01e601e402f85970b2a09d420982231cb209fc03b922901fe37246d8804f007a174404b81dd0f3e04140a6422384ea01e402081dd0e160acc70c8de11b420512037c0e11d5201e42c98591044e3b4420e802101b2088c76c8fe904fe39cc72c806f05663784179955480df01042c9859100de07740358862844f04040b580e11d523b3402f8411044e60e403b8e7304c20a1c13f80531db239640a0804111322134039901701d236c477b8dc8844f10440b580790b2a164c20f84171db23b240a088c310b60f942638e0c83930aac72c40e182da500403cc05f03923b4403c8e73044e05b411e8ec501c2098413482651db23a34131810101f603fc7668e391b9236c42b895f281c34af46f0803f047a3b14113816d00f239cc02981c91da20bf402f85970b2a164c1288817101a2054428825505023b3420885d10f6a36c407080f301d25fa471c8dc91d920794a8e846907c5095617e85970b2601e47398251101e20142c88d211cb108f6113823d066e378211ec1c91da2103403c8e7305fa165c2c9811d10ae205412a422780f239cc0e48ed105fa165c2c98ea904ce09444078819257a37841138ec50477103408e42279d5201e4739826705fa165c2c98251101e201495e8de1028a39640e48ed1102e22640a08ed9083e16d4b70803707ad05162cb859105e608ea0a0c5930b2209d420a85ec80f30cac75f831f1d52072476882fd00be164c2c880791db209d420a85ed118a22644268819106a0d1c1cc83971c723a3495e816b020209e46f0807705e639641558db1023a3b1420b8ec91d9a015480b411d8b2a164425c83c680f30cac75f831f1d52089c08e8145028e3b3403c84e91d9208f407480ef053901e60e48ed1023a05047668411098e01e413e832b1d7e0c7c754832d065236742cb85950b26164436d92bd0b66378472c82f30476200c42d83e51d920e6494481011c71047603c831f1d520cb419482fd00be36742cb8591023a1b6c2d992bd1cb23784179823b100a20b41a3411d865a0ca46ce86c3023a0ab411e8ec908364ec2156c32d1b3a3b3407980e91c7237240f28b24853b36c4b3b8dc8847b0724768840700aa01e418f8ea900be36742cb8591047a3b145878e59257a01046f087b305e6))) (q (ReplayFast.packedGroup 6 0x15b2072d01123c60394c1380fd009f468c136804e81fb478c808803f21ce0594b9940e5a1ce00fc8d1839d22f6059453391a304ce09b48a89125044a5b0413d404f809e4492070c4df23c613b48ea840721ce131c03293c103c103660b481111dc6099c13a826d22a247a489285b309cd035e20891dc818f043402880f32b350306009905721ce468c0b1833d026d013e8d18ee304ce09c413a915122f6013c8f440a180aa1754b4791d480f303bc8ee4073a3ba104c39891e880cb03cc8ee4015a3ba3db40bb810110aa00548f4835f0ad200848ea91cf23c6112cac29011003307048f3401590aa21843e7881323ba3db4077809f02020a1400a912504de01cc03c91e320225a7c82b8111119606a48e59093013201948e7841723aa5b0c7db8a6d1d82079414d84c70a8a4e6c0f3801922a101963e296b8802b17847b691dd013e0a1400a8417014231bc019972c802b1f148ee8f6d01de027c00a841d239e112c0604015a3aa1784771809f050a108c00a901128361c145ab85b71ee100568f191dd1eda03bc01e8161002a479c03281af212501963e280651ed90306b7b9093016b06bc8f340a190aa1f1407790110832105c8f191cf0896231c05a407990aa03bc04f8401020201cc8f181612d3e196434e905700a647541f6915080e7100420c841d23aa473c1d5844b2fb901be03785b304fe3b8c08b954c80df00841de827f304e0aac8ee8f6d044a091c2d083c880d71f1ca9f406780ce1efcb3a406780a200f42cb859500cd017e13f80d8809f550401a8b0e8037006c01f803d00d6378200dc06f1da2006c2bc8ed48037017c02781f9018238e40378ed11d9a3b5476e81b50a3e378400d8ebf0e5e066a00dc01b1bfe1e0c751856708ee131c0398ec880bf013c766801b1bfe372403c8de1020e035c04b8db103723b52027cecd003637fc70c810d009e372404e80d6809f386406380991b62017c3eb87ed018238e4766804f1d8a01bc768841d0c3e1aa435a8ed508b6072cb7f8de11d925b2420284bf01422204995926b0af2144c3b381891d520e64bf1405f818238e400d8dff021a3b34079806f1da2013c762805100be1f8cb2281fd098e5a3c76e8ec90e5e101475483410f65031e0608e39003637fc08680510b2e16543d087a50fc61fc40fe801b1bfe043430f86b50c4206140c393511082144a060c04f1d8a01bc768841d1d9a006c6ff805100be165c2ca81790182386408680c71b6200f407780990f421e7c3df80e11b9203e403b82610f661014b7b95311d91038600d8dff021a035a063c1c51da903060278ec500de3b4420e80c7098e0302063c01b1bfe013c76281a91bc2041c01f8ecd00a2165c2ca88e50fc61e840d780731d92287cb7f865b035636c4bc3809709c23722039c5950b26120a037c06f1c723b340638de1003637fc039810d03e501ce766806f1c72031c6f080e11b9201cc07281a905323862072c01b1bfe01442cb859509d61f8c07287a081c33b340378e39018e378407080d701cb00f412940d781d2013c762801b1bfe014402f85970b2a1e8406b87e308d211ac09c8ec9098e50ba070c0c7046e3782063c04f1d8a006c6ff8051007e041c06384c7099a01cc7648dc9285e03a423480d7012e02746d881ab1c31035e2cb859527e1031e00d8dff020e00fc20880510b2e16542c988e51b7e1f8c76487a11daa07146d8809701323724b258e1880df3b3420880f30ae201bc6f0804f1d8a006c6ff80d71b62031c2668ec92dfe116c76a40c7803637fc47280c70fd1035e00d8dff020e00fc028805f0b2e165410687f50fc21e7c472809700e63722063c05f1bd101ce0278ec5003637fc26384cd2d1e3b22037cecd0ae203cc208804f1d8a006c6ff805f041a1fd442d806f1d925bfc22287c108d250bc263923b1f06038470c406f8b2a164c26683e4809f16542c8804f00e63b44206823b078a01bc6f040739d9a013c021801b1bfe014402f85950b26164420583c508963b546d880731d52071471c80f31dba1cac76c82752aa5028600d8dff0b2a164c2638dbf09b63b22039c5950b22013c20583c5089636c476a8073038a38e2039c23301e616542c8804f08160f142258db10086006c6ff805100be164caa9827304de0724746406f9d9a112c035cdb103963b52027c0a1009e38e406b8043108601bc768801b1bfe014402f807300d60394746406b803637fc028805f1086010c039826100de3b4407e8de102ea013c71c884f0fc2216c40c85950b263b340358dc901f648a4ab484211d923b641f18e6304de11a47398e5927ce4f3c70c82fd03f901ae0378ed101fa37840ba88530f86213c42d804302323b2403580ff018d04662ca8593023903f60218843009e38e40378ed110321fdc42787e110b6006c6ff805100be165c2ca8593020e1e7c08c807301fa03946e48e8d012e36c407f811b1d520ec476684191d92047623583e28237006c6ff968105fa09b41338e592f8a39ca08cc04f01ae38e207ec01b1bfe2394263968105fa1f7c028805f00e6039474680fd1d7e092c70c8b4b2e7a0cfc2b781731d5103f607d801b1bfe5a0417e8107191e0c247548e73252a4f3c76c826f1cb103961388273046901be0278e3910861f7c00d8dff00de378408384b92e6103860d88db080df010c427804f1c72) (q (ReplayFast.packedGroup 6 0x5a04009849f0dd20b6419f95df2346207439882f704de47a2014c04700c2439c032856f000e415c00c901102aa00fc028973323ba011c03090e700ca15bc0039057003240440aa8405082647548f4820d0fea1f844729681098e00a2030c061008f01cc023800720ae0064808810702aa04b4a9a83210faa131c9c191e701023edc05281fb23960dec0c9821c814b147c2b281b908d25b947b64081814a07e40664073808e4774279800720ae0064808909300e6439cb64953506421f5437e93830fd602047db80e1040603048e5817b26dd030617e90e70406472c656940126dd020607996c31f1a4ffca7c4073808e47742799093000e415c00c9011020e055409687d5270602040f680731f6d02060039057003240440838155025a1f543f593832a6a131c8498a9901020764b3b8fb701d253e47c684692cfd02060039057003240440838155025a1f543f59535040e07142ba8f6d115601ac04c92fd089223340c3407381d25a22036d54b2d91011e8ee800720ae0064808815500a201b40488401083a106421091cf23aa47a425b84bd23ce01cc472968109a20bf40238081035e424c0e28f6d034209bc13491252b7a4542040d0e705fa47a48ea91cf23ba001c82b80192022055401f80511dc2006c04091512b7a449413780c51f4d02060aa803f00a209a47318fa70fae0314a3a801280e747a48ee800720ae00648088155007e1f9c0238ffb0d3a4544892822518dd00560e28014808f03cc077804721cd01b68ee800720ae0064808810702aa01ccb9b84c702721f9c040806d29ad02060039057003240440aa803f00a2027c398801f23d203d42098a1c80db001c82b80192022055401f80512346020402f801f01ea09c499d87dd0826473c03691e880e7479c06b909323ba439c079800720ae0064808810703723db428f807326de4ee48e5824b03f63edc06f856508d25b943e687d90fca030206fc00720ae0064808810702aa131c26d813923aa1f9c064c405019101ce8ee800720ae0064808810702aa00fc028817b0ece1cc40398159098e47a48ea81390fce4cec064826104e63edc914917a81af00640bf81d121ce006480891dd000e415c0838155007e035c26381390fce1f3c26d91d52d8616247db826101ee1a7a06bc0192022001c82b926f0ece035cbde93b90556020206bc00720ae468c77182fd060a45449dc927d324a3c0c85585d30c59006600c90e701be035c84991e703963db49e080072e6a415a06fc0df0af2479a06fc00720ae439c0ab80df23ce06d40e590931eda03ac6e5820d098e1fdcb0f88c1239e4e348ee40dfa3ce439c0328175000e415c0ab8ee3036a056484991d501be143cb0f84010842473c8ee91e9018a449406c91a304ea0e74b6d917b05563db206fd0e7000e415c0da9093098e37443f181cb118259d47b640d992fa5cb2014c2fd000e415c398928b0051035e0da91e6816b019487340a1a85e49d491c952d2c123a12037c0f308220782005c2cb001501862c391e6808f07147b64007800e07a403091a3016a424c050858109be584cb54901102be4f2c8ea805523ba01bc06b80471ed901be8d1826704e209d4136804f22a245ec8f4912500de473a06bc1a12dfa473a050c0a101ae01e603c8f6c814302847b680d781f6001a050c0612346478c0b380b52126001c0b581e901b2475427680d7057257dc082901123ba037c035844b239e028402787b881bf00f48d191e302ce609c050968f009e5bfc7db87b3088a562206cc0b5212600f403091a323c6036477d80de81b302d4849809900c2468c00381e901b2477402780e480c301847db80071b8e3db407dc1c523cd02d605a800680c3001c0f480f900c2579c0a194dc80c3001c0308ec081cb473cc13958080c3001c2de81e90afa150ca8e984103b200b4b964007800e4f04b638061022607fc070d67703a10186b63909302de038487380651f6e01848ea92bd202200fc0ae80e51432472c1cd917b23ba1014b6187cd28021cc418f91e901124542072d0e700c2475495e901102ba00fcb6390931f6e17540b780e100ca468c9b791cb040246b48d58035065607540e891512da2099c8e7840323ba3a7c3d4406182de001c2b780e12291001e07090e701f6475400399212126018407e8fb703be057495e901080c3439c07080073242424c07d91d500ca478c0b2820d0fea4e0c07f847703fe547461c400781f6475407090e700ca468c0b1811123c6035c08b847703fe5a3ca8e9601239e609c8ee8f6d01ca018400341178222478c06b90e701c201942ea80e5206a09ea088d0e72346058c07d91d501c20194b639093041a1fd49c180fd01ff5a247db40fd883207fcb4c80352d5103ee07f91a301fa5b1c84992bd2022439c0ae816f00ca16c410680810fea1fe49c1956523d2477421082832d8601dc1ce8fb701f645ea07fc0fd2d8e424c95e901121ce057401f816f01c2019410687f50ff64e0c39891dd23d25b0c2c48ffb04e63edc130915122f648a418f970081fb038487391e302ca03f40b496012d5e07fc84981df1f6d03f68f1840721ce0154070806501ca28648f390e700ca478c0b280e13242424c10687f52706101c07e81ff1f6e5b0c8ee40fda1ce01948f1816501c208343fd887d2bb62a641918afd0a5a477434087930932) (ReplayFast.packedGroup 6 0x1fc43f786591f8202243db82732215000615d8f952076563c1a786810482091c00080038b425874ba640018be253c4461803f0002000c3f5818d1f99091e20a841320c509061398269206d06f613985ee82a71a440de8bf2809700bc0cf872d19ba00bc735879b06d600cc148874d048d00ce0f79280805f1e3c3a687170e461cbc3968153005e22dc09089792c521d3401986910d2e027c321851d03a900ce25880332c521a0468d80050a560e3426091c3239247148279007082203d41398d1100a200fca7885a12c3a409429783da805f054cb14878f0e9a1c5c391872f0e5a0e3426091c323924714208824b22da03d4139802f05da2f6c4f88beb209e01440ad96430d0219dc339993d26d6452c8e085c7104617ba017c02f239245b413991c301ea471420896291cd61a0432b895d057e090406d811906a2012c7bc82bb0da6401a125c78f071a1cbc26091c52386054cb148e6b0e9a500434886970cbe027c0b68643200e436c82783e9020e15c441f95bb26ea46fa0a9c1530526092a0a9c72d19ba50040a99629013e190431b878f0e9a1c5c391872f02420e3426091c3238a422486d8be10ae2593c7b34251a38635b48e2424b8e9a0bb45ed84af052d091e08a81d0847b12c414b423b885e2f6a0a8c3b90962054211bc25b2779046e08d900c846b013455040c98192568c8004233a4721ce2116cf612115089e44d89ba84470cf49dd935082b31214237846d02b220aa0f9c62306a5079e24885e90d0d07968ba839b21c1078613f954e82d711c40b58399073a45b20efcc410585077633e859e83af05740b090ea83931e0c8f841bd8a3a10ca0d8c743246e51b43de41a986fa08720d0cad916221aec55741638d16058c1c98aa68337014432c41918df22c720bec243182a1b14ac64139937604e20b9c71113e105ae238919b0736458a0b4c10d191d057e3ba8aa282b318cc755989e82a3110401c414f8d1a1a4c32140f381e614e20a6c78f2ba105162b18dd7106d050e139826522c105062ef97568273191c215866b1d3a121431998bf08de11b42b9857704e6039c204817c826f23fc486943e825f1e6c06b873a82533cf41798f5082472ecc1ed411fb1660ce208ed6032055046ecaf91a0823305dcae541138326075a088c57b0f3900ee26e803a81cb2bf42c6403ba43e3f5483292110076407206bc0fb0f36035c0e3800681af1e6c07d8177042e125c0728113069218b43518111042606b45f180d70ad9039607d8177042e125c072411787fe6112089c79b01f605dc10b849728021a8a088c79b01f605dc10b84970cee1aca07fcd011d7a330207dc79b01f5035e06b879b0a562be4285858101fd035e382879b06621a8c316853d0a7e2ab40d68195033e52f41c8811101ae0f64082858d084615fa06bc705006e035c19986c524a5044638283ff090200dc3628332820b142c2ef40ff8a56597436186cb0bba074a07ec5df30d503ee079858c81f31bd4251943d11f21d643078613283103de37f8e9681e714d461180f30a9a2a82079cc231a06308c296863b01e6152c6118d5281e71dc457e852d01e606b42b640f3984614d4299854719a22eb4214987d283103963cd86750d650386cad858d1531037e8c291af073a43ca06bc4af0775033602a805322b1031e3a68128818b0dc409140c18b421b7205ac6c5045902963a38db681430d3c2fe40958ac22a2a049c09311d9020620386b080f300f418d40738e8a0642038c05304b101ae3908afa80cb05ac163406183a23f9c0ed404f9b2e008c6c040298caa1172010c0231651006631486c50d9a008439a401582ae031a003c007016a001c8f381c500f1001e01491e3000e415c00c9011020e01840278fb723ba4f048f3801509ea06bc0e290931eda13ac3f187e711821f3cb23847d2dc900560039057003240440838155025a00a48f1800720ae019426691d523ba104400c901102aa00fc02887db267600548d1812f04ce09d4892915123d208947294015800e415c0288019202200fc0aa802923c6477420887db26761f543f08065099a4754263806123ce4f0400a801f04e609948f491511c564a2a027c0610052478c00c9011000e415c02784f709f654d2027c061005201c48ea91dd2782479c0f681af01f2424c04a8469038a3db4039806b00c200a48f180192022001c82b804f020e055401f805101321ee404083a905f1025607c802923c6001c82b801920226104a8e8031012a3db407280730102013e130804f02ee01da040c03f2df65caa039c0f900c215bcc87407180c200a49e0847703da536a035c029000e415c00c901102aa473cc13844b00d5018601491e300e247542038019202201840039057020e380a038c02923c60064808806100ca479cc13800720ae5bfc222845b23ba3db4208807100e6424c04087c310f6175c24a8fb708d21382040c02923c6001c82b8019202205547674073820e5bdc9bf84ea80e300a48f191dd00de439a032c00720ae0064a9a901080c300a48f1800720ae0064808810700a2018403296bf23b90196003905700324044083815500c204b43ef887f0052478c038850280c300a48f1800720ae13348ea84c700320284c134029800e415c00c9011020e0554770801b008e15bc03090e700ca00a4957820d0fea1fdc3f087d711ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2084840949117ed000e025821d0126528c37088ff11062084c8594910005024e026804b00ca2f5a040c04d0a8215643ce404b973260a45e28081294623e491b804a810301346558c291e123562032c04d043a01945bb8b95170a1a245d64065809a1bd4acb8b471e122e82025d3111b1e4b6a01fc04d18e2339c5f7930719d100ee02684af000212c414b84a90db21c8c38b874d0e5e133c01581950e5a15642a085570a36148c3ce8c032c86517c339803b03a601e403281ef0232578c19c403b852e0ad405f80bb2a8a00e408b822f043251c2019c0ed273900ae026874d00562f6c16b802d0e5a00cc2aa85510f221e3c5508d4d152a23fc48188830f5a2a4c3708a993216496c1de955709b900ce0af8aa3043a01345498a8915423c24374986f26962a54443890b264a61da015c02d0e9a1c5c391872f0e5a12a425784cf0096023c1a5851b00660204112824308ea597c015803b007d020628d804b069605dc04787230e2e1d3426784af09520004016872f0e5a16ec040803f0a461dfc153403f956a0e3c049803f1615024e8fa91eb0972404a040c52503a501e6601984a8097146c02684af000200b425882970e461c5c3a684cf09521b643968033009601e412b95e32a8a00ec0af80810f361794550803f162e068432395cf2626185a040c04d0f3a195c605403b8e9a12a45f3872f0f221e3c2aa94c50076517cb58403baaae00ea03cc74d17ce1c5c397872d067208bc0be8391056e1e443c787812f2a190c21d843524625dc401d404bab965bb4117403f809a2b445548b09260e2bfa019c4af09620a5c0cc8151007202ec0e980af0b0644b2017c2eb007100b61b8800080072ddc60b8c0917f21b8427740018e46000c2ac874d00021c5c2678791005a1cbc03c8525005e05dc9ae82de805f1d6c54c40018e461c5c3a684cf00061e4401680010a5e147428f87830efe15542ac8af1005e39ac94081d109ba2f848e190df073645ca017c72f0e5a0bf41a58033038a00ba019c04b1f820744a8e8a9909ba414486f912123b640248eb978104de105419084f51fa500be9ae82bc8007013439187170e9a133c00081110f3a00bc02680010222000c0ca839102be471a016c04d000600043a687170e461cb4140802d024200cc3ce8111033a00fcc59901b2db210bc1a583cd0b06133cbfb8076807f00b43a6852517b500ce01681950f221c5c3a68723024205fc001872d0a4a149c2a8877f0aaa2f6c16b98b32db20c54a2f823f2f2a0a2c10e874706b620f441d935b10ea24140198b99174e2efc2828b428067013401994a3154100ce5ba8b95173a23ac5c1402d80021c5c391802d007e00cc29f855900f307540bb830c807f1d342674033809a1e74017c58303a900b602680010af60444140874d0a221c8c39687830a3a146c2a8877f0aaa15645ed8be7045262ccb8b82a50cba50bc05498052eca00b4173972d00662a62016c11906a20742001c433009a0004088819f0f06538a000c74d0e461cbc3c7879b0002000c3488697005e154c01684af145a2f6c18e831511e610fc257803f06b2029cb94403f8a2212d40ca81c50382029c01f404b8096414c0aa900a8097056c67e403f806660a47b390891f5e413c80380e3076500ce019803f21163da48289009229a3ec404e863e807f00fc7958f851f2203bcab5403f81d2371c7a28f411e6a3d4c04e84c48067470c7b390891f5e329c827402d80021cbc017855300061a5c348834b0f361e3c3a687170e461cb4016842f17b61c4c25880390066271c321843b0a5214841ac809f03b20aac41f974f022d00ce0008003005a1d34217823d17b500b634b86910e9a00b422082970c8500be00180010f361e3c391872f2a1600bc54c803302be0942019c2e311e657341b484af015500bea85874d06260c740b9851b06b1000e001872f0f1e00043968cdd2e820e44017815f238900be39187170f1e1e6c000872d19ba5d04001839115320d2c3a6803304ba44b4389815f200e45b48e191c91ece3ebc0b08413005d00ce3c7872d19ba5d040af90db0ae2470a017c273012e01e2001c02f00020d2424385fb0e461c5c3a680010696000c389872d0f3600bc108803303da07a42ab8349090e154c68d804b095e00fc295404b87fe1cb466e872f1a361a0438b804b038a14ac36c83392bc6020c7e08117088a02048e991d920aa3ed4044c4cd019102067bc91e1201645d48eb90531f6647440aa8273207d012e3a681d9015e146c11d403f838a338a017c00100061e6c39785530f1e0d643a687230a36155c516831d022a0814b2a81d0800706543cd80010e5a0d2c0ce800304ba338a001c7170e9a1c8c090879b0f1e1cbc28f83590eb6031c254948f07e6153c95b8115308e2e62000c79b0e461cbc396802f02a6012c0cf8d1b19ba58a4735874d0a22024cac7836b0d5a00ccb2184430cee19ccc9e855304060ff40e58f9520760d3c15d8001007e000c0409005244100fe7d5803f03121fb43fb808921965c2c8c7408984ca453a01fd08304ca41f2001c00321221edc0c54003807e403a000c2bb1f2a40ec66e836d2b1e0d3c3408001031a02241208247000653c2123c03f1fb50906139826920f5022608681890fde1f9442f8089316616842f8827304d23eacb56913c831b104c20a8b2e8113) (q (ReplayFast.packedGroup 6 0xa14ab48f03083a18b404c871d012e081c00381c3038e5ee456a834d16ee08745ba803f0db207a419c94530492087c07180c704e24b3a04cd45f2e6e107404b80c30cc6604c2b140978e5e011c108872f0e3a5f0431b862700a207a441b81c30e3a1cbc028837f0b72558cb1482c1256a047a028c72f008e00740f7915a807b1accab14005812e05ac002803d013204147a490c1205a3f8c076805102aa001c396800121ca09cc87197df01d2111491a4105800e1cb439790e5082a079204cc00502d602643828e3d000e1c8c267409986a20af201ec16b000a001c7a48e3d14a600f46e38f9703e207440b68132807b0014003816b0e5a439471e8a530e4605b45f3814927360c5c85b81b321ba5e8c2e38a9c800b025c1cd800702d600f40b68e93000a0a1c0fa98c6807b025c1cd800702d6410c39691790e46055c04b839b1eb203ac04c820d0ff61fe401e8e93000a001c0b585e10e5e079481c969f04c209a4888913b256a0894a3c8fe10cba08fc4ce97651b4a0a5c1d7870f0bb10266003839b02d60264397917481330e6cb884097820a05ac8b68ec31ece001c01e815b2cb2047439791c502ca1c5c39680010e4647241ea8273082a00cc04c809721125f9c7d7415b80a601448a58277209d041686190f102d61cb487782730e5e43ac0008f4b007a549c7209659020a40bc028815b0066026404b90731f32261408e97e6820b05ac39180010e5e1cb438b816b2cb2430c87782731e9600f4a93811d04ee42e402981051fca07440eb8daf0066025c7cc410582da390438940d7955a308c547879b01ae023404382150441035e06b80cb020a18242ef41058196041409740cb8f3646f400f839d220e085410b84970195035e3cd8aad01ae0bcc394817b0a161c7419898010d461774bdc42f38e62035a178c6d93079067e074819e85db03a48ec42eb871606fa16ec2eb1a262a442a182dc85d72a5c29d82dd85d62a5c54c82dd05da0b8c165837929710bb617582e711f248dc99582ed115e2afc54942ed85ba1dc417682ef84a605da176c2e711f248dc9a488af26ae2b12175c2dd307e2a6416e82e711f248dc2a795b5115e23e491b890110ea068c55d8ab9156e4d2433895d331562b141ee943716a90b9ea51948315510b7616e82e712150b7617582dd15310bae3ba93250a9e2a42173c7ab29462b44554837d26950b7e0fb83f91216653216ec77102be2a5c165c1f7123903d637680f50e6e17fc12942c78c9e16fa162c905122620e2161c8a5120a252a15dc20b092615da15cc17f28510ade0df8a9880331b14381893929960064ab186290bba03a42f341c985a64dc20cfc1c9244d06160cf86e4821b4bf43d598d126bd02960ae87c30fb22d2cb6486e9021a1f0c3df87e50fd636440fe8185030e1bf425182d9014a4b84bff42b39f8e15c47e142adad2e0cd2153cf81285e50da14ec6a9290109fe13f8ee8853738549ef4299a696242ca7f9353107107de97e87ab129506fe2a68837037e2a7a0d5c1ab03ed06fe2a681bf0a7e1e449b08545046a087454a8a9d152e2a2432386f90b1d0a4e1c2977e850f1c8c57841bf8f2205de1b8800681cb039410b957482831b1431487331cd658a4b0684cb042a1b540ea413d8dc22dd207ac73900021cca073c33d2a220e7c11882c90499027e16c97d281130074021922a80df19d40a04043b2b2010c883806f013e0a1c0f684870836486c7e48089244d027e037815b098e007c91380f503da078c7e490a5310a3642021c06f026a1c0c263873b0e661b1435e86ed2472441c0f681e303de027c0ad8051245a482c7e490a5003e105402180e7021a09cc9f6409f82ee056c09a809f2802100417e8339027a4ad43f387e910fe13fc0df922d24163f2489b826f14d506fe7ea81bf23b101be14991072456131ccad806f244d0a4e0f4906c8507045c5db86df0c961a92140c4f517b909fe72085711dd909f63488be081e7528c59e402d8e82522a000c02d0001013602680f2809f01340274061809a018213dc04d32c109d60268824814701340514271809a4e52050c04d014109b602688f084cf01347f34265809a1322131c04d31590976026987c84b301349d54257809a4eba12ac04d1875094e026879c84a301346c2424b809a365a123c04d18b1090e0268bb8848301345e7423d809a2d1a11dc04d175908be0268c86845301346844205809a30120ecc04d1931072e0268be8834301344ef419d809a27720c6c04d1945062e0268d54831301346bc417d809a2e820b9c04d185105860268b5882a701346264151809a2f0a090c04d172104660268cb4822f01345e94115809a3452088c04d183d03be0268c3281d3013429c40e3809a32fa064c04d16fd031e0268cf0817f01346ba40af809a2f22055c04d1a4502a60268c2e814f01346af409d809a32ba049c04d1b2502060268c5280f301346a24065809a3522025c04d1a5d00ee0268c10805701346484003809a33fa000c001005606543a687170e461cb4267803b17b602040258003053e3372025c52b087e110421796291a36027c85f400380021cb4015803b0e9a2f6c04086570f1e64342ab85410676073c2a9851d00f2190c118901b0cca19cc1de804b0006024c0328c92812701345ba804b012601946a84093a97e193c48088ff0346) (ReplayFast.packedGroup 6 0x9f400d406f80de006a014c029003507260e4801a86370cc400d41df83be006a0a2c1450035053e0a7801a862f3bd400d414d829a006a07dc0fb003504be097801a81fb03f400d43158ec2006a126c24d00350316062801a84f71a0413d4313aabe006a186c8b900350c26556801a835b06b400d40cf8d02033a004c00900350c1e347801a860b0f9c00d43019a8e006a17dc66f00350be6300801a85ef625400d42f399c6006a177c83f00350ba64ae801a85ab181400d42d388c6006a069c0d300350b462ef801a85835d5c00d42bf8b0a006a081c10300350af61fb801a856f496400d42b3a712006a14ed10d0035020e041801a852718b400d426584ca006a144c49700350a1e781801a850764bc00d4279b182006a13bd815003509d62f9801a84e762d400d4269938e006a133c99f0035098eaf7801a84c34df400d425fa6ae006a129d3a7003509269d9801a848f1ff400d4241906e006a11fcff50035088e1a1801a84434f4400d421b8436006a10fc5ff00350836340825283eb17e400d41f38f1e006a0f8c79b0035079633b801a83bb19d400d41d78ce6006a0e1c657003506ce32a801a8363194400d41ab8c16006a0c8c609003505e6169801a82db0b4400d416b8d42006a0b2c69b00350586351801a81e72f2c0118bba81cf654c09a81651e6e4d94062837901e623fc47c8905104248dc3d7816116922d6c37180e681e7520c0794161915e4c945a74135a6ca0e1c085838302c21bdc1bc8165032613f4a018025024208f416b86cd0db2032419e813502a20f7c0d68243184a08ea09ac25d024211f49928f6f121e244409a88750f5a574c1ee8f0304c613c4279857282cb4d941b8806302ca094c0034165803605941c1837907a605ac0b082432e76242c97e80250192492c0be416b804a05ac5a8849b169905aeb8f973b0dc6242c59c87ab297d0596031838306f2006c0858b5b03262d24371956126460dc447f8207000e2084129857b3132027a017c2e9005d018e1b880630f06001a0adc647090a23ea0abcbb1171262fc5d34095968608f459f8b3b1bd62cf2031c02529c6018c0df82931cd60064397819315324a043ad81bf04cd018e14981bf012a055ca71801b0326018c57a989282af056c0df8fd902ae09e4a7181931ac205aa0adca8b0326538a0abd6032575025600d80950ac2156ca3f8fd9010a580ca2b941d2fad055639d993d2ed50526074995a82730b6c1114133837e6142080c381020103b60769360823f1ae40f940c58cae031205ac6cd0169045e3a581dc820b0de4623401b80362e7a080c8271052493448692c90c3a57d207bc37d053102de09b8741036223a447c829c80372a7c05b8bb701ee040400d811707f22f52080c0b7176e045ca5188f926561584250935f171d02de2ac801b17aa045c37089a8803704040bf8105003602dc56c811701ee353448187ad11fe220c2b786e10aa21554588945329be496c103812509ba0dc429781d4816f006c2ac81048037041408b86e100362b6465085610eae02dc642401b820a5fec00d411d893e577a00dc105020205fc08b86e11632353425088ff11f24cac9af8a9105260dc400d958f155e2b1c08b874129a6577c59583f51621041610e80f70ade0bba080c0f70ade0404129800706e20872080ca9f0ab22edc08b86e125821d5a07bcbc1153e03dc2a081171ab62eda07bc54d153d03b633c876506325db2063c0c729d9038e12e92da81c31bd412340b3943e4a84230402d82ea55a200cc02d00321bfc3c4867d170a00b441b8019175600b400c81bf04762e9c4b3896b0c8e03842ac8ba5021a381c43888ab11b602cc47c40e1803200b454a40c7aaf6097a04cc2b31f3901261cd9452805b006437f87890cfa4d840df8099010a00b40a88bbf1712191c02488ef117a1eac3ae8b98809317842f180f7177900b600c8099010a4d8401680c7009217842f180f7015e37ac5cd40c7848237ac5ce4049890a172446e88ee805b1bfc016821d01321e2433e9361171a2cec37c85930242191c6fb849f170500b600c86ff037e00b4bfd984e805b156411a836301321bfc3c4867d037e00b4a2e8b7a805b026432386ff0ab2144400c80850f1219f431b9361244e147ca57836f0d8a61b43ac8481009223fcb7a8a9d005a2a2a04cc6ff0f1219f441b9361179a2e3c04c8bb705062f1c0c886cf0dda50e204cc559153d00662af8235106e1bfc3c4867d0abe154400c809915b2191c5488ad31e022b4204cc55f106e2a7c04c85510abe2a5a04cc6ff0f1219f42af8099046a2a4413a864703ee1d6443888ab11b623e448f80b3a65604e204cc55f056d00662af86ff0f1206fc1b8946f29a2006453d81010355006637f87890c6e0dc41b38837052615440df8099004a006204cc0990a121bfc3c483710c6e189c80182932b960afa04cc6ff06e2157ca68946f106e0a4c3998737051224e408e81b901c1025e5dd80b31795011e1019894807f1bfc1c38e88807b160401e915b0e5e00fa01ec72f007a00fe00e8046807b026401f803d0e5e1cc4937957b008e071c16a832716f900fe3979737083a025c023403d8e5e1cc43518101076200fc313803c812f070c0e397b880a309c410e403f8e621cbc351810107623fd404b856300a21cc439786a302020ec49b28ff502f2))) (q (ReplayFast.packedGroup 6 0x1d2c0648b870032191c3ac89030f5a23e4995803f0cc6030c15d8063084a186c449860d0922511c23081c700a9018e466923d19f101560e6803f0186115ca1782a301ba01542b88fdf218a3d1c9488e4480ab15d47ae91892226082402a826f246900862af80630ac203245c3821d170a2cec25186e305b60b0c5c18c5126b60124b464005827a00fc2b7856100c6191c002848500420b242af932d012a2e14145821d170601247374021800a124c2428085000e1bfc09e803f0e96191c3c180c30eb2240c48287ad0f5e055c103857100423dac39184cf2a4207440fc8fb282af00fc061857507460e9c0b3815703c607b40f4819f02d23e2ca908f40833f3d14a908f9082d30c0c01f80c302d23a443f195031e55055e7a4952101723e5c3e181f903fe1f941168169205900861038571193900162b08005019204f4003877f059200fc3a580c30cc600847b489c52a423ec2002c007027a00fc2b080c90c8e030c00240858abe021209ec48d0c8e15842b784450e96032407482ed0032067c47d839b231a0abc15889c5317500163ac88f926561e442af878302ae001410388fa8193150409e8063019104f6a2f8559027a00fc23f848d0a82155c2a983fb034e44d49838d04827b15042ac81e7041a0654288813d059a489c0e781cd203d04f600f829f056218343a686650c8610eca0940c9841a05da01fc0c904722e045ba86e1027a045c3ab88f92656090401f80090ac20e2461f89bb188500fe09e81f3048200fc5bb81418abe002201fc37916ea5f5410e803f001104f6004856116e6045c09e986911f24cac5ba89bb16f1035e36680d7028108e600480e7043a0df411c40b78dc21bd424f80b68473087406482c526b6645c47b890a846b152c004414f829e1cda110c2d105e5053e0a7873883ef07740f986ff2f8100663bf878700310696320862f30ae06920f3c20d000d04ee10a821701ca04ec144816d02c106febb896b10a55061eb6e86192b6d06162a9800882c7155c004415f8f5607dca518b96826705f41e080ae825b14cc8f241259bd62e5a08ec54d0011045e2ac8008821b0e240044109832a0022078c1c304c503b6182830080ef596403b40e5842a0a24097403f80c600fa06bc1972ecd0306bfd80088163039c004407d852a5d6c00440578ac20022029c6692a2e0e8c1cf81631a4d0086323863311b61eac08686d68013014c004800b80fa0612004c07d064a015c11a80d71532002c17388ff110620840588add15662c2c5dd80210e9e091c04183bd0462642ca888b1315961c0c1718008816308d419282dd152a491454b402180fa00845dd407d80a6015c0f9817680af015c0298063161609ec003837100a5015e11a8a890dc639e437a807c80a70874005c00b0162014c11a831d2fc203e454a400b8162015c029800b046a2eec1be831d172e2c3437086f52b9e035a058c0570161002611a82e7161623e4250932b26be2a44004802105de1c9a02bc00b152e08d402b8a9108562a243718c5109422a4a02bc55b00ae12842518afe80af156c23480530f222a6411a81f31c0e23fc47c932b27021454289817f084a015c5448a950dc6030c3318883046a2a4ca6f93553216049410383bd324e074202bc2353006015c5bb40539512002c0788053046a04240998379152e1d0437182db152a128c08e808530d2240447f88f9113a5e6c995926b153a0d54076939905162a6c54781170182159407292d6823b08d400380d70aca0c8c08b829f044104260058a9701e208d400c83790ab62a442fb82c326b60d5454986151e0103c6551823501620c841be86388163002c5518a99046a0df41fc82991555002e11a8a8900162a8c983807d85ba2a52005ca89046a01f4ab088f924d623fc41089a1120a1ebc48088a70346191c16d86e3123e02c4a15966f0c3a188c29f8a99004e002ca2f8a8e8017191c246988f0536113422882cd001502c611a95611202229c3238379037e155454c8a910c660de40df8a99046a154454a8049152501f654480b100fa0de4120407d8a7e2a6403e8235269622aca4188f924d659bc14582e915222a4c54798db0aa22a5203ec1dd03860b6c11a86e3086a14bc15c807c81632a2411a834f02be4d2c4858aa3260e4c94548854f1529014e11a832515160dec17083270eae1154a1488ff11f2208405885110a7e2a64544926b26a20a34147861d0c2a527c46d8847104e0b841bd8741067a4984013809f2a2226841cf80f1021209ac0c387ef0fe61fc43ec8807103604b411c82cf023a079ca92933b00a60c2a058c327069e02c41758a98816302c4544400b881e002a058ca8b046a0c941bd949f108e0b84a14875711f249ac9a8828b0c2a188c14783290ade23fc41089010346209c19e9261004e027ca8889a1073e081c118826b05924b5c0588a8f06225ec2058c12502fe02c407481d2862303c4246848931d60c44ac14329846a1d5c47f88211202068c555893112660cf49308027013e54441cf80f1021208c413582c92a3e061c96b87ef15c61edc2448450864f2a2c11a8325305a2a8a192c2350dc2331a191c235152a2a3cae18a968643035c11a431d846a0b74bf04233875e5b3c119401b9e6e006a031c68100c5039634080e4808f011c00d403f807e006a065c0cb0035035e06b801a84fb) (q (ReplayFast.packedGroup 6 0x207430e95b880d31bdc034953509460344c0b890b2be901a637b8101061d017e0098151016260a410e8b4300260a645e2405b80b21cd202bc1c303ca094c11f828901f9004e00281410025013e3278b1729290116bf68992805b00242ab8009046a00140f28059002e03a401681c301a6143cb9b8175008a020c3c681fb086d011611a802d000a07940e180d32e6e002400b80e9007e008402c9801000a004c028804f01be0f041289627017d00b602282350012005c0748021000a004c02882af238e001402282ab010608d415782a1001203540e180210026014400b80e9007e49bcabd8059071a013c02b805b023600b4035863d008d016e0b996270221015e38280e903ca08fc10d81650a1e5cdc321872502ea10e485f842f00ad011611a8009002e03a401f8021000a004c0f2805903860354028805b3002017c20c83eb04c2011402387210e2a0e3431e8439085e1b6c779807f2eb9017e074805b30020164287973702ea076c85f82a903f647ac89480a280b7091c041841d00be0aa42f34017800a0794081805b048e020c10f83d1079e0accb0f805f0e2a005cb6682250186019e06a82a90072063c0e8405b800a10c400b8a1f0051005e002957b24de005c21881030042004c0f28059050e011c17b899303da07e426080c3062e587c0e880dd05523abc72f8e1f1bce368c03d40178862005c0ff82f680a7014c00440598e5e006a02bc0590db5013605480ab013a029c785824a8053030c18b401b8052015c01e817b000a006c3988161005215e4937876708020a14ab48293009a0c5c01f80e91c4e016c0e68511050a0d3415482fd2cca2114030831f019a0174b33815d02e23d44225913280c35994422876900ba599cb349681020e1f9c0cd8f512a3e41e202ed099203255ac7bb405b800a086c01e80d903a1015e0e780068053001439881610526013410d87290e3a006c0bd803d005200fcbdc85dd109641d200dc04d000a00f43988293003606d40dc81bb0af20c5c030401380260902026c71d000a05ec20e850f06120c6cc00401b800a1cc41498029007e5ee40db80068027015c00281f3009a0a0c002804d0366047408b856503f607dc00d86ff03e607740c8816b00264794cad81752c3e1c942ee84668027043400d8005023a045c2b28201040607ec02681f303ee1bfc0ee874b0026016c0e693c080b7043400d8005023a045c2b28201040607ec02681f703e61d2c0ee86ff0026016c69580c31e520a74ab8844500ba33b404c86031a3e175c03380a48027030c7948005036605ac14e9571018e111439287311492074414f82a90b36004c0f582ff1f59004e7e8836100da02e43e1882f0fb21f94009806920cd004e009833d03fa5a047ee4013802602b47fb406d9e7a3d0c0948e751ea90136002811d022e15940fb801b03e60774036806f0e4a0134cad406f800a045c0ee811d03e6006c2b2806d032207ec03a814d000a047408b856503ee00140f981dd022e0b040378175009a42fa03ac00503ee07cc08e81170e620522036c005005f070c0b2401b800a043408e800900362d4c10e8b99174e01d40a84025842e0392010c00506e201f4010811d03e204ec122800903265f6406b81d48043030403e8371000a009400480c526ca5f6436c806d012a0514100802124f600bc0268112805f1b6436686c5052a065c1b8874f017600bc22f83b5048e0c340a7827d3166551a04ac1ef26c901b6004936503de001400480c500fa5f6436682d3016a088c36c86c5004a0a543a7806d028a0084314873324f658a4c5993b7060e0932036c29506e207249cf82d5004303a401040558322142c0974005800a0022008c6ed31d9001603680550022001400c810b02a208f47848547047501b6002806d00aa042a036c01100320df40368005012a641c48592fd019e26ec12140cf86fa045403180c98092081204ac019002200142ae823b1e1208f2036c557000a0044036945f007e27d42a9822880db00641be932500da243a042d45f007d01b6a2f8485024e00fa031c4a10785015602a8063000a00442ac82430502157c11d4063800a04740a84055800a158409040498c36188c16d837d12c60d52008c17d000b01240028ba3019200140248bbb1bda0042024c0550022191c35595c50dc203245cb4011819200440248005019200445dd805592d2014e07381a880931b845cb401181ce0042010c19306e2065cbb381d48023004400280210a962e4a010c1a90cd2004410986470042542402482c9003227f414592d704622cec371956105b650c447f817f104264c40964049aa1206a42b780190a8e19a432389fd12b6257c5c286f5326a0f84162811f114e1ebc0294021893600fa008c0110033039c10e4011800a00440678ba701f22f12008c0110aba191c3ac88f924d64cac47f83f9000a08340f380c9169200645d78bd1119a188cb3780f317460124caa82a9003d00663a086e305b65d1c5d74011800a2e4c1fc8b88800b158400280110a9a2e22008c0050192004408e8bb0802300143238f010a9a2e62002c647000a19ac2428e07120223fc47c8875114e20849958633059a00444dd935f02b610ac28b86b904120e74237815900da010417a89488023157c00880c91749004600280c9024900162af8021000a15bc008813d0ac2) (ReplayFast.packedGroup 6 0x17c279801b0e4a1c642878695285a4e7c22580d3132626b47b94029800a000c00e80270a5e00fc3278007039e07340048553032a144402f802909e6006c163869502c221141548083300201742258f6507323dca014c007004e073c0e681c7003a00240ca851100be34ac3018f392ad62114c129100804f001400e8009004e2b5431a8293000a002402f81ab0322121ccad8005001206ac0c88487038600742a981950a1e05d485f816a804f00148fc801d0012154c02f86d9004e06ac0c880cd090e656c09f850e803f00242ab801d800a017c0018021003e00740f282b3000a014c16580f1011900760028029003e008402f8003000e02e400e8315162e1d5c47c8053246e49ac1659325322e31fa014c005003e008402f8003000e00a405c8703003a092401780492f920232017c00500be001c01480b9003a086c00481d703ea022407482930b820552014c01f00be000c02480050006079400f80212f922e5ca5188f9246e4c440148287053a5bfc159803f01d2482c1e08c9f27ca2d52014c6c918b5007e002802901ae000c003801f0172007418a80a501ca01d421584f88053035c010801f01720014003801d0e0609240148023013900a60028007003a1c0c12480a1000a000c003801d0e06092403f875711f24cac161935b26a2188c91e8074803f001403d80568007000c004803b09e6007c02f8029017203a40214029800a07940178005001206440d58487000600ec279801f0292017a001c005001200ec279801f0152017c0d98003017209e4218823f0356087c243805301860cbc05980468007001401d84f30e06092400484c70126017c00f855d0006051c0148a1f010e1af40c887328053001438181b3015200a42f081f500a21dec7d282bf04c90146054818904da0192014c005052600a2001c093003e000a01dc009007601442ae823a807700140288093003e017c05c870300e20b4c001c2430152017c03b803b0006020403c93250ce20cf416c8f6f0dce2434a9a8821013d01de054806308560814654815280e3654c030824300d305f405480630f0a0322030c0a9045e0634113802a80a302a40298005003e131c05c8051007e10c405486f50eee2434485888b249a018425184d307ba011c00b91f680c30014088821b04ce0a2c14a966f0319014600f805f0152024c45d811100a206347848b9680a3008400fc009026a007a013caf90036362200fc0050152058c2a9801f00b6517c01f805104ba4c9c4878913113a1ebc01380610e760cec1cf82c902c1018600280a90bc207d40344027800a058c02f8051015209749938553003e016c01381ef0402243c44e945f007e0bf4003801b300203c4a3580610bc201a603492a702f9018600281950a2236241498161218e2b5415782a9039a0184713405b800a1c14376821f00b60c52013c051000e0654a2f803f004e04cc8f64027b00206fc0e3832e803f017c054800702c6154c0ca8077009a038c0378913212a08f40be87af004e007c009806d23da517cc0083db2b92394200fc0050106091c10f82b505524f3ca1791fb1ee6007c8aa91ef081201c2049c053015101a604980a714ea02aa006c005001a035c10f80230129012602982ca801b001410f81f5012e07c402f802105be00340778b6b00920df4032c06300c9003600281f100be07d410f809700420b7c063800d00420872006c0050bc24d2448793590b96242c926889d121a1bcc10f81f504b20df411e94cd05b6060c0c080af2a2e23f470486e70b561294034800c812f014c0108243011b2ed4046931129d218544858c1b1e5a327a046c6f30cda50d4a7494ea810f287cb2f927a80f702b4043803f02c601ea043c005010e07940d98431011a1d342ab852f2fea09a415280830349023604680b5012e019e00281e50106091c18983cf0556035417782fb0262019a046c08d011e121c05a407b8152035ca3195c300f5002e0108553001502b62ae800880ff1b7c371807e814b02b4011809880ef1bdc070403d83de071400282130422083c0f680a5007a02e40f2843104e611ec50f97e9279649d420b82f904ee0a14119403d81ce139425684ab000a083c1088289007a135cadb86d1014a06cc0e381c500ee108c22b829703bd039e2ae8005041e084414480a503d2071c0e280e7053a0a4c18b92b701da49ea079c699264d039e002820f04220a240e381c501ce03b6283822081cf1574002820f04220a2405281b303d207b401081c1035e071c0e2927b1b8603b418b812b072a0ed407380cd087a1c8c2ce40e7872a42c4002824711924ad40f08bdb200e413c8df91c51fb212ea052c21301d102860118b54809b095405080a48027004c02640e58026303a06fc01317a1037600980f281b3004c07a40518026014204bc013012d035e0098bba81a7004c07f40238026008a068c0130209033e00982708143004c05040cd80261302063c01304ad0316009856a8183004c68540bf80262eba05dc013191102e60098562816b004c2b340ad8026345a054c0130215029600981188147004c603409d802632c204cc0131a4902560098bca80ff004c618407d8026340203dc0131a6101d60098ba2807b362401e8af880df004c1c6406d877a0f04aab803e80d71274c91930b0bc223fcb6995b680d31bdc034809f0272)))) (q (q (ReplayFast.packedGroup 5 0x58c002805f000e0424001801d048e00040088705004600fc062931b0026528c47c923724d600cca5880b719060b6c5ff4033b22e325a018c3c100d500be0028003000200443828109003a091c011803f0a360a448e683c102c6001425780030002001c0c38013050e528c47c923726922dac6ae93071859008e002874d036614bc21a94552ee60adcc3a86d9095e12c432180c5007208ac9de401da8be000c000801d00365ac200ec00500065bfc143803f0002004438281090e9a001c02f801d0d8a0b94171802301060364abd926f14925e3c20e80090062121c287855703a205bc4c9825b01b60aac1bc860701e611f448580290f56528a011d8012b925f5a00ec0052dfe0a1c00180010e9a048cb18808b011e0244bb883d9006a00dc11b8005018a052c0f282ad08f500460018001005e12bc008801d0012555c2ab803f000a00ec008802f095e000c0008007030e008c143802718ae00ca01dc2f1005d0046002802f0d961b0c00180010e9a091c00d80d907a22924b9b82ef002100be0048005016200ec0178247077a06c4003805f0aae6434153803f165a243c48581a310ea1eac98580290ce211f49d48dc7089d00ee003805f016234dc0268557321a1b8430884ef007d00ce0278028805f001c05880090aae643401f8023004e00a498588f9246e53046838631189100a611782291e120812013c05f29624c94487890b03461eacc55930b014d008e003805f009a1b842778610803f1c5439086da803b4f54bb795b68037001410f8247095e5e3cadb4011895e12c4a2481990a5e02f40e940078036001c054805f00ea528c47f88830dc2004400e990b00da025200ec007017d004600280a900be528c47f88830dc2004200dc005000e02a402f8075294623fc44186e101ae008c04a8011848e0ef4c8580be800f0024002800b000e061406b800300ea02a437094a311fe220c00684a11afe208406e824701060ef411884bf09e6004419d8a5f0aba02ea003c0a900ea061406b8d7f001215740514003803a0214002801f003a00242a9800702ee01bc02d81c304061754001805f00360014131401b962e52fc47c923711fe220c1bc80f30036009c04c807d27e60302013c0050bc252fc48287af1202068c32783790e825674483942d084e420493180eb041213cc206873b06760c641cf8143037a00cc04d97aa8037111406980df017e21bc03a4007803a64dc0028007003a000c013852f038e07340e78029043e2c5c002801d043e572401f8009032a144402f9665108a0174b33801b1a5655ac301401b800a007c0c881f50356087c2f08003007e193c00e80090aa6) (q (ReplayFast.packedGroup 4 0x3415e817902da03541119275040607fc0088705008a0ce410c83cb085d00460028001302200f400b800f000e017c4d68b2d1216493413f8267135a0a2c00c85cd06a9003e0108001810a02c40078001297e23e491b8007172a1c34a60400f82fa000600180010022517c01f800f0026005409a8008802b000c000801128be00fc0078013000e017ca5881630051004e003805f0dea1b8432780b7292a04dc16b83791116582caf4400f80060004222800f0036004c37080311751004e0018001088a003c00d81090022001c00a80a6801f001402f8445001e000c008870500021d3400380130362091c04186ed01b209d461e894709e6262420e80090aae0a8c12793090cca05bc0689327121624443d587ad2616491c11440139752042400880070026005600a81630451005602f802708f20df414581d92eb20022009c007314e23e4004923724d6645c00c400f80060004008870502120074011803f00260f04017805f05fa1d34003874300661bd427a849f27e620046e2800f1102220c16b826f00822224456801f09a613542ba8573212e102400a403380060004008870502120074011803f00260f0402f80070012155c98d8033314e1a2447c991918f900ce0028003000200443828109048e008c01f80070452076406780268027) (ReplayFast.packedGroup 3 0x14c993400d8012157400040038012154c000c00d000600fc00394bf11f248dc000805326650006006800700be01240008ba4801b000c01f8001000e017c006818b0096014cb13400d800600fc000800700be003c0068b96801f001c000805f000603a401f84f5296200240078115005a014ca2c91f5041607ec1008203214241a46528fc4801f001c02f800d80a622ea001c0010172000405a80050862000c000800d057a06cc061981102f2604c01e800f05ee3f5c0338a1e801f00440008017001e0014001800d057a604401e843103ca001c02f820308ee0a1cb0785c1035209fa008c0050366030cc0980030002))) (q (ReplayFast.packedGroup 2 0x24001818d000e003c0048092801f072c0d0819d00021cf4451806104be2dac01586f300c61ba4a4e810f00e5002600480010aa6003c003805f06fa0fe4008801317f64c940af890a80270014003805f07f2000412f8c1d0de619b4c7c8b968023001c07b800f800e017c0018049001a31fc338815f1216) (q (ReplayFast.packedGroup 1 0x32a003c001000a009407d4003800214340028001042a03ea000c0010016001c007837d00060024006800f00d2017a001c0030012090a007c00500be) (ReplayFast.packedGroup 0 0x28001035a0004002800300aa001c02c857905a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38319 : (runProg 6 (evenMask 217) (s38319,get4 s38319 0) p38319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h46 h64 h78 h86 h87 h90 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3483,Z7119,(R u1 Z4 1)⟩,⟨(R u111 Z750 111),Z4510,(R Z7803 u104 104),(R u111 Z750 111)⟩,⟨Z1818,(R Z5368 u90 90),Z1818,Z1818⟩,⟨Z2704,(R Z6194 u30 30),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z165 68),Z3707,(R Z7333 u30 30),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),Z4716,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,Z5535,Z2035,Z2035⟩,⟨Z2859,Z6430,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R (R Z7478 u64 64) u104 104),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z5013 u15 15) u106 106),Z1346,Z1346⟩,⟨(R Z2267 u60 60),(R Z5716 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6630 u104 104),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z618,(R (R Z4238 u23 23) u87 87),Z7658,Z618⟩,⟨Z1566,(R (R Z5257 u23 23) u87 87),Z1566,Z1566⟩,⟨(R u111 Z2487 111),Z5837,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3246,(R (R Z6880 u46 46) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7166 u64 64),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4568 u106 106),(R Z7835 u104 104),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z5396 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6262,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R Z7388 u46 46),(R u65 Z202 65)⟩,⟨(R u86 Z1105 86),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2089 57),Z5562,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u104 104),(R Z6489 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4056 u15 15) u23 23) u87 87),(R (R Z7525 u30 30) u104 104),(R u65 Z431 65)⟩,⟨Z1376,(R Z5038 u15 15),Z1376,Z1376⟩,⟨Z2326,Z5737,Z2326,Z2326⟩,⟨(R u124 Z3090 124),(R Z6694 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z637,(R Z4293 u90 90),(R (R Z7693 u30 30) u46 46),Z637⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5275 u23 23) u87 87) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3319,Z6964,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z7227,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z891 86),Z4620,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1917 117),(R Z5444 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6316,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3789,(R Z7424 u30 30),(R u78 Z269 78)⟩,⟨(R u86 Z1125 86),(R Z4959 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2159 u46 46),Z5662,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6534 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,(R Z4113 u15 15),Z7576,Z529⟩,⟨(R u32 Z1399 32),(R (R (R Z5200 u23 23) u87 87) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2431 111),(R Z5772 u106 106),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6754 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4356,(R Z7734 u30 30),(R u78 Z691 78)⟩,⟨Z1729,(R (R Z5294 u23 23) u87 87),Z1729,Z1729⟩,⟨Z2613,(R Z6026 u64 64),Z2613,Z2613⟩,⟨Z3373,(R (R Z7023 u46 46) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,(R Z7277 u64 64),(R u4 Z146 4)⟩,⟨Z970,Z4672,Z970,Z970⟩,⟨(R Z1973 u104 104),Z5492,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6370,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z334,Z3830,(R Z7448 u30 30),Z334⟩,⟨(R u57 Z1248 57),(R (R Z4992 u15 15) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z5687,Z2223,Z2223⟩,⟨(R u57 Z2952 57),(R (R Z6567 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4212 u23 23) u87 87),(R Z7632 u64 64),(R u4 Z561 4)⟩,⟨Z1478,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1478,Z1478⟩,⟨(R u111 Z2447 111),Z5806,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3197,Z6830,Z3197,Z3197⟩⟩,⟨⟨Z734,Z4416,(R Z7761 u30 30),Z734⟩,⟨Z1787,(R Z5323 u90 90),Z1787,Z1787⟩,⟨Z2666,(R Z6129 u30 30),Z2666,Z2666⟩,⟨Z3422,Z7071,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R Z7131 u30 30) u104 104),(R u1 Z9 1)⟩,⟨(R u32 Z777 32),Z4524,Z7810,(R u32 Z777 32)⟩,⟨(R u4 Z1828 4),(R (R Z5373 u90 90) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2709 124),Z6214,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3716,(R Z7353 u30 30),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4921 u15 15) u23 23) u87 87) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2041,Z5541,Z2041,Z2041⟩,⟨(R Z2881 u64 64),(R Z6448 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R Z7488 u64 64),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5019 u15 15) u106 106),Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z5723,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3037 121),(R Z6650 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4250 u23 23) u87 87),Z7668,(R (R Z622 u14 14) u15 15)⟩,⟨Z1598,(R (R Z5261 u23 23) u87 87),Z1598,Z1598⟩,⟨Z2496,Z5845,Z2496,Z2496⟩,⟨Z3259,Z6904,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7190,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4584 u106 106),(R (R Z7842 u64 64) u104 104),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),(R Z5401 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),(R Z6278 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3758,Z7399,(R u65 Z214 65)⟩,⟨(R u86 Z1113 86),(R (R (R Z4942 u15 15) u90 90) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2121 121),Z5568,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),(R Z6493 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z456,(R Z4076 u15 15),(R Z7535 u46 46),Z456⟩,⟨Z1381,(R Z5046 u15 15),Z1381,Z1381⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨(R u124 Z3094 124),Z6716,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4307 u90 90),Z7703,(R u78 Z679 78)⟩,⟨Z1659,(R (R Z5279 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2581,Z5974,Z2581,Z2581⟩,⟨Z3327,(R Z6981 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,(R Z7238 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4629,Z917,Z917⟩,⟨Z1928,Z5455,Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z6330,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3797,(R Z7430 u46 46),(R Z303 u15 15)⟩,⟨Z1182,(R Z4964 u15 15),Z1182,Z1182⟩,⟨Z2191,(R Z5668 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R Z6541 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z540,(R (R (R Z4189 u23 23) u87 87) u90 90),Z7586,Z540⟩,⟨(R u124 Z1429 124),(R (R (R Z5207 u23 23) u87 87) u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u111 Z2435 111),(R Z5781 u106 106),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6783 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4373,(R Z7739 u30 30),(R u78 Z695 78)⟩,⟨Z1738,(R (R Z5301 u23 23) u87 87),Z1738,Z1738⟩,⟨Z2634,(R Z6061 u30 30),Z2634,Z2634⟩,⟨Z3382,(R (R Z7033 u46 46) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R Z7283 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z4688,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R Z6386 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3837,(R Z7455 u104 104),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z4997 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5692,Z2230,Z2230⟩,⟨(R u57 Z2956 57),(R Z6580 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4218 u23 23) u87 87),Z7641,(R u68 Z574 68)⟩,⟨Z1496,(R (R Z5229 u23 23) u87 87),Z1496,Z1496⟩,⟨(R u111 Z2451 111),Z5816,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3206,(R (R Z6842 u30 30) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u111 Z738 111),(R Z4476 u106 106),(R (R Z7768 u30 30) u64 64),(R u111 Z738 111)⟩,⟨Z1793,(R Z5338 u90 90),Z1793,Z1793⟩,⟨Z2678,Z6138,Z2678,Z2678⟩,⟨Z3430,Z7077,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R (R Z7136 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R u78 Z786 78),Z4538,(R (R Z7819 u46 46) u104 104),(R u78 Z786 78)⟩,⟨(R u4 Z1836 4),(R (R Z5380 u90 90) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z6232 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R Z7360 u30 30),(R u68 Z173 68)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R (R Z4926 u15 15) u23 23) u87 87),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2047,(R Z5549 u106 106),Z2047,Z2047⟩,⟨Z2894,(R Z6455 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R Z7502 u30 30),(R u65 Z415 65)⟩,⟨Z1367,(R Z5025 u15 15),Z1367,Z1367⟩,⟨Z2295,Z5727,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z6666 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4272 u90 90),(R (R Z7677 u64 64) u104 104),(R u78 Z627 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5266 u23 23) u87 87),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5852,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3296 124),(R Z6922 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7197,(R u65 Z30 65)⟩,⟨Z864,(R Z4588 u106 106),Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z5407 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3763,(R Z7405 u104 104),Z228⟩,⟨(R u86 Z1117 86),(R (R Z4950 u15 15) u90 90),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2128 121),Z5576,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z6502,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4089 u15 15),(R (R Z7553 u46 46) u104 104),(R u78 Z467 78)⟩,⟨Z1389,(R Z5053 u15 15),Z1389,Z1389⟩,⟨(R u78 Z2384 78),(R Z5760 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3098 124),Z6733,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4324,(R Z7711 u64 64),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R (R Z5285 u23 23) u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,(R Z5989 u30 30),Z2600,Z2600⟩,⟨Z3341,(R (R Z6995 u30 30) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,(R (R Z7251 u30 30) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,Z4648,Z941,Z941⟩,⟨(R Z1948 u46 46),(R Z5465 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),(R Z6348 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z311,Z3803,Z7435,Z311⟩,⟨(R u86 Z1221 86),(R (R Z4969 u15 15) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2209,Z5678,Z2209,Z2209⟩,⟨(R u121 Z2940 121),(R Z6549 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z545,(R (R Z4196 u23 23) u87 87),(R (R Z7596 u30 30) u64 64),Z545⟩,⟨Z1459,(R (R Z5214 u23 23) u87 87),Z1459,Z1459⟩,⟨(R u111 Z2439 111),(R Z5788 u106 106),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3158,(R Z6805 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z699 78),Z4380,(R Z7749 u30 30),(R u78 Z699 78)⟩,⟨Z1750,(R (R Z5306 u23 23) u87 87),Z1750,Z1750⟩,⟨Z2647,(R Z6098 u64 64),Z2647,Z2647⟩,⟨Z3388,Z7042,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3682,(R Z7297 u30 30),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z4693,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u111 Z2014 111),Z5525,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R Z7460 u64 64),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z5002 u15 15) u106 106),Z1296,Z1296⟩,⟨Z2239,Z5700,Z2239,Z2239⟩,⟨Z2999,(R Z6600 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4223 u23 23) u87 87),(R Z7645 u30 30),(R u68 Z583 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5234 u23 23) u87 87),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨Z3211,(R Z6852 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z742,Z4490,(R (R Z7783 u46 46) u104 104),Z742⟩,⟨Z1803,(R Z5359 u90 90),Z1803,Z1803⟩,⟨(R Z2692 u60 60),(R Z6154 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R Z7151 u64 64),(R u1 Z17 1)⟩,⟨(R Z809 u96 96),(R Z4556 u106 106),(R Z7826 u64 64),(R Z809 u96 96)⟩,⟨(R u68 Z1853 68),(R Z5390 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),(R Z6253 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R Z7376 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4930 u15 15) u23 23) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2055,Z5557,Z2055,Z2055⟩,⟨Z2903,(R Z6470 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z424 65),Z3958,Z7514,(R u65 Z424 65)⟩,⟨Z1372,(R Z5032 u15 15),Z1372,Z1372⟩,⟨(R Z2320 u46 46),Z5732,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3086 124),(R Z6674 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4284 u90 90),(R Z7687 u64 64),(R u78 Z632 78)⟩,⟨(R u32 Z1612 32),(R (R (R Z5270 u23 23) u87 87) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5868,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3304,Z6937,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7217 u30 30),(R u65 Z34 65)⟩,⟨(R Z887 u22 22),Z4604,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1909 117),Z5420,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z6309 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3780,Z7414,(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1121 86),(R Z4955 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2151,Z5656,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z6526,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4096 u15 15),Z7567,(R Z515 u15 15)⟩,⟨Z1393,(R (R (R Z5196 u23 23) u87 87) u90 90),Z1393,Z1393⟩,⟨(R Z2395 u106 106),(R Z5766 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3102 124),(R Z6742 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4344,(R Z7726 u64 64),(R u78 Z687 78)⟩,⟨(R u65 Z1703 65),(R (R Z5290 u23 23) u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z6006 u104 104),Z2607,Z2607⟩,⟨Z3355,(R Z7003 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,(R Z7259 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u87 87),Z4660,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1967,Z5479,Z1967,Z1967⟩,⟨(R u117 Z2784 117),(R Z6361 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z329,Z3826,(R Z7443 u64 64),Z329⟩,⟨(R u57 Z1239 57),(R Z4975 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z5682,Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R Z6561 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4208 u23 23) u87 87),(R Z7617 u64 64),(R u4 Z554 4)⟩,⟨(R Z1471 u30 30),(R (R Z5220 u23 23) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2443 111),Z5800,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6819 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4402,(R (R (R Z7755 u30 30) u46 46) u104 104),(R u78 Z703 78)⟩,⟨(R Z1763 u106 106),(R Z5315 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,⟨Z3415,(R Z7052 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3690,(R Z7319 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u111 Z2023 111),Z5531,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2843 117),Z6416,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,Z7469,(R u68 Z365 68)⟩,⟨(R Z1311 u30 30),(R Z5008 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2249,(R Z5708 u106 106),Z2249,Z2249⟩,⟨(R u57 Z3013 57),(R Z6614 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4230 u23 23) u87 87),(R Z7650 u30 30),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5250 u23 23) u87 87),Z1553,Z1553⟩,⟨(R u111 Z2481 111),Z5830,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6868 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 Z746 111),Z4496,(R (R Z7793 u46 46) u64 64),(R u111 Z746 111)⟩,⟨Z1814,(R Z5364 u90 90),Z1814,Z1814⟩,⟨(R u124 Z2697 124),Z6174,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3471,Z7107,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7124 u46 46),(R u1 Z5 1)⟩,⟨(R u111 Z751 111),Z4512,(R (R Z7804 u46 46) u104 104),(R u111 Z751 111)⟩,⟨(R u4 Z1822 4),(R Z5369 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,Z6202,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z166 68),Z3710,Z7341,(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),Z4720,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2036,Z5536,Z2036,Z2036⟩,⟨Z2865,(R Z6434 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R Z384 u104 104),Z3878,(R Z7482 u64 64),(R Z384 u104 104)⟩,⟨Z1347,(R (R Z5014 u15 15) u106 106),Z1347,Z1347⟩,⟨(R Z2268 u60 60),Z5717,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6634,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z619,(R (R Z4240 u23 23) u87 87),(R Z7659 u64 64),Z619⟩,⟨Z1591,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1591,Z1591⟩,⟨(R u111 Z2490 111),Z5838,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R u111 Z3247 111),(R Z6883 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3569,(R (R Z7169 u46 46) u64 64),(R u65 Z23 65)⟩,⟨Z833,(R Z4569 u106 106),(R (R Z7836 u64 64) u104 104),Z833⟩,⟨(R Z1865 u104 104),(R Z5397 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2735 53),Z6266,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R Z7391 u64 64),(R u65 Z206 65)⟩,⟨(R u86 Z1107 86),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2095 57),Z5564,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u104 104),(R Z6490 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z436,(R (R Z4057 u15 15) u90 90),(R (R Z7527 u30 30) u46 46),Z436⟩,⟨Z1377,(R Z5040 u15 15),Z1377,Z1377⟩,⟨(R u111 Z2332 111),Z5741,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3091 124),(R (R Z6698 u46 46) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z639,(R Z4296 u90 90),(R (R Z7696 u30 30) u64 64),Z639⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5276 u23 23) u87 87) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2572,Z5958,Z2572,Z2572⟩,⟨Z3321,(R Z6970 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R Z7228 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z897 86),Z4624,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1919,Z5446,Z1919,Z1919⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3793,Z7425,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1126 86),(R Z4960 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2161 u46 46),(R Z5664 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6536 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z531,(R Z4116 u15 15),(R Z7577 u64 64),Z531⟩,⟨(R u32 Z1405 32),(R (R (R Z5201 u23 23) u87 87) u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2432 111),(R Z5773 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4364,(R (R Z7735 u30 30) u104 104),(R u78 Z692 78)⟩,⟨Z1734,(R (R Z5296 u23 23) u87 87),Z1734,Z1734⟩,⟨Z2618,(R Z6028 u64 64),Z2618,Z2618⟩,⟨Z3375,(R (R Z7026 u64 64) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3649,(R Z7278 u104 104),(R u4 Z149 4)⟩,⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1974 u104 104),Z5498,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6374,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3831,(R (R Z7449 u30 30) u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R Z4994 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5688,Z2224,Z2224⟩,⟨(R u57 Z2953 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7633 u30 30),(R u4 Z563 4)⟩,⟨Z1479,(R (R Z5226 u23 23) u87 87),Z1479,Z1479⟩,⟨(R u111 Z2448 111),Z5809,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3200,(R Z6833 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u111 Z735 111),Z4417,(R (R Z7762 u30 30) u64 64),(R u111 Z735 111)⟩,⟨Z1788,(R Z5326 u90 90),Z1788,Z1788⟩,⟨Z2667,(R Z6130 u30 30),Z2667,Z2667⟩,⟨Z3424,(R Z7072 u30 30),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7132 u30 30),(R u1 Z10 1)⟩,⟨(R u32 Z778 32),Z4528,(R (R Z7814 u46 46) u64 64),(R u32 Z778 32)⟩,⟨(R u4 Z1831 4),(R (R Z5374 u90 90) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2710 124),(R Z6218 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3719,(R (R Z7356 u30 30) u104 104),(R u68 Z170 68)⟩,⟨Z1023,(R (R (R Z4922 u15 15) u23 23) u87 87),Z1023,Z1023⟩,⟨Z2042,(R Z5543 u106 106),Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z6450,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3882,Z7489,(R u1 Z396 1)⟩,⟨Z1362,(R (R Z5020 u15 15) u106 106),Z1362,Z1362⟩,⟨(R u124 Z2285 124),Z5724,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3038 121),(R Z6652 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4252 u23 23) u87 87),(R Z7672 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5262 u23 23) u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2499,Z5846,Z2499,Z2499⟩,⟨(R u124 Z3291 124),(R Z6907 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7191,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4585 u106 106),(R (R Z7845 u46 46) u64 64),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),(R Z5402 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z6286,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R Z7401 u30 30),(R u65 Z218 65)⟩,⟨(R u86 Z1114 86),(R (R Z4944 u15 15) u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2123 121),Z5570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z6494 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4080 u15 15),(R Z7538 u64 64),(R Z461 u14 14)⟩,⟨Z1384,(R Z5047 u15 15),Z1384,Z1384⟩,⟨Z2346,Z5749,Z2346,Z2346⟩,⟨(R u124 Z3095 124),(R Z6721 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4309 u90 90),(R Z7704 u64 64),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),(R (R Z5281 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z5978,Z2582,Z2582⟩,⟨Z3331,(R Z6986 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,(R Z7242 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,Z4632,Z926,Z926⟩,⟨Z1937,Z5456,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R Z6334 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3799,Z7432,(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1200 32),(R Z4965 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2193,(R Z5670 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2937 121),(R Z6542 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z541,(R (R (R Z4190 u23 23) u87 87) u90 90),(R Z7588 u30 30),Z541⟩,⟨(R u124 Z1430 124),(R (R Z5208 u23 23) u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2436 111),(R Z5782 u106 106),(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6784,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4374,(R (R Z7740 u30 30) u64 64),(R u78 Z696 78)⟩,⟨Z1739,(R (R Z5302 u23 23) u87 87),Z1739,Z1739⟩,⟨Z2635,Z6070,Z2635,Z2635⟩,⟨Z3384,(R Z7036 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R Z7286 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4690,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z5521,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6394,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3839,Z7456,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4998 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2232 111),Z5693,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6582,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4219 u23 23) u87 87),(R Z7642 u64 64),(R u68 Z577 68)⟩,⟨Z1497,(R (R Z5230 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u111 Z2452 111),Z5817,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3207,(R Z6843 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z739,Z4480,(R Z7772 u46 46),Z739⟩,⟨Z1797,(R Z5339 u90 90),Z1797,Z1797⟩,⟨Z2689,Z6142,Z2689,Z2689⟩,⟨Z3441,(R Z7078 u46 46),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7141 u46 46),(R u1 Z14 1)⟩,⟨(R u78 Z788 78),Z4540,(R Z7821 u104 104),(R u78 Z788 78)⟩,⟨(R u4 Z1837 4),(R (R Z5381 u90 90) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6234,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R (R Z7361 u30 30) u64 64),(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2050,(R Z5550 u106 106),Z2050,Z2050⟩,⟨Z2896,(R Z6456 u30 30),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z418 65),Z3886,Z7507,(R u65 Z418 65)⟩,⟨Z1368,(R Z5028 u15 15),Z1368,Z1368⟩,⟨(R (R Z2316 u46 46) u47 47),Z5728,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u124 Z3083 124),(R (R Z6669 u64 64) u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4275 u90 90) u106 106),Z7680,(R u78 Z628 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5267 u23 23) u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5855,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3298,(R Z6931 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R Z7201 u64 64),(R u65 Z31 65)⟩,⟨Z873,Z4592,Z873,Z873⟩,⟨(R u117 Z1903 117),(R Z5410 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6298,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3775,(R Z7410 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1118 86),(R (R Z4951 u15 15) u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2131 u106 106),Z5582,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),(R Z6510 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4091 u15 15),(R (R Z7556 u64 64) u104 104),(R (R Z490 u90 90) u106 106)⟩,⟨Z1390,(R Z5056 u15 15),Z1390,Z1390⟩,⟨(R u78 Z2389 78),(R Z5761 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 Z3099 124),Z6734,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4328,(R Z7717 u64 64),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),(R (R Z5286 u23 23) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,Z5994,Z2601,Z2601⟩,⟨Z3351,(R Z6996 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,(R Z7252 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u23 23),Z4651,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1949 u46 46),(R Z5471 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2781 117),Z6350,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z316,Z3806,(R Z7438 u104 104),Z316⟩,⟨(R u86 Z1224 86),(R Z4971 u15 15),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2210 u47 47),Z5679,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6550 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,(R (R Z4198 u23 23) u87 87),(R Z7599 u104 104),Z546⟩,⟨Z1464,(R (R Z5215 u23 23) u87 87),Z1464,Z1464⟩,⟨(R u111 Z2440 111),Z5790,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6808 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4384 u106 106),(R (R Z7750 u30 30) u46 46),(R u78 Z700 78)⟩,⟨(R Z1760 u106 106),(R (R Z5308 u23 23) u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,(R Z6100 u64 64),Z2649,Z2649⟩,⟨Z3390,(R Z7043 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,Z7298,(R u4 Z158 4)⟩,⟨(R u4 Z989 4),Z4696,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u111 Z2018 111),Z5526,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2833 117),(R Z6409 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R Z7464 u46 46),(R u4 Z352 4)⟩,⟨Z1302,(R Z5004 u15 15),Z1302,Z1302⟩,⟨Z2242,Z5701,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z6602,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4224 u23 23) u87 87),(R (R Z7646 u30 30) u104 104),(R u68 Z586 68)⟩,⟨(R u86 Z1535 86),(R (R Z5247 u23 23) u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5823,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6855 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z743,Z4492,(R (R Z7786 u64 64) u104 104),Z743⟩,⟨Z1805,(R Z5361 u90 90),Z1805,Z1805⟩,⟨Z2693,Z6162,Z2693,Z2693⟩,⟨Z3447,(R Z7091 u46 46),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7157 u64 64),(R u1 Z18 1)⟩,⟨Z811,(R Z4560 u106 106),(R (R Z7829 u46 46) u64 64),Z811⟩,⟨(R u68 Z1854 68),(R Z5391 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z6254 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3733,(R Z7382 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4931 u15 15) u23 23) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z5558,Z2056,Z2056⟩,⟨(R Z2906 u104 104),Z6474,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),Z3971,(R Z7518 u46 46),(R u65 Z427 65)⟩,⟨Z1373,(R Z5034 u15 15),Z1373,Z1373⟩,⟨(R u111 Z2322 111),Z5733,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3087 124),Z6682,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4288 u90 90),(R Z7688 u30 30),(R u78 Z633 78)⟩,⟨(R u32 Z1614 32),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5871,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u124 Z3307 124),(R Z6940 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7220,Z35⟩,⟨Z888,Z4607,Z888,Z888⟩,⟨(R u117 Z1911 117),Z5429,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),(R Z6310 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3782,(R Z7417 u104 104),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1122 86),(R (R Z4956 u15 15) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2152,Z5657,Z2152,Z2152⟩,⟨(R u57 Z2929 57),(R Z6530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R Z4100 u15 15),(R Z7568 u30 30),Z517⟩,⟨Z1394,(R (R (R Z5197 u23 23) u87 87) u90 90),Z1394,Z1394⟩,⟨(R u111 Z2428 111),(R Z5767 u106 106),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u124 Z3103 124),(R Z6744 u46 46),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4346,(R Z7728 u46 46),(R u78 Z688 78)⟩,⟨Z1706,(R (R Z5291 u23 23) u87 87),Z1706,Z1706⟩,⟨Z2608,Z6010,Z2608,Z2608⟩,⟨Z3357,(R Z7008 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R Z7264 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z966 u87 87),Z4668,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1968,Z5483,Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R Z6362 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3827,(R Z7444 u30 30),(R Z330 u87 87)⟩,⟨(R u57 Z1242 57),(R Z4977 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2220 111),Z5683,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2945 121),(R Z6562 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4209 u23 23) u87 87),(R (R Z7619 u46 46) u104 104),(R u4 Z555 4)⟩,⟨(R Z1472 u30 30),(R (R Z5221 u23 23) u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2444 111),Z5801,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6823 u104 104),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z704 78),Z4408,(R (R Z7757 u30 30) u104 104),(R u78 Z704 78)⟩,⟨(R Z1764 u106 106),(R (R Z5317 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3417,(R Z7058 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,Z7320,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2026 u104 104),(R Z5532 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2844 117),Z6418,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R Z7473 u64 64),(R u68 Z366 68)⟩,⟨(R Z1313 u30 30),(R Z5010 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2253,(R Z5710 u106 106),Z2253,Z2253⟩,⟨(R u57 Z3014 57),Z6622,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4232 u23 23) u87 87),(R (R Z7651 u30 30) u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),(R (R Z5251 u23 23) u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2483 111),Z5831,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨(R Z3237 u47 47),(R (R Z6870 u46 46) u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 Z747 111),Z4500,(R Z7796 u64 64),(R u111 Z747 111)⟩,⟨Z1815,(R Z5365 u90 90),Z1815,Z1815⟩,⟨Z2698,Z6178,Z2698,Z2698⟩,⟨Z3472,(R Z7108 u30 30),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7127 u64 64),(R u1 Z7 1)⟩,⟨Z752,(R Z4516 u106 106),(R Z7806 u104 104),Z752⟩,⟨(R u4 Z1825 4),(R Z5371 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2706 124),Z6206,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z167 68),Z3712,(R Z7342 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z4731,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,Z5538,Z2038,Z2038⟩,⟨Z2878,Z6442,Z2878,Z2878⟩⟩,⟨⟨Z387,Z3879,(R Z7484 u46 46),Z387⟩,⟨Z1349,(R (R Z5016 u15 15) u106 106),Z1349,Z1349⟩,⟨(R u124 Z2274 124),Z5718,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6638 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4246 u23 23) u87 87),(R Z7663 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨Z1592,(R (R Z5259 u23 23) u87 87),Z1592,Z1592⟩,⟨Z2492,Z5841,Z2492,Z2492⟩,⟨(R u111 Z3256 111),(R Z6891 u30 30),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7172 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4572 u106 106),(R (R Z7838 u46 46) u104 104),(R u65 Z840 65)⟩,⟨Z1871,(R Z5398 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R Z6270 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R (R Z7394 u46 46) u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1108 86),(R (R Z4940 u15 15) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2100 57),Z5565,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2911 u104 104),(R Z6491 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z440,(R Z4064 u15 15),(R (R Z7530 u30 30) u64 64),Z440⟩,⟨Z1378,(R Z5043 u15 15),Z1378,Z1378⟩,⟨(R u111 Z2334 111),Z5742,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3092 124),(R (R Z6700 u46 46) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z644,(R Z4300 u90 90),(R Z7699 u104 104),Z644⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5277 u23 23) u87 87),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2573,Z5962,Z2573,Z2573⟩,⟨Z3323,(R Z6972 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,Z7229,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z903 86),Z4626,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1924,Z5453,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6322,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z3794,Z7427,Z281⟩,⟨(R u86 Z1127 86),(R Z4961 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2162 u46 46),(R Z5665 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6537 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z535,(R Z4118 u15 15),(R Z7578 u30 30),Z535⟩,⟨(R u32 Z1406 32),(R (R (R Z5204 u23 23) u87 87) u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2433 111),(R Z5777 u106 106),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6769 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4366,(R Z7736 u30 30),(R u78 Z693 78)⟩,⟨Z1735,(R (R Z5297 u23 23) u87 87),Z1735,Z1735⟩,⟨Z2620,Z6030,Z2620,Z2620⟩,⟨Z3376,(R Z7027 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3651,(R (R Z7279 u46 46) u104 104),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),Z4680,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨Z2806,(R Z6378 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z3833,(R Z7451 u30 30),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R Z4995 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2226 111),Z5689,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2954 57),Z6570,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4216 u23 23) u87 87) u106 106),(R Z7637 u104 104),(R u4 Z564 4)⟩,⟨Z1485,(R (R Z5227 u23 23) u87 87),Z1485,Z1485⟩,⟨(R u111 Z2449 111),Z5810,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3204,(R Z6838 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z736,Z4419,(R (R Z7764 u30 30) u46 46),Z736⟩,⟨Z1789,(R Z5328 u90 90),Z1789,Z1789⟩,⟨Z2670,Z6134,Z2670,Z2670⟩,⟨Z3425,Z7073,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R (R Z7133 u30 30) u46 46),(R u1 Z11 1)⟩,⟨(R (R Z780 u14 14) u15 15),Z4532,(R Z7817 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),(R (R Z5375 u90 90) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,Z6226,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z171 68),Z3722,(R Z7357 u30 30),(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨Z2890,(R Z6453 u30 30),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R Z7495 u104 104),(R u1 Z398 1)⟩,⟨Z1363,(R Z5021 u15 15),Z1363,Z1363⟩,⟨(R u124 Z2287 124),Z5725,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3039 121),(R Z6654 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4256 u90 90),(R (R Z7674 u46 46) u104 104),(R Z624 u14 14)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5263 u23 23) u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2506 u104 104),Z5848,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3293,Z6910,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,(R Z7192 u30 30),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4586 u106 106),(R (R Z7851 u46 46) u64 64),(R u65 Z851 65)⟩,⟨(R u53 Z1888 53),(R Z5403 u90 90),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),(R Z6290 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3760,Z7402,(R u65 Z219 65)⟩,⟨(R u86 Z1115 86),(R (R Z4945 u15 15) u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2125 121),Z5571,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z6498,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4084 u15 15) u106 106),(R Z7540 u104 104),(R Z462 u14 14)⟩,⟨Z1387,(R Z5049 u15 15),Z1387,Z1387⟩,⟨(R u78 Z2378 78),Z5752,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3096 124),(R Z6725 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4310 u90 90),(R Z7706 u104 104),(R u78 Z681 78)⟩,⟨Z1680,(R (R Z5283 u23 23) u87 87),Z1680,Z1680⟩,⟨Z2585,Z5982,Z2585,Z2585⟩,⟨Z3337,(R Z6991 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3627,(R Z7247 u64 64),Z88⟩,⟨(R Z938 u23 23),Z4636,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1945 u46 46),Z5462,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),Z6342,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3800,(R Z7433 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R Z4967 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,(R Z5671 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R (R Z6545 u30 30) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z543,(R (R (R Z4192 u23 23) u87 87) u90 90),(R (R Z7591 u30 30) u104 104),Z543⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5210 u23 23) u87 87),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 Z2437 111),(R Z5784 u106 106),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6787 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4375,(R (R Z7744 u30 30) u46 46),(R u78 Z697 78)⟩,⟨Z1741,(R (R Z5303 u23 23) u87 87),Z1741,Z1741⟩,⟨Z2639,(R Z6078 u104 104),Z2639,Z2639⟩,⟨Z3385,Z7037,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3677,(R (R Z7289 u46 46) u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),Z4691,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),(R Z5522 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),(R Z6398 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3840,(R Z7457 u46 46),(R u4 Z346 4)⟩,⟨(R Z1282 u90 90),(R Z5000 u15 15),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2233 111),Z5696,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6584,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4220 u23 23) u87 87),(R Z7643 u30 30),(R u68 Z580 68)⟩,⟨Z1498,(R (R Z5231 u23 23) u87 87),Z1498,Z1498⟩,⟨(R u111 Z2453 111),Z5818,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3208,(R (R Z6847 u30 30) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u111 Z740 111),Z4484,(R Z7775 u64 64),(R u111 Z740 111)⟩,⟨Z1799,(R Z5352 u90 90),Z1799,Z1799⟩,⟨(R Z2690 u60 60),(R Z6146 u104 104),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3443,(R Z7081 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7144 u64 64),(R u1 Z15 1)⟩,⟨(R u78 Z797 78),Z4548,(R (R Z7822 u64 64) u104 104),(R u78 Z797 78)⟩,⟨(R u4 Z1838 4),(R Z5384 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6246,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3729,(R Z7369 u64 64),Z175⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4928 u15 15) u23 23) u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2052,Z5552,Z2052,Z2052⟩,⟨Z2898,Z6458,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z421 65),(R Z3910 u90 90),Z7510,(R u65 Z421 65)⟩,⟨Z1369,(R Z5029 u15 15),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u47 47),Z5730,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 Z3084 124),(R (R Z6670 u64 64) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4276 u90 90) u106 106),(R Z7681 u64 64),(R u78 Z629 78)⟩,⟨(R Z1605 u87 87),(R (R (R Z5268 u23 23) u87 87) u106 106),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u124 Z3301 124),Z6934,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,(R Z7214 u64 64),(R u65 Z32 65)⟩,⟨Z879,Z4596,Z879,Z879⟩,⟨(R u117 Z1905 117),(R Z5414 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6302,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3776,Z7412,(R Z250 u14 14)⟩,⟨(R u86 Z1119 86),(R Z4952 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2140,Z5586,Z2140,Z2140⟩,⟨(R u57 Z2926 57),Z6514,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R Z4092 u15 15),(R Z7562 u46 46),Z493⟩,⟨Z1391,(R (R (R Z5193 u23 23) u87 87) u90 90),Z1391,Z1391⟩,⟨(R u78 Z2390 78),(R Z5763 u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3100 124),(R Z6738 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4336,(R (R Z7719 u46 46) u104 104),(R u78 Z685 78)⟩,⟨(R u65 Z1698 65),(R (R Z5287 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z5998,Z2602,Z2602⟩,⟨Z3352,(R (R Z6997 u30 30) u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,(R (R Z7253 u30 30) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z943 u23 23),Z4652,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1950 u46 46),(R Z5472 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),Z6354,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z322,Z3808,(R Z7440 u46 46),Z322⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4972 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2212 u47 47),Z5680,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z6553 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4200 u23 23) u87 87),(R Z7604 u64 64),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R (R Z5216 u23 23) u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2441 111),Z5794,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6817 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4392,(R (R Z7753 u30 30) u64 64),(R u78 Z701 78)⟩,⟨Z1761,(R (R Z5309 u23 23) u87 87),Z1761,Z1761⟩,⟨Z2658,Z6106,Z2658,Z2658⟩,⟨Z3412,Z7044,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R Z7301 u104 104),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),Z4701,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u111 Z2020 111),Z5528,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2834 117),(R Z6410 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z7467 u64 64),(R u4 Z353 4)⟩,⟨(R Z1309 u30 30),(R Z5005 u15 15),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2243,Z5704,Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R Z6606 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4226 u23 23) u87 87),(R Z7647 u30 30),(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5826,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6859 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 Z744 111),Z4493,(R Z7787 u46 46),(R u111 Z744 111)⟩,⟨Z1808,(R Z5362 u90 90),Z1808,Z1808⟩,⟨(R u124 Z2694 124),(R Z6166 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3469,(R Z7094 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R Z7159 u46 46) u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4564 u106 106),(R Z7832 u64 64),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z5392 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6258,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3735,(R (R Z7384 u46 46) u104 104),(R u1 Z186 1)⟩,⟨(R u86 Z1103 86),(R (R (R Z4932 u15 15) u23 23) u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2083,Z5559,Z2083,Z2083⟩,⟨Z2907,(R Z6478 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4054 u15 15) u23 23) u87 87),Z7520,(R u65 Z428 65)⟩,⟨Z1374,(R Z5035 u15 15),Z1374,Z1374⟩,⟨(R u111 Z2323 111),Z5734,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3088 124),(R Z6686 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4291 u90 90),(R (R Z7691 u30 30) u104 104),(R u78 Z634 78)⟩,⟨(R u32 Z1623 32),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5914 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3314 u96 96),(R Z6945 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R Z7221 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z889 u22 22),Z4608,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u117 Z1913 117),Z5430,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),(R Z6312 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3786,(R Z7422 u64 64),(R u78 Z263 78)⟩,⟨(R u86 Z1123 86),(R Z4957 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2156,Z5659,Z2156,Z2156⟩,⟨(R u121 Z2930 121),(R Z6532 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4104 u15 15),Z7571,(R Z518 u15 15)⟩,⟨(R u32 Z1395 32),(R (R (R (R Z5198 u23 23) u87 87) u90 90) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2429 111),(R Z5768 u106 106),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u124 Z3104 124),(R Z6747 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4350,(R (R Z7729 u46 46) u64 64),(R u78 Z689 78)⟩,⟨Z1712,(R (R Z5292 u23 23) u87 87),Z1712,Z1712⟩,⟨Z2609,(R Z6014 u46 46),Z2609,Z2609⟩,⟨Z3359,(R Z7015 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R Z7271 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z967,Z4670,Z967,Z967⟩,⟨(R Z1971 u104 104),Z5487,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6366,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z332 u87 87),Z3828,(R Z7446 u30 30),(R Z332 u87 87)⟩,⟨(R u57 Z1244 57),(R Z4978 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2221 111),Z5685,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z2946,(R (R Z6565 u30 30) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4210 u23 23) u87 87),(R (R Z7622 u64 64) u104 104),(R u4 Z557 4)⟩,⟨Z1474,(R (R Z5223 u23 23) u87 87),Z1474,Z1474⟩,⟨(R u111 Z2445 111),Z5802,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6824,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z732,Z4413,(R (R (R Z7758 u30 30) u64 64) u104 104),Z732⟩,⟨Z1765,(R Z5320 u90 90),Z1765,Z1765⟩,⟨Z2663,Z6122,Z2663,Z2663⟩,⟨Z3418,(R Z7067 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,Z7330,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),Z4707,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨(R u117 Z2846 117),Z6422,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R Z7474 u104 104),(R u68 Z371 68)⟩,⟨Z1341,(R Z5011 u15 15),Z1341,Z1341⟩,⟨Z2255,(R Z5713 u106 106),Z2255,Z2255⟩,⟨(R u57 Z3015 57),(R Z6626 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,(R (R Z4234 u23 23) u87 87),(R Z7654 u104 104),Z595⟩,⟨(R u32 Z1557 32),(R (R Z5254 u23 23) u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2484 111),Z5833,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R u111 Z3243 111),(R (R Z6873 u64 64) u104 104),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z748,Z4506,(R Z7797 u104 104),Z748⟩,⟨Z1816,(R Z5366 u90 90),Z1816,Z1816⟩,⟨(R u124 Z2700 124),Z6182,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3475,Z7109,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7128 u30 30),(R u1 Z8 1)⟩,⟨Z758,Z4520,(R (R Z7807 u64 64) u104 104),Z758⟩,⟨(R u4 Z1827 4),(R Z5372 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2707 124),(R Z6210 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3713,(R Z7352 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),Z4732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,Z5540,Z2039,Z2039⟩,⟨(R Z2880 u64 64),(R Z6446 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R (R Z7485 u46 46) u64 64),(R u1 Z389 1)⟩,⟨Z1351,(R (R Z5017 u15 15) u106 106),Z1351,Z1351⟩,⟨(R u124 Z2276 124),Z5719,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3036 121),Z6646,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4248 u23 23) u87 87),(R Z7666 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1595,(R (R Z5260 u23 23) u87 87),Z1595,Z1595⟩,⟨Z2493,Z5842,Z2493,Z2493⟩,⟨(R u111 Z3257 111),(R Z6900 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7187 u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4576 u106 106),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R Z5399 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6274,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R Z7397 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1110 86),(R (R Z4941 u15 15) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2102 57),Z5566,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),(R Z6492 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z450,(R Z4068 u15 15),Z7531,Z450⟩,⟨Z1379,(R Z5045 u15 15),Z1379,Z1379⟩,⟨(R u111 Z2336 111),Z5745,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u124 Z3093 124),(R Z6710 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z651,(R Z4305 u90 90),(R Z7701 u46 46),Z651⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5278 u23 23) u87 87),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2576,Z5970,Z2576,Z2576⟩,⟨Z3325,(R Z6976 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,(R Z7237 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z914 u90 90),Z4628,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1925,(R Z5454 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2755 53),(R Z6326 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3795,(R Z7428 u104 104),(R (R Z302 u15 15) u23 23)⟩,⟨(R u86 Z1128 86),(R Z4962 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2189,(R Z5666 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z6538 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z538,(R Z4120 u15 15),(R Z7582 u104 104),Z538⟩,⟨(R Z1418 u60 60),(R (R (R Z5206 u23 23) u87 87) u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2434 111),(R Z5778 u106 106),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6781,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4368,(R (R Z7737 u30 30) u46 46),(R u78 Z694 78)⟩,⟨Z1736,(R (R Z5299 u23 23) u87 87),Z1736,Z1736⟩,⟨Z2623,Z6042,Z2623,Z2623⟩,⟨Z3380,(R Z7030 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3671,(R (R Z7282 u64 64) u104 104),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z4686,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1976 u104 104),Z5505,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2807 53),Z6382,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3835,(R (R Z7452 u30 30) u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R Z4996 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2228 111),Z5691,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2955 57),(R Z6578 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4217 u23 23) u87 87),(R Z7639 u46 46),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z5228 u23 23) u87 87),Z1495,Z1495⟩,⟨(R u111 Z2450 111),Z5813,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3205,(R Z6839 u30 30),Z3205,Z3205⟩⟩,⟨⟨Z737,Z4472,(R (R (R Z7765 u30 30) u46 46) u64 64),Z737⟩,⟨Z1790,(R Z5333 u90 90),Z1790,Z1790⟩,⟨Z2672,Z6136,Z2672,Z2672⟩,⟨Z3427,(R Z7076 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7135 u30 30),(R u1 Z12 1)⟩,⟨(R u78 Z785 78),Z4536,(R Z7818 u104 104),(R u78 Z785 78)⟩,⟨(R u4 Z1834 4),(R (R Z5376 u90 90) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6230 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R (R Z7358 u30 30) u46 46),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2045,(R Z5547 u106 106),Z2045,Z2045⟩,⟨Z2892,(R Z6454 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z404 1),Z3884,Z7501,(R u1 Z404 1)⟩,⟨Z1364,(R Z5024 u15 15),Z1364,Z1364⟩,⟨(R Z2290 u106 106),Z5726,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),(R (R Z6658 u46 46) u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4268 u90 90),(R Z7676 u104 104),(R u78 Z626 78)⟩,⟨(R Z1602 u96 96),(R (R Z5264 u23 23) u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2507,Z5849,Z2507,Z2507⟩,⟨(R u124 Z3295 124),(R Z6916 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,Z7193,(R u65 Z29 65)⟩,⟨Z859,(R Z4587 u106 106),Z859,Z859⟩,⟨(R u53 Z1891 53),(R Z5406 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),(R Z6292 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3762,Z7403,Z225⟩,⟨(R u86 Z1116 86),(R (R Z4948 u15 15) u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2126 121),Z5575,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z6500,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z464,(R Z4088 u15 15),(R Z7545 u64 64),Z464⟩,⟨Z1388,(R Z5052 u15 15),Z1388,Z1388⟩,⟨(R u78 Z2383 78),(R Z5759 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3097 124),(R Z6730 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4311 u90 90),(R Z7708 u46 46),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),(R (R Z5284 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z5986,Z2599,Z2599⟩,⟨Z3339,(R Z6992 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,(R Z7248 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z940 u23 23),Z4644,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1946 u46 46),Z5463,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6346 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z309,Z3801,(R Z7434 u30 30),Z309⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z4968 u15 15),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2204,Z5672,Z2204,Z2204⟩,⟨(R u121 Z2939 121),(R (R Z6546 u30 30) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z544,(R (R Z4194 u23 23) u87 87),(R Z7595 u30 30),Z544⟩,⟨Z1447,(R (R Z5211 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u111 Z2438 111),(R Z5785 u106 106),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4376,(R (R Z7747 u30 30) u64 64),(R u78 Z698 78)⟩,⟨Z1744,(R (R Z5305 u23 23) u87 87),Z1744,Z1744⟩,⟨Z2646,(R Z6086 u46 46),Z2646,Z2646⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3680,(R Z7292 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2001 u47 47),Z5524,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6400 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,Z7459,(R u4 Z347 4)⟩,⟨Z1291,(R Z5001 u15 15),Z1291,Z1291⟩,⟨Z2235,Z5697,Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z6598 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4221 u23 23) u87 87),(R Z7644 u30 30),(R u68 Z581 68)⟩,⟨Z1499,(R (R Z5233 u23 23) u87 87),Z1499,Z1499⟩,⟨Z2454,Z5819,Z2454,Z2454⟩,⟨Z3209,(R Z6850 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u111 Z741 111),Z4488,(R Z7781 u64 64),(R u111 Z741 111)⟩,⟨Z1802,(R Z5356 u90 90),Z1802,Z1802⟩,⟨(R Z2691 u60 60),Z6150,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3445,(R Z7085 u30 30),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R Z7146 u104 104),(R u1 Z16 1)⟩,⟨(R u78 Z799 78),Z4552,Z7825,(R u78 Z799 78)⟩,⟨(R u68 Z1848 68),(R Z5389 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6250,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3730,Z7372,(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4929 u15 15) u23 23) u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2053,Z5553,Z2053,Z2053⟩,⟨Z2900,Z6462,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z422 65),Z3914,(R Z7511 u64 64),(R u65 Z422 65)⟩,⟨Z1370,(R Z5031 u15 15),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u47 47),Z5731,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3085 124),(R (R Z6672 u64 64) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4280 u90 90),(R (R Z7684 u46 46) u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1611 32),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5862,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 Z3302 124),(R Z6936 u30 30),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7215,(R u65 Z33 65)⟩,⟨(R Z885 u22 22),Z4600,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1907 117),(R Z5417 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6306,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3778,(R Z7413 u30 30),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1120 86),(R Z4954 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2145,Z5655,Z2145,Z2145⟩,⟨(R u57 Z2927 57),(R Z6518 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4095 u15 15),(R (R Z7563 u46 46) u64 64),(R Z514 u15 15)⟩,⟨Z1392,(R (R (R Z5194 u23 23) u87 87) u90 90),Z1392,Z1392⟩,⟨(R u78 Z2394 78),(R Z5764 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3101 124),Z6740,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4340,(R (R Z7722 u64 64) u104 104),(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),(R (R Z5288 u23 23) u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z6002,Z2606,Z2606⟩,⟨Z3353,(R (R Z7000 u30 30) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3639,(R (R Z7256 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z958,Z4656,Z958,Z958⟩,⟨Z1955,Z5476,Z1955,Z1955⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6358,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3823,Z7442,(R Z328 u87 87)⟩,⟨Z1235,(R Z4973 u15 15),Z1235,Z1235⟩,⟨(R u111 Z2216 111),Z5681,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2943 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4206 u23 23) u87 87),(R Z7606 u104 104),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),(R (R Z5218 u23 23) u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2442 111),Z5797,(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6818,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4396,(R (R Z7754 u30 30) u104 104),(R u78 Z702 78)⟩,⟨(R Z1762 u106 106),(R (R Z5312 u23 23) u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,Z6110,Z2659,Z2659⟩,⟨Z3413,Z7048,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R Z7306 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),Z4703,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 Z2021 111),Z5530,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2835 117),Z6414,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,(R Z7468 u104 104),(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),(R Z5006 u15 15),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2247,Z5707,Z2247,Z2247⟩,⟨(R u57 Z3012 57),Z6610,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4228 u23 23) u87 87),(R (R Z7648 u30 30) u46 46),(R u68 Z589 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5249 u23 23) u87 87),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5827,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6862 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z745,Z4494,(R Z7790 u64 64),Z745⟩,⟨Z1813,(R (R Z5363 u90 90) u106 106),Z1813,Z1813⟩,⟨Z2696,(R Z6168 u64 64),Z2696,Z2696⟩,⟨Z3470,(R Z7106 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7162 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4567 u106 106),(R (R Z7833 u46 46) u104 104),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),(R Z5395 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6260,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3737,(R (R Z7387 u64 64) u104 104),(R u1 Z187 1)⟩,⟨(R u86 Z1104 86),(R (R (R Z4933 u15 15) u23 23) u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2086 57),Z5560,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2908 u104 104),Z6486,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4055 u15 15) u23 23) u87 87),(R Z7522 u30 30),(R u65 Z430 65)⟩,⟨Z1375,(R Z5036 u15 15),Z1375,Z1375⟩,⟨(R u111 Z2325 111),Z5736,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3089 124),(R Z6688 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4292 u90 90),(R Z7692 u30 30),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5273 u23 23) u87 87) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5935,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,(R Z6958 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R Z7226 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z890 u22 22),Z4616,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u117 Z1914 117),Z5443,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6314,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3787,Z7423,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1124 86),(R Z4958 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2157 u46 46),Z5661,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6533 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z525,(R Z4108 u15 15),Z7573,Z525⟩,⟨Z1396,(R (R (R Z5199 u23 23) u87 87) u90 90),Z1396,Z1396⟩,⟨(R u111 Z2430 111),(R Z5770 u106 106),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3105,Z6752,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z690 78),Z4352,(R Z7733 u30 30),(R u78 Z690 78)⟩,⟨Z1718,(R (R Z5293 u23 23) u87 87),Z1718,Z1718⟩,⟨Z2611,Z6022,Z2611,Z2611⟩,⟨Z3372,(R Z7021 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,(R Z7272 u104 104),(R u4 Z145 4)⟩,⟨(R Z968 u87 87),Z4671,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1972 u104 104),Z5490,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2787 117),Z6368,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z333 u87 87),Z3829,(R (R Z7447 u30 30) u104 104),(R Z333 u87 87)⟩,⟨(R u57 Z1245 57),(R Z4991 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2222 111),Z5686,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2951 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4211 u23 23) u87 87),Z7625,(R u4 Z560 4)⟩,⟨Z1476,(R (R Z5224 u23 23) u87 87),Z1476,Z1476⟩,⟨(R u111 Z2446 111),Z5805,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3196,(R Z6828 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z733,Z4415,(R (R Z7759 u30 30) u46 46),Z733⟩,⟨Z1782,(R Z5321 u90 90),Z1782,Z1782⟩,⟨Z2665,Z6126,Z2665,Z2665⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,Z7332,(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,Z5534,Z2033,Z2033⟩,⟨(R Z2857 u87 87),(R Z6426 u104 104),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R (R Z7475 u46 46) u104 104),(R u68 Z372 68)⟩,⟨Z1344,(R (R Z5012 u15 15) u106 106),Z1344,Z1344⟩,⟨(R Z2266 u60 60),(R Z5715 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6628 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z599,(R (R Z4236 u23 23) u87 87),(R Z7656 u46 46),Z599⟩,⟨(R u32 Z1560 32),(R (R Z5256 u23 23) u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2486 111),Z5834,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u111 Z3245 111),(R Z6877 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u111 Z749 111),Z4508,Z7801,(R u111 Z749 111)⟩,⟨Z1817,(R Z5367 u90 90),Z1817,Z1817⟩,⟨(R u124 Z2703 124),(R Z6193 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3477,(R Z7117 u64 64),Z3477,Z3477⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38319 ok38319)
