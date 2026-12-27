import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 1153035867104346182) (lf 90117)) (node (lf 3288670245) (lf 981896874993221678) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 131949449314382) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 1153049057485979662) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 819754097153851444) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 8043699249423435006004) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 1022408384407977998) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1153040261929697302) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 112159246368844) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8486466144289054965814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 12617277500) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 7674737335355692335136) (lf 3416479) (lf 3416479))) (node (node (lf 103364831690892) (lf 1026943869269082208) (lf 103364831690892) (lf 103364831690892)) (node (lf 13356277955) (lf 9371981919621785370682) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1153040261258608652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 999902483717783608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1153049062452035672) (lf 1597575)) (node (lf 1400875) (lf 1008923970718318638) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 8855473100950141190230) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194343) (lf 999902481301864468) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 1035926879268028468) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 8855401024664405458996) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788998) (lf 1044959918052671508) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783959) (lf 103364428267546) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 1144026464464650316) (lf 1253401) (lf 1253401)) (node (lf 101717107974313) (lf 1026920778652483638) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520556769360) (lf 124809469689944) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178773) (lf 1153018272636338212) (lf 3178773) (lf 3178773))) (node (node (lf 794657) (lf 1144039658738401380) (lf 794657) (lf 794657)) (node (lf 125907840311491) (lf 8855401037858544992332) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 7305604285601620901902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408207) (lf 999917876880801848) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1613957) (lf 100064618266629) (lf 1613957) (lf 1613957)) (node (lf 12685025445) (lf 1035953265466703918) (lf 12685025445) (lf 12685025445)) (node (lf 62127843434573) (lf 9371981937213971415130) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 7305631311597431685142) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 11363464594523139899412) (lf 1026919679140855860) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571222) (lf 1022424878290599968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3113068) (lf 6789140497428692369440) (lf 3113068) (lf 3113068))) (node (node (lf 10805780629) (lf 9060679758) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 963872580610670650) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 1152999579327774732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227943) (lf 8560118003799113007142) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 837768490630152238) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035937878814244998) (lf 1026932873280389196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 96766553096206) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 114361826410556) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384583) (lf 117656804573230) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 8486322028001467220020) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 9371981942711529554020) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 103364159832086) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1008908577555300359) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 1022435873809694758) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358756543) (lf 999900283083882528) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120409073868947) (lf 1008926169741606919) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819316918) (lf 8412697184591615311930) (lf 12819316918) (lf 12819316918)) (node (lf 130307766132933) (lf 7969822179145682452492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 999902483180912688) (lf 3359031) (lf 3359031))) (node (node (lf 88859811084653856798556166) (lf 1026920777309929518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1026940568519524430) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 122058542530574) (lf 2056431) (lf 2056431)) (node (lf 3457381) (lf 972891881472720976) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 140752388145222) (lf 155659)) (node (lf 7046832169) (lf 1080976068271767598) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 8412697199984778100822) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 999887088138846228) (lf 1941709) (lf 1941709))) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 131953274978448) (lf 8855355988668131672116) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973368901) (lf 1022431474152505358) (lf 5973368901) (lf 5973368901)) (node (lf 2023543) (lf 140752387751958) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8412697182392592056374) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1022425980218163268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 999913477223612448) (lf 3178761) (lf 3178761))) (node (node (lf 2214813711) (lf 123153356161029) (lf 2214813711) (lf 2214813711)) (node (lf 14161600707) (lf 963882476215320652) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 140752387670028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 140750240546872) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 117655797940270) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027648652) (lf 1144031961552978006) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454063665) (lf 107762072190996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 98964972961844) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 140750240301082) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893719) (lf 119855827861582) (lf 5972893719) (lf 5972893719)) (node (lf 101717040857240) (lf 1080963974181027894) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401054597152) (lf 1818723) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 103365099356196) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1144040757645852677) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8412697194487219961932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 855771899660337166) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 1044957171689521208) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 98965106622510) (lf 319495) (lf 319495)) (node (lf 15906250893) (lf 1080990361923141678) (lf 15906250893) (lf 15906250893)) (node (lf 53331750412305) (lf 8486529217773582450784) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314353) (lf 91269531746326) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436219409) (lf 1080963975187660854) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 15235022880) (lf 1777753) (lf 1777753)) (node (lf 25502253116) (lf 855775199403229216) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563942553) (lf 1008923973201428566) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 1035930175722340410) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 999880490532110348) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 1153030367398641702) (lf 3359023) (lf 3359023))) (node (node (lf 12148056227) (lf 981883680853491758) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 9371981929517390020684) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 855785093800067086) (lf 909387) (lf 909387)) (node (lf 3440987) (lf 14899707964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 119855827861550) (lf 1384581) (lf 1384581)) (node (lf 11142049619144025096206) (lf 7527109350565335220276) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1080978823225868432) (lf 1080990362460094566) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023669) (lf 122058542596118) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1035930177802911802) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968597014) (lf 8855355989767643299894) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311374549144) (lf 846777891659677752) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106334) (lf 103364830920736) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805797005) (lf 1035947769988956250) (lf 10805797005) (lf 10805797005)) (node (lf 17047216310) (lf 9371927876426256826426) (lf 17047216310) (lf 17047216310)) (node (lf 134705543946405) (lf 1153022669072302092) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522871) (lf 1153029268558086192) (lf 3522871) (lf 3522871))) (node (node (lf 127005875314855) (lf 918836583665713198) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1144034160575987790) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 999907978457432078) (lf 1859755) (lf 1859755)) (node (lf 3457383) (lf 122060287754328) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 14899871824) (lf 548899)) (node (lf 12416524455) (lf 119852807864366) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 9371927891819419615318) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 1153018271562596372) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 981883683739484212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 981883680853704756) (lf 3959873587) (lf 3959873587)) (node (lf 186922882973716) (lf 124809469083662) (lf 186922882973716) (lf 186922882973716)) (node (lf 8121147447) (lf 87971265249306) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 1035940073541779532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 9371927874227233570870) (lf 3825655833) (lf 3825655833)) (node (lf 140202699612375) (lf 124809469542470) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 1153040262600785952) (lf 3293449) (lf 3293449))) (node (node (lf 157232310468622) (lf 1144037459715145824) (lf 157232310468622) (lf 157232310468622)) (node (lf 5167947843) (lf 1035940071326990412) (lf 5167947843) (lf 5167947843)) (node (lf 66527500755045) (lf 855766402102116366) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 1153029269094957112) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 1035947767908483118) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 1008926171352268890) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 17181081620) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9664848006) (lf 837769595174993974) (lf 9664848006) (lf 9664848006)) (node (lf 33538930286643) (lf 9371927873127721943092) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264484952) (lf 1153035864151556122) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3825475609) (lf 125353251864654) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 7896125300132025040954) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 2097379) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359007) (lf 7674728330355460833316) (lf 3359007) (lf 3359007))) (node (node (lf 11208532131) (lf 131949449314309) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 9371927886321861476428) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388457) (lf 999887087736193038) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424597) (lf 12752224316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 102263641554990) (lf 1368199) (lf 1368199)) (node (lf 15906349197) (lf 139646433427502) (lf 15906349197) (lf 15906349197)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445818464107210014896) (lf 96767089967126) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940559) (lf 918836587491065914) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 8043618185729653817398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697710) (lf 855780696961450016) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3959644179) (lf 1035945571099918422) (lf 3959644179) (lf 3959644179)) (node (lf 499771) (lf 8043744288718243676218) (lf 499771) (lf 499771)) (node (lf 1892579) (lf 1153006176397639692) (lf 1892579) (lf 1892579)) (node (lf 3506479) (lf 17181229094) (lf 3506479) (lf 3506479))) (node (node (lf 15369412773) (lf 1080962874132037678) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 981902372551442510) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8560117990604973473806) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 140752388063292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646737) (lf 126452763508782) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013425166) (lf 8264979113515059462196) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 1022395190134030348) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 999907978994302998) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 102262634921989) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 1008906378532208694) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221619183642) (lf 12348842040) (lf 190221619183642) (lf 190221619183642)) (node (lf 9408965512754617893054) (lf 12751994912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684845197) (lf 1080983764853276679) (lf 12684845197) (lf 12684845197)) (node (lf 3825606689) (lf 1008908579166224442) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 7969885229540465754124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 14899609648) (lf 3391803) (lf 3391803))) (node (node (lf 8486322021408760414342) (lf 1008908577555300398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1144037459110920270) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 2097342) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1153049061915164752) (lf 1335429)) (node (lf 15637749925) (lf 131948912164910) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 1008923972329013334) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 999900282278576148) (lf 7449927727) (lf 7449927727))) (node (node (lf 1207006482650996740) (lf 1008905279020367879) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959840787) (lf 1144013269854961716) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1022399588717477908) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 6936768489915630878746) (lf 7986798679) (lf 7986798679))) (node (node (lf 819738705199775878) (lf 1080976069815566412) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 66524279119897) (lf 1008906380142968886) (lf 66524279119897) (lf 66524279119897)) (node (lf 139653010940118) (lf 140752723771472) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260685) (lf 140752387833888) (lf 3260685) (lf 3260685))) (node (node (lf 270361) (lf 125352379449349) (lf 270361) (lf 270361)) (node (lf 6778626117) (lf 8043744298613848326220) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642341) (lf 82472901722126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375437) (lf 114361557975096) (lf 3375437) (lf 3375437)))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 11879669901) (lf 1026943867054456878) (lf 11879669901) (lf 11879669901)) (node (lf 12322920481182758518798) (lf 1026940569861783642) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507191877809) (lf 84672461881366) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 981884783385329718) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1008905280631341108) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1022407286104293408) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419987324829752) (lf 17181130778) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10268893333) (lf 131950321729614) (lf 10268893333) (lf 10268893333)) (node (lf 1414162721943142426) (lf 8486421110491804434490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622460577) (lf 5903597691702104670220) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 1153018272770555942) (lf 3178789) (lf 3178789))) (node (node (lf 8338730055520019054755) (lf 139646433427461) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1008918474770874444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 91268994875406) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408215) (lf 107764756545596) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598033) (lf 8926117934) (lf 598033) (lf 598033)) (node (lf 1062952877965000844) (lf 7896026217641687826484) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 123709085556937) (lf 9372026976508780085344) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818463007429755056) (lf 855785094336938006) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14027071633) (lf 963872583899070522) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 8855274924974350483510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 1022435873675477028) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953183) (lf 6936804522011184791584) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14698111123) (lf 1144031962022789206) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 8855401027962940342330) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 7674593209172499939340) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277107) (lf 7674674293757002055728) (lf 3277107) (lf 3277107))) (node (node (lf 30239724199971) (lf 918834384642424878) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 1080981565829988430) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 999902480899211278) (lf 2056429) (lf 2056429)) (node (lf 3490145) (lf 140750643249220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7379454317793767374980) (lf 8926461998) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719377) (lf 837768494790950964) (lf 3288719377) (lf 3288719377)) (node (lf 679955) (lf 675618016075104270) (lf 679955) (lf 679955)) (node (lf 2056419) (lf 999913476552523798) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1144014369366589494) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1044959920468590648) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304291786976) (lf 7305793446681575456800) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12684796045) (lf 119854821228551) (lf 12684796045) (lf 12684796045)) (node (lf 175925618933792) (lf 1026922977675739194) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563847118798918) (lf 114358605185036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 855787295641927736) (lf 3522875) (lf 3522875))) (node (node (lf 2751782949) (lf 102262634922030) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1144039658134208590) (lf 6107537483) (lf 6107537483)) (node (lf 893029) (lf 14899331086) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 14899773508) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 1153040265150922822) (lf 155653)) (node (lf 3825541157) (lf 1008918473160097838) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1144046255204073550) (lf 13758980291) (lf 13758980291)) (node (lf 1974509) (lf 82473304375316) (lf 1974509) (lf 1974509))) (node (node (lf 10403029131) (lf 819754097288069172) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 8265060178308352278580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 1022413881966198798) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 14899396630) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 963882479503720524) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8855401025763917086774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 15235252284) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 999907979665391648) (lf 3514795) (lf 3514795))) (node (node (lf 103364428988556) (lf 1026943867054456839) (lf 103364428988556) (lf 103364428988556)) (node (lf 13624713411) (lf 1080966173204283450) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 14899314700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 1153024871048380472) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3219847) (lf 2097374) (lf 1204363)) (node (lf 3154468899) (lf 1026938369496236078) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 1035945570093285462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 12751896596) (lf 17114734831) (lf 17114734831))) (node (node (lf 1679501) (lf 1035926879402246196) (lf 1679501) (lf 1679501)) (node (lf 12148170899) (lf 963869284357554228) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788950) (lf 1022405086409916438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783927) (lf 1153024869035114522) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 9371972910223507357750) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556769312) (lf 1044959922616074328) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195157) (lf 101166076067876) (lf 3195157) (lf 3195157))) (node (node (lf 15100813465) (lf 1080990363466727526) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 963882478497087564) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 84671925010446) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457359) (lf 1153040264211398712) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 126452897726469) (lf 1105927) (lf 1105927)) (node (lf 11879620749) (lf 1080989262411497518) (lf 11879620749) (lf 11879620749)) (node (lf 44535523155985) (lf 1080983765390327898) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347121) (lf 87970996813846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957261) (lf 1080963973643681797) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 8855473082258443518004) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1022425977802244128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502253116) (lf 8560027928508030550048) (lf 25502253116) (lf 25502253116))) (node (node (lf 12416393365) (lf 139646903238734) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 981886979388588090) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 5903624713299868942348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260711) (lf 1153022670817132582) (lf 3260711) (lf 3260711))) (node (node (lf 11342749859) (lf 918833285130780718) (lf 11342749859) (lf 11342749859)) (node (lf 8486466154191170060422) (lf 9371972922318135263308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 999895883829346318) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 118759872987196) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646727) (lf 119852807602181) (lf 1646727) (lf 1646727)) (node (lf 61026184060967) (lf 8855256909476329340980) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353681) (lf 1080989262948466788) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 999902481436082198) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 1008908580172857402) (lf 3422724115) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 8043699250522946633782) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 123159866687688) (lf 15235072038) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310388927) (lf 8560118000500578123808) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073868939) (lf 1008926172358901850) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796044470) (lf 8486484160886587736122) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644037) (lf 101164465455116) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408183) (lf 1153024870511509552) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120682653817520134) (lf 1035927976698888238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1035947767908483150) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 140750240202766) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 13960200272) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 1153049061244076102) (lf 548875)) (node (lf 7046897705) (lf 112158239719470) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 8486484176279750525014) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1153009475469443092) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 98964972617780) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 918833288083767348) (lf 1466419) (lf 1466419)) (node (lf 5973368853) (lf 1022435872199081998) (lf 5973368853) (lf 5973368853)) (node (lf 8523817079) (lf 1153049058022850582) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838675991) (lf 1026932874287022156) (lf 5838675991) (lf 5838675991)) (node (lf 3825655861) (lf 8486484158687564480566) (lf 3825655861) (lf 3825655861)) (node (lf 123710025195735) (lf 15235317828) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 1153035864554209312) (lf 3211529) (lf 3211529))) (node (node (lf 2214780943) (lf 123154228772960) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 981896874993238092) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 81373390077966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1144031961552699438) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 8412724223781565628506) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 999907978860085268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 98965107179572) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 8486484157588052852788) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1022435872735952918) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440295513) (lf 107762474844186) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214797333) (lf 123151745400837) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 9372026953419035902006) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025179345) (lf 1859806) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 999902482375606308) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 8486484170782192386124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 7305631307199385174030) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342673) (lf 140752388030520) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 100064484048942) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 1144040757645852718) (lf 12684927117) (lf 12684927117)) (node (lf 62127843418185) (lf 8855464099248444571744) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789224625) (lf 8560036930209727168534) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956877) (lf 100063611633669) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 1144013269855305780) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 16845635616) (lf 6510288983) (lf 6510288983)) (node (lf 25502253116) (lf 91270202834976) (lf 25502253116) (lf 25502253116))) (node (node (lf 14564139161) (lf 1008923973335646294) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 1080966172667134010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 82472767504396) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 1153035864956862502) (lf 3408175) (lf 3408175))) (node (node (lf 15369281699) (lf 1008905279020367918) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 1080976068808933452) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7231952417295469838350) (lf 909355) (lf 909355)) (node (lf 3473755) (lf 127555966140476) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 123154362794030) (lf 1646725) (lf 1646725)) (node (lf 11142328842871013457958) (lf 837768491972378676) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1080987069898653840) (lf 9372026979807314968678) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056437) (lf 140750240268310) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 918834387595395126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008925627905540248) (lf 1022420481854636088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099734106302) (lf 999902482107170848) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894363) (lf 1035947770123173978) (lf 12684894363) (lf 12684894363)) (node (lf 4094107697) (lf 8412724206189379584058) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229124) (lf 12751831052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277113) (lf 1153030368069730352) (lf 3277113) (lf 3277113))) (node (node (lf 127005875298467) (lf 102259816349742) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 1026943867054456910) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1153030365788028942) (lf 2056395) (lf 2056395)) (node (lf 3506535) (lf 140751985426520) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 123151745400878) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 8412724221582542372950) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584210991) (lf 6936804515414115024916) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 981883683873701940) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1008905279020580916) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257321074708) (lf 1044959917650018318) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8523800679) (lf 999887088541499418) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 1080976068271767557) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 8412724203990356328502) (lf 8120639543) (lf 8120639543)) (node (lf 123160269373654) (lf 1044959921408114758) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326217) (lf 14899478560) (lf 3326217) (lf 3326217))) (node (node (lf 157232310435854) (lf 1035953265466703877) (lf 157232310435854) (lf 157232310435854)) (node (lf 6778560579) (lf 1080976068271784012) (lf 6778560579) (lf 6778560579)) (node (lf 66528037642343) (lf 7231799294908138962958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 999907981276004408) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 1080983764853276718) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 9371954915616207143002) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074417) (lf 1153049057888632852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597698182) (lf 918834388467810358) (lf 9597698182) (lf 9597698182)) (node (lf 31339638579221) (lf 8412724202890844700724) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631495) (lf 140752723296278) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264484920) (lf 118757591285786) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 5972959257) (lf 125353386082382) (lf 5972959257) (lf 5972959257)) (node (lf 1414163272303001642) (lf 8043699252721969889338) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123710025113761) (lf 2097403) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408159) (lf 999907979933827108) (lf 3408159) (lf 3408159))) (node (node (lf 11476967587) (lf 131950321795184) (lf 11476967587) (lf 11476967587)) (node (lf 47834057990211) (lf 8412724216084984234060) (lf 47834057990211) (lf 47834057990211)) (node (lf 1080992019110461640) (lf 1153009475066789902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473749) (lf 122058542907452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 112159112134702) (lf 1630343) (lf 1630343)) (node (lf 846773498378748044) (lf 6863008549512073887796) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 101553901283135817486237712) (lf 1035951067651424352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 999895884366217238) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715085) (lf 102263507501114) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 8264979114614571089974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 140752723378208) (lf 6510288969) (lf 6510288969)) (node (lf 25636626550) (lf 96767761055776) (lf 25636626550) (lf 25636626550))) (node (node (lf 3959644171) (lf 1080981567373705302) (lf 3959644171) (lf 3959644171)) (node (lf 4094124085) (lf 8265105217603160948794) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 7674566187574735667212) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 140752387883046) (lf 3244337) (lf 3244337))) (node (node (lf 8412526037914533249156) (lf 98964099989550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1008923970718318670) (lf 5436416069) (lf 5436416069)) (node (lf 13355938164704931299370) (lf 1153022669206519822) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375457) (lf 1153049060572987452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384601) (lf 126452897726510) (lf 1384601) (lf 1384601)) (node (lf 11142328842320922066958) (lf 8412553066105004310580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 712787) (lf 1022413881831981068) (lf 712787) (lf 712787)) (node (lf 2023651) (lf 1153030366324899862) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 102263507845178) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 1026920777310126134) (lf 135802505339063) (lf 135802505339063)) (node (lf 190221619118106) (lf 15235219512) (lf 190221619118106) (lf 190221619118106)) (node (lf 141304358904033) (lf 122058542678048) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10805747853) (lf 1080983766396960858) (lf 10805747853) (lf 10805747853)) (node (lf 175925887434800) (lf 9371954898024021098554) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003074083391570215076) (lf 999907978323214348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 17181311024) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981128999046) (lf 1026922976333217838) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 1035953265466703950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 118756785979406) (lf 7584194661) (lf 7584194661)) (node (lf 3391851) (lf 17181687998) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 14899937368) (lf 1138823)) (node (lf 12416589993) (lf 8053702702) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 9371954913417183887446) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 8560117993903508357140) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155211) (lf 1008905281637974068) (lf 1155211) (lf 1155211)) (node (lf 92484965266054652776169490) (lf 8043744285419708792884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106587159) (lf 1022407285298987028) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 1153018271965249562) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 112158239719429) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639529) (lf 9371954895824997842998) (lf 8120639529) (lf 8120639529)) (node (lf 139652943790294) (lf 14496325720) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293453) (lf 1153049058693939232) (lf 3293453) (lf 3293453))) (node (node (lf 6509830169) (lf 125353252028516) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 999881590177972238) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440973) (lf 999913478834225208) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 12684976293) (lf 1080987063388209198) (lf 12684976293) (lf 12684976293)) (node (lf 12322920480632667160590) (lf 9371972930014716657754) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419347177) (lf 999883789738131478) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473615) (lf 1008906381149601846) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 9371954894725486215220) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 1022408385615937568) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 140752387784730) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 131950455947342) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 8855355991966666555450) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345441441) (lf 7674485122781442850828) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 6936804525309719674918) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 139646903238776) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371954907919625748556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 1153012773601722382) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424599) (lf 1153029269363392572) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014184452) (lf 5234868231) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877562298508) (lf 8043600170231632674868) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 132505178579145) (lf 1144037459111116896) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 999900282412793878) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 981886982274367546) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 837769594302578742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901657) (lf 15235055652) (lf 8120901657) (lf 8120901657)) (node (lf 141304358953151) (lf 855785095008026656) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 963872582892437562) (lf 1548475) (lf 1548475)) (node (lf 13134568226422340206660) (lf 7969786150348663422988) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309875) (lf 999900284157624368) (lf 3309875) (lf 3309875))) (node (node (lf 56628003266595) (lf 100060793061422) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 117655797940302) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1153024868229808142) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 13289111622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 9060679726) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 9371783757939645825076) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 1022399588314824718) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1153035863883120662) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1144016568389681159) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8043744286519220420662) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 140749837197368) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304291786976) (lf 7674728328156437577760) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 846764701211852940) (lf 119855828107354) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 999913475881435148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 1144016568389681198) (lf 3288670247) (lf 3288670247)) (node (lf 5302214723) (lf 1080990361923141710) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 17181032462) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 17181474884) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 14899789894) (lf 548869)) (node (lf 7046766629) (lf 1026932871938015278) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 139646433427534) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 84672327663636) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 837768495663366196) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 8412634130898297126964) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1022418280012775438) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 17181098006) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 1008918475643289676) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 963870383869182006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 140750105632828) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 8560181050895361425440) (lf 3547567) (lf 3547567))) (node (node (lf 103364831641740) (lf 1026943869403299936) (lf 103364831641740) (lf 103364831641740)) (node (lf 14161584323) (lf 9372026955618059157562) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 127552744914956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 972881985465417784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3375485) (lf 17181769832) (lf 1335435)) (node (lf 3959808043) (lf 1035945568885194798) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 1080981566367072342) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 122058542579732) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301739535) (lf 1080962875541815348) (lf 5301739535) (lf 5301739535)) (node (lf 12550856883) (lf 9371909858729212428340) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 1022408384944848918) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 12751945754) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 117656804573262) (lf 2214797335) (lf 2214797335)) (node (lf 833265998702641304) (lf 8855473083357955145782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556703776) (lf 140751984681048) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277077) (lf 8560118002699601379364) (lf 3277077) (lf 3277077))) (node (node (lf 15100813457) (lf 126452763656294) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 9371909871923351961676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 999883789201260558) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 14899675192) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 9060679685) (lf 122887) (lf 122887)) (node (lf 12685025421) (lf 125352379449390) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412361) (lf 9372026973210245202010) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 999887088273063958) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 1080963975053443126) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 1035926878395613236) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1022431475360464928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3113020) (lf 1153011675298037792) (lf 3113020) (lf 3113020))) (node (node (lf 14563877013) (lf 139647037456462) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1008908577555464250) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309863) (lf 103365233573926) (lf 3309863) (lf 3309863))) (node (node (lf 99517145063587) (lf 98961281417262) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575462789254) (lf 8855473095452583051340) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971)) (node (lf 3359067) (lf 999917877149237308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 119855693643822) (lf 1187973) (lf 1187973)) (node (lf 25841409253391) (lf 819754096281436212) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080987069898653896) (lf 9372026978707803340900) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 679987) (lf 1153024868766679062) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 1026922978548154426) (lf 3422773267) (lf 3422773267)) (node (lf 11437512781245968695334) (lf 8265060179407863906358) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1008925627905540248) (lf 1044959919260631078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310257855) (lf 1153022670414479392) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981886983751221386) (lf 1026940570734198874) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796044470) (lf 8855419042361449857082) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 999900281741705228) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424567) (lf 972881984928546864) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553286) (lf 1080963973643681838) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 1080983764853276750) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 107761669537806) (lf 1958059) (lf 1958059)) (node (lf 3408231) (lf 140751448555600) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 8560262142076933308496) (lf 286739)) (node (lf 11342766245) (lf 1144026463994478638) (lf 11342766245) (lf 11342766245)) (node (lf 981896882577490058) (lf 8855419057754612645974) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211047) (lf 90169885884436) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 98965106835508) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 9371864822732938641460) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 15234875406) (lf 5973254165) (lf 5973254165)) (node (lf 8121147495) (lf 855771900465643546) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 1035940071326973957) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 8855419040162426601526) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202833862875) (lf 1022435875957178438) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 118757993938976) (lf 3227913) (lf 3227913))) (node (node (lf 1812127759) (lf 123154362990688) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 1008918473160114252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 999880490666328078) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 107764488110136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 1532075) (lf 1008926169741606958) (lf 1532075) (lf 1532075)) (node (lf 44535523139599) (lf 8486511200076538052698) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992432) (lf 999913476418306068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174434898054) (lf 1144013270325116980) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824083) (lf 8855419039062914973748) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 15234940950) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528440295481) (lf 1153030366593335322) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410069) (lf 123154228576334) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 1144014369366933558) (lf 101717040758936) (lf 101717040758936)) (node (lf 141302345490649) (lf 15571116136) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 972881984123240484) (lf 3326231) (lf 3326231))) (node (node (lf 3422855203) (lf 1144040757645852679) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878649892996) (lf 8855419052257054507084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 7674566188674247294990) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 1153049060304551992) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 100064618266670) (lf 1171591) (lf 1171591)) (node (lf 15906349221) (lf 131949449314350) (lf 15906349221) (lf 15906349221)) (node (lf 62128917192781) (lf 1026943868396666976) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 1153012774138593302) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715087) (lf 100064484589622) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 7527109351664846848054) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 124809469231136) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 8560036935707285307424) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 1026938371710943318) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 102262635085882) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 999881590043754508) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 1153040263003439142) (lf 3440943) (lf 3440943))) (node (node (lf 12148088997) (lf 1026919677798285358) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 9372026965513663807564) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 101164599672846) (lf 811083) (lf 811083)) (node (lf 3490139) (lf 17181409340) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 125353251864622) (lf 1253521) (lf 1253521)) (node (lf 91277957880799342247591950) (lf 7896044232040197341236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1080987069898621072) (lf 1144040757646000230) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007267) (lf 107762206408726) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 9371864823832450269238) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866572952) (lf 104465953480760) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445881521099733975230) (lf 1153024869437767712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403094669) (lf 1080983764853276677) (lf 10403094669) (lf 10403094669)) (node (lf 4094107681) (lf 8486511182484352008250) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229092) (lf 107761535320076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309881) (lf 1153035865627951152) (lf 3309881) (lf 3309881))) (node (node (lf 819747502366670982) (lf 963872580610506798) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564335817) (lf 1080987063388209230) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 114358739402766) (lf 1663147) (lf 1663147)) (node (lf 3539303) (lf 1818814) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 17181573200) (lf 1138821)) (node (lf 11879653541) (lf 125351037091886) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 8486511197877514797142) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 7231952420594004721684) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206973497100812292) (lf 1008905279020367877) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691405331) (lf 1080962874132250676) (lf 3691405331) (lf 3691405331)) (node (lf 186922480205844) (lf 140747018625038) (lf 186922480205844) (lf 186922480205844)) (node (lf 8523800663) (lf 1153009475872096282) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782161559) (lf 1080976069681348684) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 8486511180285328752694) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 140750776721478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 17181179936) (lf 3195149) (lf 3195149))) (node (node (lf 157231907782670) (lf 1035953267681312868) (lf 157231907782670) (lf 157231907782670)) (node (lf 5167980613) (lf 112158239735884) (lf 5167980613) (lf 5167980613)) (node (lf 62129454243913) (lf 7305586271203111387150) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293511) (lf 1153030368606601272) (lf 3293511) (lf 3293511)))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 11879669925) (lf 119854821228590) (lf 11879669925) (lf 11879669925)) (node (lf 100949364581849158054887438) (lf 8486529214475047567450) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363537) (lf 855768601662275606) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187857) (lf 100064618463286) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 8486511179185817124916) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 15234973722) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264353848) (lf 1153040262198132762) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5973155865) (lf 126450682937349) (lf 5973155865) (lf 5973155865)) (node (lf 1414163272303001626) (lf 8265060181606887161914) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 141302345490593) (lf 17181728990) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490079) (lf 999917875538624548) (lf 3490079) (lf 3490079))) (node (node (lf 12013838499) (lf 131950456012912) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 8486511192379956658252) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461608) (lf 7674584203072756809742) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490133) (lf 1044939579771912252) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204817) (lf 112159246352430) (lf 204817) (lf 204817)) (node (lf 1062952877965000868) (lf 7527091336166825705524) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 101553901350691461298454544) (lf 9371981940512506298464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107209818288) (lf 1153018271696814102) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456909) (lf 102263641718842) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 8412553067204515938358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 1022408385884373028) (lf 8120967257) (lf 8120967257)) (node (lf 25636626542) (lf 999895885037305888) (lf 25636626542) (lf 25636626542))) (node (node (lf 6107389979) (lf 117655797940229) (lf 6107389979) (lf 6107389979)) (node (lf 499765) (lf 8412679170193105797178) (lf 499765) (lf 499765)) (node (lf 1859747) (lf 999887087601975308) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 1153049059096592422) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 1144013269854748718) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1026938369496236110) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 855787292823355406) (lf 1958125) (lf 1958125)) (node (lf 3408225) (lf 13154893892) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646745) (lf 131950321729582) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 8486340042399976734772) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 1022431474018287628) (lf 745555) (lf 745555)) (node (lf 2023635) (lf 7969930271034297679894) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 102263642062906) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1080963973643878454) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 16845832248) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17249059056) (lf 1044939577892864032) (lf 17249059056) (lf 17249059056))) (node (node (lf 12684894357) (lf 119854821228549) (lf 12684894357) (lf 12684894357)) (node (lf 175925887434784) (lf 8486529196882861523002) (lf 175925887434784) (lf 175925887434784)) (node (lf 1892455) (lf 1153030365653811212) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 140752387964976) (lf 3473723) (lf 3473723))) (node (node (lf 1035927981061849222) (lf 1035930175722176558) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1080989262411497550) (lf 1663051) (lf 1663051)) (node (lf 925805) (lf 999917874062229518) (lf 925805) (lf 925805)) (node (lf 3441003) (lf 140753059168360) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 17181638744) (lf 1204359)) (node (lf 15637815465) (lf 139646433083438) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 8486529212276024311894) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1153022669609173012) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472331) (lf 1026919680013271092) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1022425976996937748) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 999900282681229338) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198214) (lf 112159112495180) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8120639513) (lf 8486529194683838267446) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 15235481688) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 6789149506826970382372) (lf 3211535) (lf 3211535))) (node (node (lf 270353) (lf 125353386246244) (lf 270353) (lf 270353)) (node (lf 112713432342723) (lf 8412679180088710447180) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 1153003977508569102) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 1153035866164822072) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 11476967565) (lf 123153356161070) (lf 11476967565) (lf 11476967565)) (node (lf 1712209) (lf 8855473103149164445786) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1153006177068728342) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 1026920779524898870) (lf 5435957263) (lf 5435957263)) (node (lf 11363464596172608782372) (lf 8486529193584326639668) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798002144061571270) (lf 1022413883174158368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 1153049058291286042) (lf 2056411) (lf 2056411))) (node (node (lf 12416393367) (lf 8053702661) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 918836586618650682) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345375905) (lf 78074720927756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 7231952430489609371686) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 139647037456504) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 8486529206778466173004) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992018976014504) (lf 6936768483318561112078) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473751) (lf 108864268189756) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187975) (lf 9060335662) (lf 1187975) (lf 1187975)) (node (lf 1062952877964951692) (lf 8264961099116549947444) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 132506252353741) (lf 8855473108646722584676) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 1153022669743390742) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 981886982408585274) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1022418281623388198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358887647) (lf 7231952427191074488352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14698111115) (lf 1008926169741606917) (lf 14698111115) (lf 14698111115)) (node (lf 1548469) (lf 9371909862027747311674) (lf 1548469) (lf 1548469)) (node (lf 13134568226422340206628) (lf 1153018271025725452) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424565) (lf 1153022671488221232) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 963870381587218478) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1144031961552699470) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 972881982646845454) (lf 1941675) (lf 1941675)) (node (lf 3391845) (lf 122059079794758) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1812045835) (lf 139646903238702) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 918833285265195060) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 1022405085873045518) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 118757322850326) (lf 1859795) (lf 1859795))) (node (node (lf 3556974613) (lf 1144016568994218042) (lf 3556974613) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 140752723574840) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248944352) (lf 107762877497376) (lf 17248944352) (lf 17248944352))) (node (node (lf 87971266199692) (lf 1144034161046044762) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 8855473085556978401338) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 8560226075896518934540) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375425) (lf 7969840217733447778360) (lf 3375425) (lf 3375425))) (node (node (lf 3825541159) (lf 112155421147182) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 126451891093582) (lf 6107553867) (lf 6107553867)) (node (lf 893005) (lf 1044957168870948878) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 140752388128836) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 17181491270) (lf 90119)) (node (lf 3825606697) (lf 1035940071326973998) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 8265123247394833252438) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 87970862596116) (lf 1941733) (lf 1941733))) (node (node (lf 10403045515) (lf 837768495797583924) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 8486421107193269551156) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 1022425976594284558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443539636) (lf 1044957169407819798) (lf 16443539636) (lf 16443539636))) (node (node (lf 810731505810817156) (lf 1008918475777507404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 17181925566) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 1153030366995988512) (lf 3383707) (lf 3383707))) (node (node (lf 2214813719) (lf 1035951068658057312) (lf 2214813719) (lf 2214813719)) (node (lf 13624729795) (lf 1144016568390189114) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 17181016076) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 12752191544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3391869) (lf 140753059430504) (lf 1597579)) (node (lf 3154468875) (lf 1080981565829988398) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 9372026971011221946454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 7674728321559367811092) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 98964099989509) (lf 3154239499) (lf 3154239499)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 1022418280549646358) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 122058542628890) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410071) (lf 119855693643854) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857256) (lf 1035927977907241014) (lf 101717040857256) (lf 101717040857256)) (node (lf 1585320401054597152) (lf 140752723837016) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 1153022670682914852) (lf 3293461) (lf 3293461))) (node (node (lf 123156108083344) (lf 126452897874022) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1153006176531857422) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211601) (lf 17181376568) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 98964972404782) (lf 188423) (lf 188423)) (node (lf 15906349233) (lf 1144039658134208558) (lf 15906349233) (lf 15906349233)) (node (lf 62128917192783) (lf 1144034160576233562) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 1153009475603660822) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5436088337) (lf 1080963973643681799) (lf 5436088337) (lf 5436088337)) (node (lf 134702859493557) (lf 1080962874669400116) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 6789149504627947126816) (lf 25502253116) (lf 25502253116))) (node (node (lf 12416458905) (lf 981902375571374166) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 1026922976333381690) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214162190496) (lf 7231790286609372577804) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326247) (lf 12752044070) (lf 3326247) (lf 3326247))) (node (node (lf 125905424130211) (lf 963869282075574318) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 1035940072535146572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909411) (lf 6936804512115580141582) (lf 909411) (lf 909411)) (node (lf 3391835) (lf 1153040264479834172) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 119852807602183) (lf 1253509) (lf 1253509)) (node (lf 61026049777679) (lf 9371765743541136310324) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229187940496) (lf 1144039658134372452) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1666396739890462770) (lf 12751912982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 1026922978682372154) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 8412634131997808754742) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123159866687640) (lf 15235153968) (lf 123159866687640) (lf 123159866687640)) (node (lf 140203773386943) (lf 855787294031314976) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805797013) (lf 1026940570868416602) (lf 10805797013) (lf 10805797013)) (node (lf 17047216314) (lf 981886981401952314) (lf 17047216314) (lf 17047216314)) (node (lf 128108474179749) (lf 8560117989505461846028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473719) (lf 12752126000) (lf 3473719) (lf 3473719))) (node (node (lf 100616656707747) (lf 100063611633710) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027399365) (lf 119854821228622) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 108861181181966) (lf 1859787) (lf 1859787)) (node (lf 3424615) (lf 14497071192) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 1153040265822011472) (lf 548883)) (node (lf 11879653543) (lf 117653516173358) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 981902374564741206) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 7674638249566820237332) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 963869285229969460) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 963869282075787316) (lf 3959857203) (lf 3959857203)) (node (lf 186922882973764) (lf 16845488142) (lf 186922882973764) (lf 186922882973764)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1035940073407561804) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 981884782378696758) (lf 3825655849) (lf 3825655849)) (node (lf 140202833862871) (lf 15235334214) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 999917875270189088) (lf 3260681) (lf 3260681))) (node (node (lf 157232310468630) (lf 1144037459580928096) (lf 157232310468630) (lf 157232310468630)) (node (lf 1613893) (lf 1026932871938031692) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 6124994650483552600078) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400971) (lf 1026940568519524398) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 8855446081551400173658) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 1153035863748902932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79174434898054) (lf 1144013270459334708) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 981883682867068980) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 124809469149206) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 114359544709146) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 123154362794062) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 918836583800078394) (lf 101716906541208) (lf 101716906541208)) (node (lf 123710025179297) (lf 16846225512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 12752027684) (lf 3408153) (lf 3408153))) (node (node (lf 3422871587) (lf 1144040758250029158) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 981896877006602316) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 87970459942926) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 972881985733853244) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 102263507337262) (lf 1237127) (lf 1237127)) (node (lf 15906152589) (lf 1144046255204073518) (lf 15906152589) (lf 15906152589)) (node (lf 62127843418129) (lf 9371972933313251541088) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014928) (lf 6936768487716607623190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456911) (lf 100064618807350) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 7896044233139708969014) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 138003608764448) (lf 5973401625) (lf 5973401625)) (node (lf 210015244697710) (lf 1153012774809681952) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1144016568389845050) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 84671790792716) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 14899527718) (lf 3457327) (lf 3457327))) (node (node (lf 15369314469) (lf 1035926877187244078) (lf 15369314469) (lf 15369314469)) (node (lf 5973286983) (lf 1144026463994839116) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 999900281875922958) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 1044957171957956668) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384593) (lf 125353386082350) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013457934) (lf 8043618184630142189620) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8855446076609772716176) (lf 1144046255204139120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007251) (lf 7969885235038023893014) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1080966174210916410) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 963870381587415094) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221619183690) (lf 1022435875017654328) (lf 190221619183690) (lf 190221619183690)) (node (lf 9445881521099197104318) (lf 972881983854805024) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684845205) (lf 1080983766262743130) (lf 12684845205) (lf 12684845205)) (node (lf 4094042145) (lf 8855446063959214129210) (lf 4094042145) (lf 4094042145)) (node (lf 8707908163813707907236) (lf 7674737324360576057356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359035) (lf 1153040263674527792) (lf 3359035) (lf 3359035))) (node (node (lf 1035920284480454790) (lf 981886979388424238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 123153356161102) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 999913476015652878) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309929) (lf 15570813032) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 140752388227152) (lf 1204357)) (node (lf 12416524453) (lf 126450682937390) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 8855446079352376918102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 101165002326036) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 1008905281503756340) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 98964100202548) (lf 3959840803) (lf 3959840803)) (node (lf 186922882859028) (lf 140752723230734) (lf 186922882859028) (lf 186922882859028)) (node (lf 8523800631) (lf 1153012774407028762) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 1080976068271767559) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 8855446061760190873654) (lf 8120639541) (lf 8120639541)) (node (lf 139653010940122) (lf 15235416144) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244301) (lf 1044957170078908448) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1080989263955099748) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 1144026463994495052) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755017) (lf 7969669057857863204878) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 7969930289725995352120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 12685025451) (lf 1144034160575987758) (lf 12685025451) (lf 12685025451)) (node (lf 12322920481182758551566) (lf 8855464095949909688410) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363505) (lf 7305604289999667413014) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1140973581) (lf 963870384875814966) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 8855446060660679245876) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068487) (lf 140752723329050) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543862660726840) (lf 14899429402) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 84628054252200188107210772) (lf 126452897726542) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1414163272302936090) (lf 8412634134196832010298) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 141302345441489) (lf 140753059471464) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522847) (lf 1153040262869221412) (lf 3522847) (lf 3522847))) (node (node (lf 11476983971) (lf 1144046255673950320) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8855446073854818779212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855486620552901755048) (lf 7305658328797149446158) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 140750240579644) (lf 3359063) (lf 3359063)))) (node (node (node (lf 335889) (lf 5234868229) (lf 335889) (lf 335889)) (node (lf 1062946280492531852) (lf 819754093462863924) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 101553901350691461164236816) (lf 1080987063925211232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464106941382832) (lf 6936804516513626652694) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879587985) (lf 963872583764852794) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 8486340043499488362550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 1022425978070679588) (lf 6510288921) (lf 6510288921)) (node (lf 210015244697710) (lf 1153018272367902752) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12550627475) (lf 117656804851798) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 8486466146488078221370) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 1153009474932572172) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 855785096081768496) (lf 3162419) (lf 3162419))) (node (node (lf 56628003282983) (lf 837769590141796398) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 1035945568885194830) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 103363622961166) (lf 1941731) (lf 1941731)) (node (lf 3440993) (lf 122058945577028) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646761) (lf 131950455947310) (lf 1646761) (lf 1646761)) (node (lf 3288719401) (lf 8855274923874838855732) (lf 3288719401) (lf 3288719401)) (node (lf 680003) (lf 15234859020) (lf 680003) (lf 680003)) (node (lf 2023603) (lf 114359276273686) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1144016568389681157) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 100063611830326) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 122058139525176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17249059040) (lf 140750240350240) (lf 17249059040) (lf 17249059040))) (node (node (lf 12684894349) (lf 119855693889626) (lf 12684894349) (lf 12684894349)) (node (lf 175925887369248) (lf 8855464078357723643962) (lf 175925887369248) (lf 175925887369248)) (node (lf 57731273252903) (lf 7969930265536739541004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1153049059767681072) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 1080966172666970158) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 125352379449422) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637)) (node (lf 3457387) (lf 1153035866970128452) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 140752388292696) (lf 1335431)) (node (lf 15637881001) (lf 981902372551442478) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027697860) (lf 1026938370838528086) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 103364025614356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187981) (lf 1035926877187244037) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 15234924564) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 1153022670011826202) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870385950048390) (lf 112158239719431) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94300641405253634983526424) (lf 8855464076158700388406) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287299617) (lf 16846094424) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303))) (node (node (lf 6509830161) (lf 1144039658604183652) (lf 6509830161) (lf 6509830161)) (node (lf 125907571876035) (lf 8486466156383682871372) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738601) (lf 855768601125404686) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359055) (lf 118759604551736) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 12684976269) (lf 1144037459110920238) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412365) (lf 1035947769116541018) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 855771900197208086) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 11363464596172608782356) (lf 8855464075059188760628) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191327264458147414166) (lf 1022418281220735008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 6125057710773940551712) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 8926462030) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 9371864826031473524794) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564909264) (lf 999877191997177868) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 101166210285606) (lf 3162407) (lf 3162407))) (node (node (lf 10773132748219717271556) (lf 819754091852234798) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 963880284776317062) (lf 8855464088253328293964) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 855780695753490446) (lf 909421) (lf 909421)) (node (lf 3490135) (lf 999907981544439868) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253511) (lf 117656670355502) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 8412535051706494795828) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 1035953266674679908) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 855787293360226326) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1008908580038639674) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 918834384776822838) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1022424878693253158) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358887615) (lf 101165807632416) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698373275) (lf 1008926172224684122) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 8265123232001670463546) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568224772871192612) (lf 7231952416195958210572) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473717) (lf 855787295105056816) (lf 3473717) (lf 3473717))) (node (node (lf 88858040197222780681601030) (lf 981884780365135918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1008926169741606990) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 12751847438) (lf 1958115) (lf 1958115)) (node (lf 3424613) (lf 140750777466950) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1812062219) (lf 139647037456430) (lf 1812062219) (lf 1812062219)) (node (lf 7583703081) (lf 7896125296833490157620) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 999917874599100438) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 112159112151116) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 8412679167994082541622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 104466221916220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 8560172043696106668064) (lf 3162371) (lf 3162371))) (node (node (lf 103364831690900) (lf 1144034161180262490) (lf 103364831690900) (lf 103364831690900)) (node (lf 5033730115) (lf 1035930176930496570) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 8560262104693537964044) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 103366441533496) (lf 3408193) (lf 3408193))) (node (node (lf 7046766631) (lf 963882476215304238) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 1144040757645852750) (lf 5302214667) (lf 5302214667)) (node (lf 16175177957) (lf 140752387686414) (lf 16175177957) (lf 16175177957)) (node (lf 3441009) (lf 7969930297422576746566) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p34276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e35f902d069240bc15582ad21e91c3e387805aa05b1afc2f68231046640b28aac2190b75454e0548dfea2a340ec811476d8fa21db28a7c6010c9d453633b83428fef1fdc2e951478c461ba28a2c10f1d11445635f91150816141288ad145080a2a2c2fe88a9115643cc35f911506920d348a3914b8e0e20943615147a28a2a5c2f186bf207620cc8a38aa3229244bc56551498d421ba28a3c833228a178c35f903b22822b2c37486750a05451635f8504a2870ed480451418d2a1b4a88ac6bf0bda08c481550f38d7e1a0415582ad21e6142281dd115155e40ec88bc6bf02be141428185ed0d020d2a81dd115155e057c88a8aaf222e1afc455914115961bcc1af89d314ca1414852840b15462a5c05980a92075450688a8aaf0d7e141428185ed080a1a0454b8a8b069244bc2fe834d220544fe3808826a24b11043175115a24a2b2c88a814f222e1afc116835b06920aac15282ad14ca448445588a9226a2a2c05190f10dea44f6301845d084944d62fe90d8a24b445c3798ac7222a053c4e9827b0d7e22ac116835b068e0d241af82ab055a29941938f71214e44f47d28f4f1e260b7c0d19124a22b0d6c88a9135227b3f241b68fed20ca3e9288fc609223d44ee36a88370e021f1c88d5139845a0d6c88fc0a304b1445688f87010e6644544e95137906a1f1289ac7d91596439687287c50e0e2094899c6d50b7e1b02872c4f309e21724872511f8f8e209c88f506586be0c9a0b1c6bf02c6102c83286bf0466058c1a4513183421492897c61b0da944b63ec8aaea22f445c81151278c461bba88bcab9222e3fb437b86fd03421b7c89389d2a2570ddc894c82710521dfa893c6bf115622a4116835b0c060d2433f82ab055a17bc87883f515162a5c054861f087e10dc29290670f3d449608c8e82a24702a46f051218d2e1b4a3ecc833106e1c1c38088250f8e447a381c7030fb1447e279911d8b861b0288bc14f1572274c0d09117098a446e279911987fa2a5a88bc7c70e021ccc88ac191222702a454b511181de047a273c4cb0945138e271807509cd443e85a8748a21b209441387070e021d243fe82710c5a07540ee858d0b0a2b12262c15f155d12fe2628675097d442e30e9076a2131b0486791078d261854368457d8a9615f2882c27b0c5d440e86786c6a203084c106856c8fe315442aa81ee8cc31f143f884ef0cc2174a87fc7070fe2174a87ec5d3104a20d43f847cd8e061f3287dc5fd21f31b043c2c8250e0e1f144198784a1ef20a43e350f5881643ce204802ea1e3101c201802e88d711ac3e350ef8d0643b6047838b01ee00ba875c60906b6430a874c58f0af5439e3f38838a1cb197436750e38aa6155401750e18d2a1b3a3cec8030f39437e31690dd904e20a43fe50db8c123b0a86cc83321af1c1c41286c0a1ab183c36750d38a9e181c76150d18146095a867d0b510651f9e40c87e6a19b089413543298652174a865c3b50af943263f488030f79431e06a8288a1631b5c858826aa18b174c3e588030fed430e051825aa1830a4419950bf8ba210da85ec22505220ce285dc13f023142e623984a08bc3178c2f08500a16f1f1485ac83510491d3e401874ea167089413986d721631d3c401883aa15f02cc058802300da046a856c0e7020d07b602881eca157016c3b5870f8ff21c3a854c38107810b6e01f820d0362074a168c2d10ce20b6a853c051041e07b2852c47d0a0503ae07680eb0d05428e14f8342a1430464354811aa13f0a74180509d87c211a284dc5350a661952256c4a7095a1a0a84cc03d028601e22c0c5510b0217ba84bc053212d3c1629584669e033b0c2f786bd02c93bee107820d04a93be677c83cd07963bea77ccf0107a63be277fd0991e0a0f2c77f509987a20f5c77c5097870e0efa84ad029078a0f7c1f0841e9d871afc11685ee9d7f3afc76681f91d853afe0ff82051d7d424e028821100f1424627e85eea11f10142f744b7896e12cc341508d80a60f9403c508b9e3618a478550899e2e1b8478d50878aa21aec34f8682a10b059c0b582d8a10705cc0bb82d8a103208c39d400b828e069a003c051041e07ca000c00b000e000402d83b70e121e3e410878ea0ff116403c47718ee220a4399507d8ede1ddc3838703104a1f3427985c30d9141ee0548190a0f3199427a50778d2e1b5a83ac3ef00f141ce34a847320e341bc36488250e0e1dbc40383330b9e199a837c5c10b8a199c199906d901620643b9506b80da1392834c8350edd419e41a87d288d71c0441b446588ca01c423550658d021422815d02b0a11418e21f8524a0c30c2c1ba505f899614822b5c54f0ad541763548682a0b71af420285068f0b186c1fe86cf0cba13ba382c7050f09414e8298707104a41343b8870120b320dc36a85bf0d85415e41b905590521dc2829c76f10660cd432f86d2a0a30a3c199504f87323ee2826c33720971714361504987d616ea823c7c50f8e1c1c3808825106e411636090438b7e1b3a820c22d068d40fe15283688fe7135435a432990521fca193c32900e60c9a81ec5fd0d8540ee24c810f1b3604740368073027604f41448db11b9e0dc46e15039862e1ad281bc47509dd40d60aa8336a0671df4818c835106540be2838681069140b6283902b890612140175029870e0f1a2dac6a30de116ce2d980770b69) (ReplayFast.packedGroup 6 0xfc0e943a780820e9a1d2c04107490eae02083aa875301041d443ad80820eb21a1c6bf06850d1635f8344868f1afc1a343498d7e0d222b7c54f0add15ce2a785729d8b01348e94e4b8d7a45823f8c0510fe1165e08e8b25160627947258b29078a2bd437f83b500de3dac0f985971e91392e37f806f1c9616ec7bb4e4b80de392a39dc3b515e91bfe4f28b03164a0f1457a80b101520ed46f540138dfe004a2cbcb250b222c7c2cb8b03041202d42bb826103b63d548ef873b0262042c723473b918e230c02d870b10461cec76251df819a0f146f54ec591860dc418b81bf14c607447624f55878a3e52725c11d03e616ec7aa8c6916522934612810f1c953d560f985bb23be27947d68f5504c2380406683711e35477e2dd91dea3cf06246e240ad815a022404585eea3cb016c07f87230e15477627491dca3c738040c48ebc9c97077472551e18b26477e1898faca3bb3ddc7b786af1eb9476e2f4823304621a0c8ecc47f090200ba776ceed1f060dc47b151d78056008c2064fbd8716103401184869e8b3ef42bb8f44a3ab18542bd51d381a2473a8e8c3870781473e04580aea39b101428483410bdd472e02984be8daf186434986d6a3930fdc21f8436a38f3eac8e2c3711e31470e116835b02d209628e0c3e307d20e32748c04f00a20c1a721ce911c8606346d751bf8a96186434d91c0904f08948df479f8f3e209a8e0c1dd0af546fe30e90b4a37b17e436151bb845a095a8dcc58d04ea1942819c03b008211742144f1d87fa40da3f6d03306e91da6146830b0a92186434d81dd1e3a0b942c687690af61e1c3f651b7844a4302828c22520a146d611b85eea367075413a826aa2df0d7c7a050b58d8642d48b747a390061e8a8d8c1a106e946be418870506e546b614782bca2ef45dc8d551a1807600fc8d051ab851a0c2c17251a98bca1952836d06d0ccd1d2641a8748a32b465402d51a780b6465404c51a1845a46827a0c6230dd53cf62f282569e3b00fc0208f1d1e82156479e4f278c42161276ecfad1e4e15647c84ec1807e01047608ee30ab23b728d2d0690ef9468e15282fea3430d6c12d47e190061f828cfc6bb0d7e0d9a8cec6150af11c36408870d00b5462602d9189037d466e3ef881910551ca64108728a3330894862480990522024333472390461c8a8cbc05b012a465638a870aa327118c03c476590321d92405c8191016199a3e0c8110f81432634c84a1219215e28c8c7a70e2b208c38a518f8292035c03c518d813e0962539c35506a229ca8c5c05b03824626840870aa30f0a1c03c5185933e268403c5183a0660dca8c0c14b00f145fe0938135094545f688e90368ef30cdc3bc84f6a2f711f41c483bea2e30c1c17f80ef027a046a8b4c201037d457e35e85050a06178c8b85151a2c2141c2f78485090608bc8a6c22b005d443606c81a700ea11b2820c35b2081419e0b58ef0a0770ab415590f08ef31de43c387ce8f8b1aec34f86250dd51c0683387c48d8f1a748af44c5845206fa175c4c505d5198606b81a6898b1c041ad8a7885d740ec557870114f2131456591510d8e17c42ee85d90bae17548a6835f0dca29944e98603158e09ec309860915160fe4360882b104a443440c88350eca1f1433084f309de09940c6865d0cca0baa8a6d14d0dd51eee40c87baa0771c048b48a788f4b1f6c3d24ac181b601e23b7c7870ef11c063b786091516180c3638ac1159640ec41288350f8a45ec55783f90e0145ee545850d1572119454b843f202920ce3678833106a20948bac3510d852b06301917b158d1dbe3b78acb158245f48ba8aaea2fb18248be8a8a95831dbc56586091516181c3638ac1155e45f687d8a9695832b0454588a909060eac1cc8ffa8edf0d443b751778ece1fa640187e88edf1b1c2ec85d50dd219d43518a650522452455186890be2176c3649071104a11ec41a8aaf0ede45dc28446c78d8e180c56346c78d8e2b2c8bdc60f0daa17c486c516f90661dbc368c6d122cf197c19946c7a2de2abc8b386c714f245bc55783510be2274c112917b2297452c3b7517b8bb6176419b814f0a0945e63ea8522a2ef053c19a51758bb617642805173a0d220928b8c6750de145be3638a79207645b6412916b906a1dbc3e28351220b055481a83350ba241e281dc5f10d811c1e23d84ee8e03055427946c78bba1c1c557903b0be22a5c1fe86c71572143c551847b0d8242dc27746c78bba1c1c5578a9707fa40ec37085f1220a1b1c86b84f28d8f17742f885d9029e0d1c1a687010d8d435e86b87c48f3f20a43ea47078f3e1c1c8b4c4c5159645448b3c50d15722a5c88285f122631b04380c8270e021f548985105888e10fc563860115151e7e2628acb22a214445518a97115615442a98ac5078e0ed46874707a2ce131456591510a222a8c54b850d15721afc4e980a922d217bc3118625158e2b142fa8447076a10e43cf87070ff644128b4d151098a2b2c54b850d157222ac45483f509fa10148ab8a8b069a17f421f86c722ca10da8b3ca970c3e274a8b2c82522c720d43cf50cb8a96432a8b0c5e70cfa141a8afc10f05d545761da8578898b13144e9515b819e02ba89dc58f0c59446610d832e898b0d6c88c84c52232053c30e913aa2b30fac03c51198c3a1b5441b87010f8e45645578475223213ba8acc8ab1152)) (q (ReplayFast.packedGroup 6 0x2c343dd850d1072428c59545978562485c59242b1a40a165c1588af48fe7204435887bf8f6e204a158cb2516060ed430b8b29162e1344346854b08e648c427184a1104217c42fe91f90f721efc2c68ae9074615bc89f8809103a07443f986c50562298a902cb29162e48145958b1724162c92902c59700e2481291ac7d10b1a1ac2919cf111e0e12747235231899611cc25086c1227e1ee2917c30905a5487689f88148b2f165c80151e9815237a28cec14b09d9400e57a89e523d202a403680b11bfd165e2cb919d164a2ca490b8b0315ea0f141da921d099a400a90bc50f0a16485c57a519d8b2e2c5c8ce8b2b164a441c41c87d10d260c243f98b28a45b1644359522b869a0d541a88a6315b2057c914c29f242308b41a4519da33a4842913c4cb22f3483c8bc519d962e165c1848b2516521a3426a919d0d6a1f443e4522586b20d22911c6090d8a1b041a6835106aa17e456c8a63163e028c11681d104b5488646188c7243d1fae1fe847b0fca1fac87b87a50f7e13dc21d818d0949487e1da861707fa11ec34c854b206e1f2c3e487a30fd21eec405843b086620442be84a1015202941ed81ff035e133c388874503bd48760a584e8a43711ec2669037241b12843dd87c8a3ff484c27951fb810e02ca8e3d1c71ee9430e2fd90c2a2bb07441694597a3fe48342cb807323f6138459485bb22ba409a90cce6b093a3faa8ffd20d0b2e01b40398b2515ea2ca42dd921916060f141da8f9520161abc8018149027e3c1c739818b030e47fa90ccb250a1e142c90bcb2b161a441c90ac83721ee3c72909d0b70d914836906921196062c5c59484d1164a2bd41e283b509c6400a907d0f7227e45f2394c1110e521c22906cb17164a165c0368b29240a2c5c595920ba20e20f4904c703240f13548ea5205a4062794058915315e9480e0d084d50e024672900c08722b547fe6f58ead23fb021c05751fb95ea2c9458183c5228547e65948b25163e16cc2c89020a3ef068478a47018e02148a8fac5fd0d8147ce85b86c4a3e317f486b91dea3df034405851ed831214928f5c7030a41477e23d86d787f213ba2cbc5970dae47a428791dea3d3279457a80a91bfe02c405980cd0046021c78c81191d773aec0c38e88a3bf2c5c59484d509da40728cec511233947560d085228b6f08742db51d387fa13ba8d3c0ef023140be26a86b08daf2ca436b8b1709da13541b48fea8daf165c4f28b2b164a1b5c41b90f7234e40ba8e6c5fd2211469e285919d95ea3c74586473b8a161bfe23e85008b2f165c59289e511921cec1e28af50dfe02a40678dea8e771cec5815171844a0ce28b7c21d0b7545a606780b09e9b3d342bb9002a2bb3eac357901ea2a30e041e150c984ca1fba2cbc8c90b2d430e1cc855aa167042c08690af80261c2284ac4cd0d6140be1b48ff2a0570fe481b4f058d7e473241ac033234d20a635e91509047085c19540ad809a02b2410c54b219120667489170902f1af481548118d324572407c61d216520360299094900f1afc81748038a964752400c6bb22dd1fe62a5919c898b00dc26247f7806e45a23fac04f215d1f8e30490c28fbb0fb4782455b8a92156a07fc03501fd15e62a58578838300dc0e041bf806e06fa1cdc039073502560198094812f00cc04b409980660262088c047022102ae02280aa83c301240f041e38092078a0efc04903bd079602481e48773012c1dc43bb80960eea1dbc04b076d15ee2a5857a8f5f20a43d747db90521f723abc8350ead1ede41a87e28f2720d43db4761906a1d82398c8350e611e2e3fc878a8e871fe43a147198ff21c623c3c7f90f251d0640887408e6f1e1c39b47bf8fb61efa3dac7db0f691cd63ed87348fdf200c3fb47df900620023e8c819102d1d7640c875c8f6320643d8478d90321f7a3bdc77b0f191eae3bd87aa8f2f1dec3cb47138fa21c4a3c4c7d10fdd1d563e887548e8b1f443a2473d8fa21cf23adc8230f111cbe410872e80272084009473f90421cfa333c80f0ccd1d6640686668eaf201c33345d38fea174a14dc75905351cbe3ab829a8e271d6c14d41378e5e04da02dc71300b51c46388805a8e171c2c02d47098e12016a8e8c3990bf6105c049825b239f06ec2af50e98c1a152c87447c782aa0cd433283370ba2197c2e586cf106e20a43e384f68abb15242ae455f8a92157a8e0c05323a145ee02691cea2c3154c8e050bb809e42ea7a0c6bb1e81456e026915a9e4f154479351398c1244e2819c60120654526029917aa0831afc82051278d76449a8a3c6bb228d444635d9148a143013c8505101841a07b2870c54f220142b601e90aca153014c85450a5809e4442851c61b21c140a635e90a49ed71afc85141ef80a207ba0f8c05103e107d602881f48787014c1e143c780a60f1a1e0c05307810efe02983be878b014c1e24f5580a640a2376c6bb0dd91bae35d86ea8ddf1aec37746e98d761ba2378c6bb0de116d635d85b483e701440f945058d7a1412281c6bd0a050d2e35f834a8a131af428445018d7a1402283c6bd0a0d06e62aa81b8871b154c1c640b3809a02ca2c5c5510b15046e027811a823f013c08f411d809e0472058c04d016102be02680ae820f00f40834119809e04622b6c54f0ad915c62a785708b1315442c445878aa2161a2c2c5510b09160e2a8858283a7) (ReplayFast.packedGroup 6 0x1b41975307a3b21302982c693220e439c3fc53038cee1a042605301844a09ba97fc081015d45461ef9150a5fb1f4441c52fb808200ec2114771844a41ec3b88336a5f31afc152905ca5ef08b41a352f582760472979c0cd01614bc630e86ce9b5306346d452ef8eba0afa3e9c43f1741139e26587d309cd4a6e239929aa5db0a941af92cd259d4bae2658522a5d317ec95a4335851e0d3c19a52e780da0a22972c389090d4b8e1fc8416a5c31a2c36952df821e1a7496b524f82aa493a96ec1d504e14b6e06184572322025a96cc0ef02351f4e29187930fa54b5e185828d05cd4b56116835b068544ce3668516907b20f44179132a5a70554965524f86a2493a968cb4b087e2cea967c6a306be1baa966c5e506954b2e1a8904ca5930a9434152c78d164aa2960c7cf0f9a1dbc41e92c0a163187485852c587e216f2961c28d10154b0636a86d30b96197c19c52bf86a6414295ec61d0da94aee15381eea5731a1434152b788ea13c295ac3990abd4ace0e882d8868b0d641a2506186aa4182958c35b045a1824761867f06914abe10a8288a55b0ff430f843aa5570c4c35a515d8d0a4572954c6c1254f433c36952a5a3b60d22951c6050d0a15aa950c5cd09dd4a7e040802ea53b186c83b529b821e4a6626684a2a52f133424752958d3a1a4461252938bfa484a948c69b0d3a3082947c13902314a360e8856ca517152c34d880a868b0a7c1a252898fb21b4a943c61f21fd4a16054861f04dd4a0e3ab8824a50309d489c527f80ee01cc27651c98152187c8e4527d821e1a74273c47309cd49ee1fe80a90c3e10da936c2910669493e83e8334a45704fc08e5211842207ca877c6690ce21bac2f283429cff1b7c36d90ef1d8534a60a484ed00e2069a595c5d109ed2c9685b84f295eb051c1964ae9893a4012463c1d10fc5230e2918703103911be036846e821b0a7c16a40a5814a0434592866f0a06053c28085ed07ea176c9298ae90bfa1b04416879d0fc248ac0af8ad9247a0a3c531868506ba474458f482186b64842086cb25104202940868b2b11862c0c91586c5219e4502461c47d24a62bd457484438bfa493a126ce7f031637d2086d22b0d8a20ac41290690219066e12685ee821b1f443dd87b11652029446188c71a5634a40cd8f13033a06642218b0308e61a3c26684a30566124424784a10d6a043407f83cb063649b2221c6bd08fa40a43508683029e057c145844283370294695819b16521af429d901b099a2c0c23e90290d421a0c26080f524f304ec08c459788e6165a936c7230e15488e0e886070ae52c965868b2515d248862fe91f9a1ae40aa592d223104a44dc91048218dfa066a1d8c15f22ad02968fc926d1652142c581850d16562bd48518837227e20e43e887bb10761e8c34a861b10422c941d880a524c22c7a93bc405208d49d60af905aa4e711cc247526da3f2066c93686f8a4e308b41a1526f853e1a0a936c51116062c5c0d0922b24d7132c934c6c524cf1e7c29152598c12028c21452219e3a2bd2159c7b10fa2202c24882b30d6947e60cd8b0d23f2488492c52658d161eb2910c50f0db21b745948b0315ea48841fe92311649498e89f86c0a4c317e4360525f811202ca92ec22d1ed5066e0cd9022a4b70d947f9525996562ca492bc68b24ab11d43d65253880a1402928c6950996491e8708522a47f0e141d2520b8d3e1894374517f86ca3faa823c609014610923d6d20f208e13bc41b87aca1c31f543e9913f206241123d6c5c90d9d16961d784a088870cd456c42b1873217ec239848f0f661eb43f087930ab612840cfc58d075e160a0cdc2b115ea482c91f8b2b033e15d40cd8b170a160ec658190a3107a1cd441c87d10f7620ec3a786950cde19a430d88c3118e11cc59484cd0d621ad425084a30b1a082c1d783b30762160c2c485e303aa141c4f2814f015209cc0c882710446089c06290b28337186c46188c716521a2c3678839106e20f43e8913f0e061b042fc819a833f482c0cf8af5247e2cac30d8b290d161b3c41b913f10721f443dd883b0f460ac42218b1f0bf2494a221cb290a162c0c57a80a58aae15d446188c7099a11cc35886b5094216341e8917f04160ebc2d287890e2202948708675248e2ba41fb8443086d491e46488c5080a1814283856b0ada0e840ae8159039600ba870c5830b121754870924703d9067e57a923f16562ca41588b170c361a2c367883d0e0620e43e8857524a2230c46385570337135435885230a421ad40cd819f088a082c38887890b49494e91586c2a4a32c7c2fc924f8c364936360924b904a40c436a52498f6a20ba923c1b10ad94916147924386a648f291fd23f241549061c083bea3d747d421f91eb105d48fe594850d162e144458184d109c6407291ec6c322e60cd291dc82f24731c0c8ea5237831637ea91ac0a91ba5482e158920b0a36189434f8b0d16062bd41fe8b2924631a3c90d84cd206e0ebc3e492350b05487e312869f07c60fc42c152178c4a1a7c2c58583042616f290ac1a50a8d482e8fc8af5161a143c595861b16521a2c90a86cea40b061c73552039e163c1c2178db2a3f32c5c28b851324062ca2850c21303d9400e07790a08ef71dec02d42b18562400a2cbc4cd09410ac6158859716062bd45948b2510430ed434c88c3118e1334239921f0942))) (q (q (ReplayFast.packedGroup 6 0x46aa29c13d05e204623e1c70f0f8613721dfc02b077d1c9e39380fea66303dc998409780f6025aa28c07300de069a04bc0b7012d08f611e85eea89f06ac0ef544d80720f4c387544b87c601e2a24c533034d511e313846484bb01f406191952835094e12985dd04b91cb6088872d077551160a59426a8870fac1d45441819a02baa1fd3cd03a550f60a5943b87e213a29e4c3e5077d1e469e48790a5730a7495c543987020f7c1d2541b8186506aa1bc3cd076d50d610f8078864b08441925433a6ba046aa18c2f705f61a0aa17c3e3077d50b6073811aa8570bcc1768682a8531a8c3765427843e0cbaa12c3ed0a7213aa99dc04b2675508e00b801d00f1508600a801b00f11f96036807109d90b2e40487e50af90b0e08382c305961a0aa0fc4af283150761f6813f095e1392995c3eb2655506e2088096a7cf180c9f35419827e4b62895d33506aa44aaa0bc6970616460c3675415870a0eaa8c4c1ab00924622a09c04907a215dc38887458e8a078aa08c02d00520ea403a8106a81f01c403783a9281b00b40e944b5896a03cc08d540b81de42eaa04c3c5078e01c401380aea0d701c48354787843e085c2b640058f0e1c3c00283b6a80f11b423394058c02109a920c3df248141d606d9074a807127465853ff8bd24ffa644c0b91911500681886d2a7ff096c9f88258a7fb0fb427653f98aa24fe41cc8bcb27f7163c5e353f98b3216441cc8bc4a7ef19242d953f5807e00ec12d53f380fa02529f8c54f0aaa4c72985c32726160cb29f7c1ab231131d697e91068e4702fc0638c7480131c3438587170e460022625c2c91895327664e849d19314fb603a8077065d348655f8591158531461898a5c9897153c2aa8d209893312c624859918a1312e2c88593189533062ac8cc0a7d719cc33e85510aa60f042614d379a6e349c3578cfca7d3332468b851f1a394f9e1438654a7cb153c2a983a8a2ef1a6c8df81dd22ed4f8e142821f0ca14f8616f8ca2a7b300f49ec53df87ce0ea29eec73f0e11348610b81d29a23156415e4caf9a22348424e8caea7b7083c0f753d981d2020c87153d787de192c9eac0db08d94f4e0ae8159005d4f4630793cf8d161b3a946c68525194f36303856aa7970e041d453c98e4603fa9e3c21103e142b609c90ac85570aac1188342a143162c8508582a78b15cc10c856aa78718141d08572a783182412d40d581aa036c211439d8c02116c1ce84228c8b191431c85eea77f101428250f38d0243ca119c5ed046208cc40b53bd86be16d2917c5f90b2248ba9ddc4d522f14ee61b686b4a5271a5423d87aca3bf4a4c8ef4659a2061b3a32bc6590baa195a9dbc60108ba193a408c54b10214ed609d811aa7671a0427d902d06954ec685b84f4a75f1b0485b91d2a75b1b0490e86b0a3db111c1fe86110bea1b044168825105e1e8c89b8703086e47b427953ab8af21ac41d784c90979070610281c0a753144437847f38c22152c2c987f2a74f04f408e53a58f6e20929d1c82d0fbe18aa879c509081643ca9d0c47d09794e7e89f86c2a2af13ec8ab539d8c0e09629cdc5990d614b2635f92c8a733142c81453978a16494a9cac6b10f7e15e29c9c6cf0b960cca245c75d0fa2202c15f848b0d694e46359938f8fa21ffa8d6c31723594e361528342a71716a4310864ea713188c88853878d5e123a9c2d2fd0d9d4e0e28686e8a7030fac1d6537f851a1d5a7eec3b51fb94df6260876502120b9a9bdd0b709e146968d28372a6f31aec3519377853a1a0a050c0a1051148be41d88390fc21f442ae86b3037648ba9b3d36710751f6e3ed87fca6274c4c41c53758b3215749b886b2a6e716642ad53718fb620529b7c14926db03640d3536b8546040c16a536984ba09640e4822f005d4d9e3ef862c918f08b44635365a0621b3a9b1c3530d85473e1c791cea6c315dc812535f88fa416a946c60725194d7607980f10d0510a62ea85e30845108621485db08414d6e15082a706494d66155823106914d5e303856ca6ab00cc0618708a6a717742f684248c6318f431885ee874f0fac30083a6a6a317fc2dc534f8d0a15ca396c7970e59166e31286f08b2b147c80f41c1809200dc0d5859503c21cfc39c87090b3607029a6cf4d20414b9e03992e6a697082c41a53498292069a9a3c5d50bc610929a2c14909d54d0e313910ca68318a48134595806e16542c7918aa67f01dc037846ca67b035c1448073034d437e2fa90dea6770f44386533981b611b499bc077051141868309129266b17d41aa86c2a6670b7408792f51d011d661ed862904d609c41118227017a42ba182c5db0bda095217ec3050cee0bf22b0c7e90eb10e9e2b083a6a66303d4341532f81a202ba996c1b503a5002607f800901291c9e39381bea657159c1d447278e7a1c9a38ec7150e394ca603d80aaa64f158c1d440cb8102032c05746d1a06241a436853258cfe19cc18153238cb6198c990c6cf20ae0cca98fc22d10420d6c14f82ab04b2096c98ec21503a5437e86f86c0a6370a3418582bca633035c005515980824562007c70f00b61cac3cb8111001e0eda98bc47d09814c563d78814a6271f44359506da0da4142988c75710254c3e1489070a61b0bcc1778f26a617050c16c4d0d9a1a33842bb8d22a33f033c8cf80ac8f130bc408e45a78e221e242d3530980de) (ReplayFast.packedGroup 6 0x423a961c69125855586a1c856ea07f1a947934ecba08240fc4104e518152373a6d7c32729860bc41778dd71b5e37067698dc1031639426d7c36f1b5e0984765555f87ee105aaaed0c51ef5556e0b6825aaab34a14aa290f70e95555e0e4825aaaab05b41648252aaa70dbc6ec555181de514a70cc27522720d6c41082ad1cb2386408381411dc13866410867f06b63b8429d93750306026c70c8f7f05763e7c1c18ec3049e3c8a1c1c383081939661b78f809b9337240c58e58aa9f0a9496a554d86da3766731818b1bb1552e77094aba956396aaa4c15725ce041c19f815b06b61b7c11686bf297a06140308069041e085410e824921c606e47618e7f005e1a1c1c1856eaa8f028c0c2553d86ae49727adcf5b2a7a54fc8fe554588ea550e1fe84f6a24b184489255418626546e0ee951aaa7f01bc036832caa7b3d6c6e194530316394a9bac5030a0a1a042f683489ef711d47bd53298f961f843ce91d09efb17cc9ba4f7b87f213d238ec71d2651384e7098f7d091a3dea7abcf791eae0dbc76d54bda18e52f2a07c7e3042a090c144940f01b610823edc5f30b324dcc3ed862caa77514c08c810505a954e61c185eeaa6f1754a9ac5e3083d54ce1c183aaaa630fa41d44e618c2618b26ebcdd71dd2062c730552f87060e92a96cbcf062e2a32a95cab1062e311aa94c68f099a1ad2a8ed51d15960c2c5965527828a041aa92c053077a00baa91c7b70ff5548609f811aa9bf537c280551f99e21d5a7cfcf9f1f1b385c2468f8caa3b0c5c1898a66a78b50e42b583e527894c5698a86b087170e2c24353c5a78a16ec2b5551b8d1a18342c9857b0f7e1acaa8cc421084a01048785517a71e528a2bec617076a1fac2be5515804e121aa89c23321e60d2aa88c7e90af9543e3018654aa1b1d3c3b351b38c42194c8d98f26aa1704f408d55099ba61e246ce5507a3f602cc0448348aa0b1e2408e813905a9540ea80938f21e954062cc946ea293452484b8506a9ff09d432b54fd8bf2157287ac5992945410e34082a321ea142239cc68b0efe1df489f903120861b0a0f1c2250aba156c35986b106360c741ea81bf0e72420439f870b04f20ddc05c930104d218640f1546f8c2651baa7dc60308ba028c3f18425039243c2a7cd4f327a6140c282848529ef102c01754f583d606e2a79c48308121402a78c405014653be3048426a9471a44a5154eb845a0a7c3f181c929d553b601f8069007a019c19682d0a9d708b489c87e30c120854144803f00ba40eca3b54e987f22c9493054e780d200fca72d30b05a5538e0178053295d0e260168389295d53860e481b8a9bf19f42f754dd832e1502a6dc29f1041473e22e80a326a610848e787e2a0ff117c83f54d5a9aa1a0428054d58a0a1404337848305a607249e954cba9961b0a9b3d3670d160daca6a54d98c0608b412a54d784860612a6ac59926274c4c9e854d3831609baa68c21f0b794d9e30785f327a216649b354cfa59e1794a5354cd86a208948de94cba2e64302a64c591237d531e1a886c3104a41a434b90c10b961962a62c8250b96525aa61c22d271953060aa86d50da6172c2e4865d0ef144ee13d913aa72f11f49cb54bf86ce0da4116815f054a0d2298ec60927824c7412c54bda5ce0a2408381a5030947fe1fc91fea7234e44316519388c2464aa5dd36322e64afaa5cc58f237d52de18686910d6542ce02390b28597152c16552a58d7e4a92a56c5eb295952962fa94a480070f3c001541383fe504a161c1430585486e347921aa3b71afc8ed549d869e52729e1c35d278551be2fa946ea96b1a2c32c53238b8e4c8a94dc69d253552be31294aea573153c95c53e38c064f8a463c359118d48b6346922ca9670fa427454878432521aa12c149284950b609c942ca83b14aca0e439d88060e729b9c5f326e54ffe2eb93fe9023185c408538b8bfe4e2a993c3eb264d4ca605b93288f1304f43c448038d26200a3fcc6930ff120063518800a7970f7c9e5459b8d3e166a911c685244552c61f091c0a20306c488050a987be42a2a57c69f214152b6998808f02c952ae0c58dcea9530d5413d91af2669529e1af938ca94b436483b547d854651f281dd0f12076055c1a454a386261acaa50d28106e5527e3a79284a29b028c2a784051052109c2f7815902ba0e848a6549da34a4afaa4dc76f293320c43625497a0d20cca9e1c68503a21f8c9e1822f045600bc151810305b15256a1c8582a92716fc2e29320a9231a9c2c5548f84e6174421d548d87e213b28c0c21b2301003e1ec80c90e1100161f684e88007012c24e800f000a000c39581108253011c094870ca917014401781eb0231034606891fca913086c973832ca90f159c0e954858c06194aa41c62708d1485e90b85b2a90317542f28254a0eb087483a547f811e02342f7547d854200ba0b0c161005d51ee2fe83f9082551e63508f40a4df1afc937547790423b0c0ad815721c5033e06780aca8eb0fdc209547389aa1ad432e848ea8e34374317546f84f618b2a36c3e1078151ae3128a16a8d3152c30690fea8cf1414283847d0a31518609d9461023612142805465839606e2a31c82d0fc2157aa30c13b28bf12d496c8506a8bb11f428885008fe71a6426687f2a8b7180410e864b22b2107aa2cc5f526c502461178090a8af18842c154558972)) (q (ReplayFast.packedGroup 6 0x20c438281d906e5105e1a68355052a0dfe0af9374852b27249468a2e83b318a4070836f06b63f22070d0110a7a3c4a053c22d035e168c2d0858d2952546c309827b0d2217d4360882d10562094418879d0e9e1f7c3d887650fa21c1431786b506e60de426d834d01c2031c30985f5014e199423c847709120b9c172804703b2534c2e88227082e00cc85740a78e62029c138826f0b9e1d5c14582e106920a4e0a78194814f1e2c02280a703161c3c38482e705d21c943318293052a099407f801321fe0dfc24a40e181c2189434f858504da07540c582e8835f545ca3740e19756244448783b080230c7418d831708ea17d4360882b0f621e2c2078825226e20b43ef874f2a0251bc13d8613035e16342d085930d5e1ab431784f5091e12441c780e100222dd49518a748e270dc477841af8c2611d42e885cd08020ff40d7454d95be41243ad40118d3e1634312858503aa184c1368045017a1d64388854d00221c4c3ab551f96ea4a3453a475b8eb617d436092dd904a44dc78e89ea8f1700d401c84948eb717d43608825105a1f7c89b827b0c2618bc21e8475053713bc1fa904684db189434f92dd0b0906be18b85f50d8220ac3d8882d0fbe1d3c412950128de09ec2d086af0d5a18bc24784910eae0e6c071875b0f160a6c3d381af08a202f4136504995be577c2fa86c1104a44dc23a822d2bca053ca6d951f062e41243708f1d06960a9452b5049a092474c52b551f829e08b42fa86c1104a44dc41587d12a52547c370850f1e3a0d2c1528aeeaa3f053c2fa86c1104a44dc23a951f2092579c8e989daabcf053c2fa86c110621c1441587b1105a1f7ca37827b0d560de4248819701f60d6c0bf551f829e17d4360882508ea08b41ad91392a3e529ca4455e58bea578e3608825226e4adaaf0c5930d1a1acaaefcadf08ea577c2fa86c110561f441899529104a44dcaf095e30a1e3c745a051ab93da27d44f986a10c4a161494691aaabc757842fa86c110561f4418986910d6a1324a5185930b1a54a487a87652bba27b44fa8851109e27cc35086250b0a4f0c8d5c1d523562702af0c14f0d220c4c16e85f50d82209423a94db064e547e410828b2a3d577e2fa937b0d8157764188705105a1f7c966c27b0c2618bc1bc843d29b947e6ab989f2a0930a941af92cd277933de2c9946e95bf412456f8cf723f229a44f495db862e52a28fcc5f523f15706412913720554b0e1aa828d2b8138664e0827b0c2618bc2208a6a99ef053c2fa86c110621c14412913708ea08b41ad94a72082208419386e10dbe0a2c67b8e192056295270cc355062e38641b94cf786261a4467b875695bf17d43608825226e20ac23a8f7b09ea17341fe8b2f045a0d6ca538adf258629f2824c35d2091576656695af15a941262fa86c110561f4441687e10d7657640a794db2bb627a4ad789f30d0a4a34303858d2092528c4eb55db829e536c2fa86c1105a1f7ca80946f04f6184c2c6862f251a2cdc2208b46abb317d43608825226e20b43ef84751ef613d42e885c92bb227a4a80946f2b462cdaaecc82b0fa220b435d822d2a7a529c36d86df2a7257644ec90f5140957663ef874f2a0251bc13d826b0b1a164c0ea8585177915b62028609014653c4823853108be116492994f929e60ea4337822b0396095c2b6821d0511575e0e583a8abab0554aa255d38a621164a7983a8ab4b152cad255d1888251d2ae7c69d10155736051904726a6108412b84032655572e11283369e1b123478655c986ba028c9a9911eab8f061c17355c583d653e2ae1c1bb23595706678848aab7f152c30b87eeab7b180ca42853108c253e41d281cb0add56ee23e8682ab730454270814c8f0f0d743429223251a0744959915d0f0e0fac129809f213156de154802eab6b06241bb55b38c2256a2ad8c48d28e956be1cc9372ab5b053c9cc55ab87521082249d34f071e124a98ac38f01f61252249c56d05ae163407d8492a12b1a3c84a4493a62a124aad4c4410c55412614e9223251a55cc8ae87870d4e412219cc3390ee613d42e6880aab4f1f442c694a2ab4b1a64405558781465594ac351a5844a09ec8d28332ab47163494654e185425382aaec4750c2608942fb8f7b2aba196c3318338ab43189434f8584ab3f1334248559d84421fba19cc7c90f9e202c3b785cf0671566e0a781970312061c6e78e5b019642b40be55998d22528c0e091aaab2f0fa41d2559583960952ac9c38f29e11de60aa87788fd70ed43f58810ab234f0ca9c558f8a1a53e2ac6d3c32ae5562e1ae860901461f8c9fa8181030607440e4853d0206411c210840321e2562603183a8aacb0d740d181052a8d53561ae86e12b0a53e4a6a81c92aca560aaaec3f92ab9561e30485e5268e4f049fa81cd20fd561614e821b05de0a24032805d29f2538611594e0ab07176c2f6825aab030d7405181810a7a06949a98289039a4f028afc50d22bd54e62a78607244654e4ab75515aa2a0592abfc03f0076094a9b8c39921ea4dc49b9557d82ca03a40c2557b83aa1612abcc50d277d55d6051911f2aea0602abbc35d0a1a1414a7c81c9060955d629e9352aae7488c94692b9070a55b294cc68f253155c622c83a8aadf488c946956d87d60e92ab5c02b02c955a60c58378a5671a14959556784a655960b682d0aac70e643ed508f8c02) (q (ReplayFast.packedGroup 6 0x438c2498aea84db0c242fa830b061e0c441368a3513a6536c1ab86c1029e209489b8f7b29d6282a136c27b04d91b760a794da84db184c2fa86c121be20b4412858d0fc21fa43ef91370c5e0f6c1ad835f045a17d435d826d29b60d2455782eb0cfe17bc1fa903684db0d6c116815704da44e4a7587e3281e073ca5e426d829e09b45578f7b151509b60a7928d04da25e44ba8baf1872113c1cc94b90e22157c61f873d037616140df95670352429a136cf7b2a8a2e520d7c1af0a1a17d436e88310e0a09b443c887b0e270d6c1d8426d84f609b41b946dd8d8609b61a6837e835f06bc1368fe1161d09b6116826d175e1b74a9e8aaf06aa4cd4415875d1c311b7636f8a3529521f6c557426d8bea1b0441687df0bea28d413d86130c5e11045f341af8bea1b044188705035e09b4389890f2a9e1b72487d53d2a9e2992389c35f0dba1c4a136c5f50d82209489b826c8dbb52a44f341af845a17d43608825226e11d435d82dd035e182448786e10dba13bca9e83f5064e33cc2f7490f835e08b42fa86c110561d7448783551c334c6c0dd90ea921f06bc2fa86c110621c1441584750e2654f42cd8ac525160a2c96a47138dbe1c4c4e987db86ae53aa389c6df04f60de41b98197069a53ac05191390a9b55240c0449387ea436a136d02b1e3a2e520d7c5f50d8206bc412913704da52a48158a0a84db40ac54541af904a44dc23a94db029e13c2050c5f50a9a0284184831704da06bc389882d0d860d341b584930fb5235e0d883028fb7237456f8609014616644f786132a021f6c3ff838f0f1a109ca7e81bb2b051c4e38984938a1a494c34084710cde53cc304840529e2411c46b804108b21a3c266856d0752221c0e884928e271f7c53789ef2a0251bcad18b60835f09b41898317061206ba356c1b103dd105e30685930d1a15ea0d7c5f5035e20b4361834d082e143448741af8d5a14340d746ad8fbe1ab4a9e954f14b509b618983170e2617d413689d9905a1b02136c6bb0fc209b44eb86a313d22704ad791f884db1f7c3a7827b0c265404a37858d0b26547c13680a914d64a345a3475b86b20ec2389c313062e0c242fa86c1105a20ac3f087e90fbe1f44389850d0eb6445c2fa86db0dbe0d7c4ec827b0c265404a37862f1c3216342c28583220250e4857904893b30d7c4ec89bf2b5e0a7c1ab915d13c14126573844115e538665308b1d053e0d5c8ae475b8c1a164c346857928de1ac484a83af09921d6ca9e89c711b31a849d0475b8db60d7c9d089dc8e2717d418986c1105a1f7c18b83090eb61ab4a9e88d9150214d4548871322491ab61af86ad14b6540414f835722ba2c2246cd53d0b362aaa3adc59328de1ab64e489df014f0d7ca9e40a18a9a029c0508e190a1a494c24288d70d5a4e3ca9446ad8bea53cc20286090d761d6c35689f50c4a537c117822b10a2213c01748d7a72e236446b856c9c3327bc23b882d0fbe5404a378b610b1a4a34a548a6e95bf236c53793c316c11ab62fa827b0c261ab4317475b8c1a164c31586ad887a411a050c0a10dc254f47c3954f064d028605081af082e20b441588310fbe1f4438295e10d5a28c431293bd13bd1ab6116827b29525404a3783730b1a0d34a538758882f08b42fa86c3266a0d34a5388b914b6561ca7540a181421b8416e953d064e3e1a0d7c15f277d028634880a1035e1ab441588310eba1d943e887052a5243d4a5186b50b1a136c20b837305021d6c14a9397121e0d5c4e346ad8bea1b0c99a834d121e28c44e4862529d506be2fa860d0b26578440d87df250218b2050c69105ba17d4a81827b0c26546c0d794a90b1a0284416882b10621f7c3e887050c5e1ad41bc843d09925372050c22d0c121b0c1a693f5121e1ab42a886250d3e161486d91011df6560c0508254921f08b430486bb080a494ca6f86810dbe0d0a356cc3512d64f0c55540a78a9a029c56f890f1c3227a435695e11c3227d42fa86c1105a1f84ad789d713de213c4f9885129f208ac15381cb29e9386635695290d7609ec30994a91c322cc45668a690d4255cc59b859921bd3866a54861304f61ab4af085f52ac61b0486f882d0b1a1f843ef951f1c32189434f8585251a0144aec88e52b8a2d8256fc5f515be1b84298850f0a1a1224a948b9917a211047f14adf8bea1b04416882b10621f7c3e887052bc22b7c82489d993b20d7c2cd8a06a09354049314adf8bea1b0441687e12b5e20ac3e895e110621c143ae87b10fbe1e7456f865f24c6412435c91ab277a182cad4946aa35708b42fa86bb13c627843129539137e276c1aa82bf088256c2824c6890cba1634355848f071e41243128585277a44048d55263845a09eca3794a906e616341a694a706fe1d6256fd5e10d6a1acc264858d15be4124312869f0b0a160c9de9101287246ae4f090af8c0e15ba824c9e31fc30a941af92d495bf17d4966475994b64a3458440a78a9a029c3ac890f8dc214b4298850f0a1a2d0c5a88b33088213347f047598d5a17d4360882b0eca1a4435a84c92946163487a95e12a521d648d5475b851a566415e47598bea57723abc3610b351ab62fa8489a4c62052053c54d014e1b84287850d2a7a1a4416e832708ee20ac3e8952925862a6a23bc5f50d8107660af9398814f153405385f50d8220ac3e890f52946163420b85f50d82) (ReplayFast.packedGroup 6 0xd442fa86c310621c14412906910561f443ae882d0e9e1f844f180ab0e86077c0018111212a05449cb885f0ad9000e35181110005077e35187430d76103cad781df0856163484a83cf0e56563a3a1c05100a6162a395c069007e00ec032886d10be0a24303873b0e3f17b412b442b84560a9c0f594f529c206ec0e591ad13990f3e431886910ca219c517958d13920c5c14791ad057e0dd41b986b9066604ac0ce827f09b208a48c541df8d4616142c1805103d650e40ef958f007e0a06857886c83bf28bc14a86072b8615ba0a8c55110a621544ff94f908fa08ac15381eb29ea1a0ca7081cb0d0d000e416874f104a41a4418870513c61f7c500860914221844316862b04ea10f4ae695c90b0a000c4e44111905a1d3c412906910621c144f186a30b1a16642c2805103d60bbc088958f008253c44294111852a0abc8fc40ab81420d442fa86c3105a1d3c412906910621c144f186bb0eb21a8c89586e110561d948be87e1000228c443888730ada53e4503822b054e56bc520958d0396273c0dc800385de47e2000c3510bea1b0c416874f104a41a4418870513c61cc441587d10fbe1fa430685930d1a578420b857921be18ac84a86b106360c74024828106e20004215842f28d206440c9822902a204440ef87430e5500061e780030002064c055871f10ae1c32931ca3110e221cc2b68a0693c709ec30995cb2b6a4c023acd26301420d442fa86c310561f4494091ab0eb214b4287850d15f61334a948faf062e0d7452d475986a217d4361882d0fbe209483491ab0eb220ac3e8859b2516178c4f186ff13bd4a2e1a885f50d8620ac3e8882d0fbe209483491ab0eb2166c37886a113c51d661a895cb0eb2053c8af5281a25602824f1c9e313ba164c84a526381420cc41b051f990621c14412906923f11d662fa94bb28de54042c68758a3f30c5c19a959b06e946ae4188705104a41a4415876522fb0c4c348829124da571c1ba512b86a217d47adc6c3104a37368349137220906be348930e814302840d78ce999d22e0a3fbc35f05ba1fda674c9b513660d6c1d88c4315b32b6441291371e3a300256cc9b513661b14360926106aa2b1e2fe8c630eaf2b1c9e18bca835f02840d78ce90a1a23b447786bb0ada563c59d80250aaa08ac2fe86c1105a20ac3f087d10eae1a8c1538ad914ee0c5ca948b5908fa1cec3418687039606e46e685e30b6937365a589f7016602a41778dcc95b323b4477958d29c22ddc0f590c30b222df23abc50d15b23d6c3ab8b7c99d333a45b24f5b8a960c4c7ad8a7722370d5488ac913209320ac3624f5b862633b441587d1294648b42c6928d16ed33a647688ef0d7625c45bb8f5b15b21a8cac68ce914ed3d868f98f1c9eb725c45bb8ce914ee33b494695a7105533b647688ef0d8249842fe8b7727862cea674c35512db25b43624971a4c225b641291371e3a2d2a2a6c3172a5106be05081af0a9a245e286837e8a9b15343fb953d05ba0c9c189953d06b64b54145896d1056245a4b6c691062625b41aa8ce9122525b6556847519da202a48bc7810f92245c1aa8372922f45f4556454d8a9a1fde1ad94c3014915362a682752a7a0b7418983270fed244e3488f608fef54f41ad913915121e0e1aa8f788a9b17f4360882b104a44dca9e835b25aa4104a61828b029e02941938f7b06261a44556835519da122a0d7c6e1035e0dfe1ad837e835f02841af80a506261b840d78a332442282489c94891f4906be1af80a50d220c4c36f86e1045a1aec28e8783105a20ac41288310f461f4489b870529461ad426c84db0fee0dcc1bc834d06aa065c48b81af0a9a44e20d7c1af033a167c489491792da536c0ab8f5b25ce5224900811929551fde1af80a506261a443c1882b0fa21ad426d84d9105a1e8c28e827504f209dc3fb91391227244c5d6891700b61eac22b927b17251fde13b82790dbe0d7c05283130f0620ac3e894a30b1a209489b882d0fd21f8436d85fd12e2029434887d10d6a136c26c95290d760d6c3fb832712da33a47b0c28d09151fde13a835b2afe0abc3fb49718bfa09dc13c827506be029434883130f0620ac3e886b509b61364a51858d2a52209489b882d0fd21f8436f86db0d760d341aa957f0fee25b68158aac8fef103c11694db2a72053c0ad81571ef625b44b88c0d186e1c2ca648399210230f42af87f70b0606a4a92478386be029418986df045a1aec7b082750d82498436285c50b7e17f41a68355035e41243a7878306f2065c2a6c6df014653ac2a6504984de02a4a758a949ec308b436092610d8a17f41aa9139035f2a24a9c8bbe814302840d789f90c2609ec7b088f511e617d4360882d0fbe18bc2b68b3d08822d327b0c1af1c3317d4487cb67062311d43608825226e474c5a6426d84f6184c1878378835f09b4286911706be09b40d788cd119e1c4a0d7c26d0a1a06bc18583108fb7057ca6d431182be536c88a430f831213bc2e8826e84db06bc136830f08ee209489b831089274644228431186b64104a61814f161e551457b430faa7a17d41858aaf0d82209489b953d2082053c88d426d845a06bc2fa86e10db61b7c1af826d161e279c13d86c1104a44dc1ad830f29b60d24532867f055a0d5489581971ec24b9c08c81072a9a05ec124919e861f11d446788cd029e056c0ab8f7b09ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd4400086f30d8a209483491f90e4e2ac495f8a36a35b430c1cc93868e4f000437991f91762311c00485fd06a21b14412906910561ec441687e1146e0894199866505160a5c14c82af0c060d748d68727187547e614a800890cf133484a8867091d46b60e8934f262a4aca6d7c7b10a92430c1cc880b0d56123a588c8310e0a20ac3e88373235a1aca0d7c351035d002658880010de600245b491f912fa25fc22e8daf2a5608b481980a3208e0d6c3f1842127da100caeb903aa3f30d545588daf9b5e536a819c35b1efd2c460048b11206546ae85493cb0b524a32819c0010de640cc53d83550d8a218e412913710c540ce00086f308ba23f447c80a327864d4c5bd958b23f24982588c00900021bcc58882a5235640cc36291f91041498e0c48ddea0670a941aa882113aa2a640a79032a3f3209489b814f256d46ae58882a5000220846d7c1571b5d40ceaa280a90f9e1f3439b882f03221b041b785c52ab136be1ac903308ba08b40519047118e53ec21084032b112c4600086f323560c9ca8e83691f0d0bce1b492d480130004379800905e62c4459f8bb1151a0d543628825226e0a94410814f18212c46179800900021bcc2fe86c110621c149108b6915620d545884cf1827a4462588d52b06ea0dcc0cb8275054a54ac301822d06b6208412c815b146e027c0578daf1efd0bce00480010de62c4459f8bb10d7e248c490829d2a7a536c0a78c110f9a20bc9308bc3209e0bccac64c11aa8a2e5a588c0010de617f4360882b0fa220b43ce87e1001248846238b6906b225f44bf829d0c0608b45888309209e30ec95a91d103760fd4a6c863728ed2c46116860306b21afc4be897f053a54a460886a92b1a30ec8e8922d07ea310431094768b9b17f43608825226e1732489d28d0c921e1a2e6c6dd1ef5002600086f3001254748fc86c5105620944188765226e1c141ba8b11179e2ec45768a8d0d22244c14685cd05ce061c2794b1180021bcca8e86c5104a44dc1938cf120562c42678c6c5105600043799225188e2ac46788912a44b570436251f986aa2ac49108a8c8013000437991ab170e2da459f8add0bfa0c4c34886c1105a20ac3ce87b10fa2528c35a83dd09b616342fe847511ee23ec157928d16f60e642cf92e328f612540618008a35b163413a8652a35700043798150a31742dc930517d884a55c4213411186a20a44088515fa08644162f38682a1d706ec11690ea94630e5451850438542410a855c6630fdd413e1ae915c9d4351f43414a318896104a503c4732b49198e2e786630665273e0e4802e939b0a7c912496f87b61c3248cc40f29e655bc1d58b7b07323f52465c39928e9219e2c6838f0ad5218e78e8b4e8adb053caa2426b8bea1b04416874f10561ec4412913710621c1413d86130fbe51bc31792b70ada0f6c23a878b1e3a40dc2e8826f04d602f40ff84510f521c3413681350eb304b4248456d80920114138415186d254f2000c0010de902861b4925c80030284000835102a215b428681df188515b60a883510d8a20b4412906922d6310c5268351044a572c199814f0cc655e45e585fd0a0a0fd43f7861f180105460a886e10a5a143c28683510d8a3f9c41284cd226e41a48828c0c879f0fdc3f74151852a0f3c0a8887710ea28cc1a8856d2b1e2824012903d105620943dd90690eb2053c281939908e2289c059868f099a128c42bc18d1bf11d6643b8875066a27441ae94e103923a847d882ef29aa559a215c399252d05461a882250d8a2094834833305320a5c14586630cca572c0a792bf10561ec44168295079e1e743f086a30d7605448af95790eb253cc28285fd0bb60fd42f687ef0c3e2a541ae956f23a22fd20a8c42b02a217e4393d0c30732167c24784950abe136c393475982a253cc28195790a0a19bc2428919122a2a24205802f06ba55dc0e4958505a505465d68aad06ba0542395c0a904e510ae4b78973155a563461b43cf86a21b1400180a4852b0d440efd16d0d890546ac095748157187c3f7400181420004055850d01c244ac51a40e186a217d436188310e0a20948348151105902ae055912b06a217d436188310e0a2094834882d02a221e443d8a3529e653e4012856d1416077c50d80b3088237e40c480e083bf282c43d88790d461aec19a89d32b1a0d7452283ab209d05463a789e281570d442fa86c3104a41a489b882b0156143c286815122d62c3a0a8c351052243042e785d1206e303c23995ce81570d442fa86c3105a1d3c3ef882520d220c438280ab13ce44ac1a885f50d8620b43a787df104a41a44188705015649b40a78291146a140c9cc84711452044634e9070815717d41a8822504f652ec309930128de09ac860837706e618bc02280b903fe232c098831f07b642aa001c3512355000605083510bea1b0c412916b105a1d3c83488310e0a278c41587d10002143c2868a1f2a52425418b858d0b320a52000c0a10eb2000c05583510bea1b0c412916b105a1d3c83488310e0a278c415876522fa166c000926281570d442fa86c3104a45ac416874f20d220c438289e3015614b4287850d1fce133450f40ab86a217d4361882d0fc256bc412916b0e9e41a4418870513c61a8c415876522fa1aec2cd8001148228c443888732b1a457c4e7814f0669000e35d80a10eb21a8c89586df0dc2) (ReplayFast.packedGroup 6 0x2fae5838f1d15e115365a9854d14e11de63bc8b5e962306b4202945d162230b45f5836106a247e2616c4e313e22d4c5a29047099a02a48f793110dc237725f5c351053a1a8c0d6840528ba138c30086230d76238461682251ca2053c8fd95cb0eea1dcc3b7874f0fa220c48de86c30b7e497437092fb099a54a49888309209e2faa988c0a91be94bee4a5958d1825497614e86a30d7616d440c84fb03aa4ae413980a917d53946300840511c21a8c31193bf0dc23a444144c2d89c628841ae84cd162b3f143708fae9623057c1a286e1277d25860af835f06892576239811091c301ac020803b00ca501c97d472f8fa21ec424886b5063a03fa395d1ad2459078e6ef8e6703163bc20d6c603055e188c0d6872f145a257c4b1895d12c24f0c26c8c2b16be17e4a66822506a21b0c583882d1056209441886a30fc21d3c3e890690e0a0ccc32f829703c616342c88c2d1e4e07545ef861f0e551cbe14a872f11c6237c9e194d5104a44dc3bccf1d16891cbe1ae86030c460a7c410913928d254f4a76828524021b8426c805f117621ac497832d06263942355c1552a8a1aacaac87cf06de1cdc83d46ab87fa1de226cc35d053e08b4a3b87e3039240ea0d6c35d0c06188c35d8b15099a06b44af8963174e301c2fe86a10d8220b43f081af160e51a4ac68b5f18560d441cc90c31f721abc3558339162106be5d385fd0d8220ac3e8882d0f3a1f843508313294616349468c2b073248b4616938f17be50e41fb8fb923a20d441168b5e835b2c5426d84d906ba180c15786230d7606bc16e86a328d255cc14a81ac86730f9c1d641ad88ea2cd44708b6b29aa17f41cc882d10561f843ce87b11b5e430c95a947b25c612540d680e30e5e167c9aa41afa4ba06bc19c81df15a50ce623a922502aa0ce2912d225166906bea6e81af24422cd20d7c475035d49761ae829f24ba53b4483c821029e4c4441291371ef613cc48383f528ed4c4636092610bfa2eca58ac35d0d762c544af8963174e17f4360882b0fa24a5c58386a328d256345af8c2b06a20e647e193711f712c5623a835d0d762c540cb93110d4651a4ab988fd06a21b1441588250f6244dc834849101f605fc0a795cb1ef6280a988c47506ba534c3d78d011f964c4457286c5105620943d8913709223dec07d814f02fd3f2e56986c51e8b487494b4b1588ea0d7435d8b150d4651a4ab988fd06a23f0c6948ee891fb2cd45b594d5073223f258ac47506ba188ca6987af1f863ba40a484ed291a01dc1f183ed243e3f2c57a9485000e3d147bf831316291ebe3d794dd86a22b4a3d7d297102a1ebc89f848f071e488c1a894d5a4c22daaa69c35d053e208492e814f2986205494b8ae529d22c4aa61c47521ee44fc88e84f48e031c0478e526d899a283219cc69105220ce493650a1aa4a4282a5ec0090df946768ce8f7ea9574cc4a3f8164a8d7560c21342bf891a0afaa34c22d294d4dfe348937ea6230a443489311252d503e14e810506460b529c7c6250b05398613d8e60a70f06ec07d82d8a6e30fa41d6531582aa5572966c27b25994c3e348831324714b36309862ea587010401f8572a55706841bc52398d6a48e440e52998d4212f240fc81f0e0a46c2056c0cd0159497611686bb24ba1b7ca9c4c51862e314294bc69125550b2e1da82caa33b4fb48ce51d7a3ae05926e4d54b0dc2372476d4727a6e230ba004c00100124a0439380010de62f3c94c9297170d4a8e0dd82c0a52f0d442fe86c1104a41a44168a51044a198c94b8c04a533000439386f3001226ec4de87128e4f002400087272503117493b51b380061b12576c4732b3d28361da84a08e4f00248d9872700021bcc5064a2b88e64a62506d39906a2180c515830906264a04416882b104a1f4483492a31242248c506952d174a2e5c5768225053a413c84a861f0cc62f0c2c885f917921fbc31083f510514a8e1a893990c0628ac940882520d220b418b85fd06620d9c3318fb106ba275454c8225252f187c1e7528186260c2481e91bd2a5a2bb45e190ab853a413a515c351250220b441588250fa241a4a948a2b174a2f7411285fd0c3e0fdc855528186a240f436191bd12462e945e184730d1e54a4837881f05160a3c3828a8d06e609d43c351f986ba3ec28d9c0010de61c9c1988367029e0d44362882520d2572c7d8833506ba27524bec45d12b3180448cc405084923f641587b1091d201e403882a8e4f002400087270a6253cc31a845d0c8e193421e86f306fe25f447c88fd169e17f41fb95bd0d822dec41683990f3a104a403c7d12a511c9e00492770012000437989190e4e25f481e882b10621f443828959062e201a4acca7b115a22bc3894807aa520dcc1ba8275032e201ca42858d0d7213242a0850b16ba25644ad8712900f17942f1873b16ba057c1ad880692fb2cfc49089230e251c9e1ae87269233002400086f3069a0d543938a7b115a22bc1d847278012000437994bf2a7a2cfc48c852d0a163f9c2668b5c8013000437991f9188e1c9c22e800912fa54ac5588a37051e18041a8822529764afca4e85bf0b821dd43b9827509161d3cae686890d1a46cc620497d8e4e000437991f908ba00241a8897d104a4a0451b497d92fa25fc8de93c318754a061a890692b96053c940528b822e120407c528181464d4cac547278012)) (q (ReplayFast.packedGroup 6 0x173c991426b90724b82008c003002209ac2fa839d21b24f421cecabb2bb628fa135c01100060e74958851717e2000c207826b0d164d9c92a902c84d730cc1358a3e97e31bdc1ac8fd0873b0d442fa839d12c7183ca5a401180060044617439d98663d845f842cfa9364142008c6a905ba026416784070166000c28b89630806178c2f680110c021bdc2078dff01460d6c89c8285050e36243f1903b006602dc03d81a903623d4c1ce845b27ae01e4793902702424704a099008873b193c80b932b25b60f4c7fe42cf81320b3c35f822d01460d6c89c93ff0c8a411a167c003185e000c0088601059e1aa49588359045a028ca6d91390fc6056c0ab8285050e07241ce851712c613648ec8639085246ac263439d809e045403c839d005d4ac65af925716e530be62c9257185d258e4c8925712c543ae27690eaa4bb19bc26350eb898212fc23f83c092bf3c547d3830f86e23dca167c3310133000c1b386f70a2e3fca008c98f24ae257a001c00301320044167830f162f138c62883270dfa33ec7d184cd153a2c5c57e401181320c3c008840500061bf4a2e90eb24ba057c976525d94e2576c4f850eb86a217d4361882d10562094418874f0fa241a438292fb13c6272a693c8152a512fb61d7938e861f000c04c82cf09c6305c2668ab7062e1bf451d8bed1f4602a498480b11bed0b3e88d801084db2d4c239830e8133000c37e801104da0b3c693911b21d61f6c2718b5315a61334189810f01323e8a875c7c521d646e60af8344a2371014a2e4d2784da349a875cb53168a1fcc5b650d78b26377613d90de9b031a8428886ec97d713347e34a1380e24cda136c01104da0cc4202800328ba0b3ca78904707ce0d84236953f14252c466fb818b1d01284e2718f891fd60c4c2668afc859f004420280030c120d7405194f1208e01041f3910d267211b40c2911f04a6017408185e9059e4da4241937884db000c37e4011800600445098c51064e1b34a5e8cfb162231441938cfb04da31445838aa7162f1a44146933506aa122c4154b1198a22adc88d8b169427000c58880110d9a52f45f585f50d82209489b8ddd2bb6284a5f5cb6f145b0d7c7f840119b0200445888a2d04db17d436088310e0a209489b882d0e9e11d45f58a13062609b495b4a2d945a2c1c5af9503205b231c6154f6fa1ae3c726c0cb111a4f1b3400194bd16de0a7c1ac8a3b17da541c259c0a91bf5004658886cd000652f467e8b5f00062dbc4f8861304f61a8c16e86bb0bea004436090df105616342cc85930fa22dac5b695292572482c9c784b316a533f61ac94ce962349741a8800303be0d446178bdf21d628b4416827b044a527a4c2c45b075123863e89094819f572c19a89ca81331e2474040038c46000c067823709c61aec04c898511c20c9c6288cfd1f46423c266894912962d4c0af902c91c3188c11b86bb259e23824c2c099019e188c00182370d761f6c470c4e316a627c45a284cd0152349c6fb871ba4be423a11bc511222102664c280cf080a517427183510006180431186270d76103c4708473099a1a3c6938fc7211e08ec11f823724be3cdc6c086511ede37dc10080c10132163438d90950eaa20541418b1101522a4a470c40511c2252c54e8a21297617e48a68c12930b033c202945d09c60d4400186010c4623844c284cd06ba3f1a4c2c351129628845e980a906ba20a48fd8dda8f5f1a8c375430f96a613343d78fca819f000c06784e3061e26141938c5119f63e8c2668a9d22362bf24c2c003019e0c3c30086230a261ba437786690cee0d841ac94e72a0a53348dc87cd105e49844c251b98a262fac78e914517a50c3e3518513228d033e00186010c461aec18792b126220c9c6288cfd23720d5454989cb14e244e405480cf1ba54ac692e830f800651e43008623256246e41a69477061e49841b094ed130b13644638984861f188c00192b10c0246e4a3b834d105a20ac41288310e9e1f4489b870517d60c4ca51858d0ca209d41bc8779142653b4a66847509e240dc2e4830ea99b258c26c5477a59e51dc47188df0f9a4f0c41794d4a373188c362882b104a20c43e891370e0a51dc5f58313294646e41b95477a59e1de2958c0030c460d440ef83510c022f7c51680a90c3e43ac416874f260209d432a835d23de376a875c95f12c646f49e18c2a985b0c5c239868f2a522054588d055069e0a3c506c6631011000e31190eb080a51740018c2d02be4ac2001d0eb080a517458886010c461aec1a888e1000646f436185c50b8253c482392410c8e2834147831706661dcc24594770d12160aa3bc7d1091654a43468c14941b226c8a68ab2800743ac588840528ba188c41588250f761f4483494f1208e000c920864725f6297450686a30b054bee18b92bf2a522882506ca9d15262ad423984cd0d1e2832875cb110c02188c97d90eb0d8a0d341aa8a71112e226c11680a324c21f8c9ff8ab3039640ec76153558152371a875cb11104a44dc87583551bb943ae58892fb262220ac3ae90eb10621c14412913718a23c74a508b44a1d72a9c5838b5f06aa43ac98d5311a6e21b149888825226e3c749aa5371869a0d54a348a70a6ab3f845a253119fc22d7a97dcb1124bb0d44728ce5123f320943624e51a0d245ac55392bf1459284e5168f1d142537765538f1d1525) (q (ReplayFast.packedGroup 6 0x2fac2668bd31471054e008896111b21af400186a32ae6054c215c00306a22d4c23984cd11f9054e37e91a50d461bc4008835d12c2236435e80032ae62ed451c91f502a620ac5a98b6b0f6211cc2154153844a0d7446c80110d7a000c3519573055e47d42fe882d1056209441887e10f6241a438295cb0666199432f8299052e1e2c3958983182613340a9872e8e571f443d88bb721861caca94837506e6163460a930d1cb128e651091f51472201a5dac00317362ecc23984cd0d1e46f441587bb0fa242542c6859109422fb45da51a580220d7437e860312c2236435e80030d4655cc3708cff234a43f41a88b6b168a47d41fb91b2a1fb0d4459a4cff89c633fc7d784cd17362d4c5108bd397a647d42fe822507ee187c87e48d980222364991c2370bc65172960cfc71fa61abc7c151b3905a187c04c49cf86a22daa46cc01106ba2f7c37e86030d4614444b089cf2582057423e829d28ba53cc2f6835127ea238c46c94f9039246ca8d2c35113e1273e00180110d7a1a8cab9896126460d7499448d98a2211f4351829d11b213048d28053022e273a99bc5ed0812102c9fa802e947328e48fa85fd176e20aa994c51128ba40a4a99814f23ea3ee4412839920d22dacae58a38a6472cd45018bb30a9208941a891bd0bf220b44129069066e053c8cf83f501562e32988c5e3233d2ade55b8441152548de35086829b030d846c04af195e2531c5a2472fa46e1cba97dc041007a3e7a960d22500214ac6350851106c21bc291bc721091e0e440094c078e964a12378c6ed180e1bc2912c511205146ce2f694f503720be426383e323814696288847d0d4623642608053022e0be40dc802ea33f11f42888508a0cb17b42834e5186be2f7a619c03f007a0b625f5c4e317d62d4a615c3130522469260dc6a12751301e31186fc97bf360428886fd0c4616d25dbc30907321e343d892b5218606ec35782d101f6125a483c4e317d6306a008c90700222c1e2fe92c6920f394400841afa6523dea008c1af06b60042393c6770de115ae310856a835f06bc39386f715760d547e64727802251a41938c511f4e3e1c3708fa4835f241c00885cd0022000c4838c330bfa1b0441587d128d22c1c18994a32a52163460381af251a180c3938c2a920f241c001834d0d8a209489b8ba71e3a2e32483c003177600444838a83062e2a0c1aa8fb120ca3dfa483c0031776004414f8003174e2414a6d9469029e2b94a61869106262054359858d251a2ecc9168599176a2edc3128603120d02663ce87e10a9217ecace91d080232f7c04c801100062cd43459049a26a1b3a2b5c5a9292a15aa278c155258213c25efc0990d1639448248bdea2ff17f441350498d161b4c0aa87d897bf0d442fe86590c362f7a728c0030d1649545d34bf1a70e125258dd381075a0f9c327409981320d741a68003163648945af4b1b869a394204cc09916e61bdc3bcc3511f99026604c8779064e31447bf898f86a20d5453847798ef20d449b847799ca21b1441291370ef106b62fe94ba813302640d694bd131d06b60d6898f86c23fc204cd049297a412435d86a300060264ab98ff116363e9c19182f105de3a147a88bf10016198403880cd1ee653446fd902504c2263a5f8cf1517e20dbc7b99201246d412604c86230d761a8c0019573035a3d043018d3116363e9c1788e8520923c541b78f73233e48da824c00b01b24f9a5f8ceb9030e3c5258dc36d06d63c547b9866100ea04140a483ad113738c480e848d1ff502667e681ad0df9004630e89f080072fc404c801100060d34116860927ea0d341aa889b076100465f8800316361a2c1aa9255154d000e0088bf118a20c9c00186f71f060d6c04c4b1b80222fc41938c5100061bdc67d8abb163630cc348828d06aa11d440590489d03126426684e31f452fc604c80110006054204cc01100061bdc04c8499099a138c8bf40999d020044001809923662fc45a951b38d162fc457e905385220d4475ad493298d2fc6345847d17e13a060018b730006004458d8d2786a246ca51dd4011025283669390551419263e51d859914712526412903127a11ce63538f268023000c0089053054a25244c780030e72133437b84e3203e14544c8c15f10411ce654e831706aa1ce4a50498f8dee138c60d8abb099a0c5c1aa8feb1f463f1c984800b05e20cf47888e81030e3ad24a4d05300061bdc008898f0d16138c97d894912961d6c92a8c06931f000c37b84e31322263c60d84cd0eb6145480f505380061bdc00884e320a646ac95892fb899a146480f52b1953a09ac5a951ab98362dcc6168abaa0a7000c37b801109c60d9c7f584cd16a640b61a88ffd86ba3eda79ec14f1b131014a334c2fa6ca2092333d13f0d89004600186a9002211f4333868b17e3416c0af86d3106e44fc82a814f080a1bdc82380d106ce378c9658b45015227c23bec35120a5199e3338c59131e416c0ae81591322438c0af8b73029e1af42fa8351247a1b0c145828f105a1a0c55d87e10d0a313cac993728ccf1af482d814f02be2dcc3338abb062e0d3c14783350ee61d7415e81bb20d21df43b788310c020dcc13a898f13221af48de8c4f01463cf48a64667a572313c1a891bd104a41a4ae58a3e84d71a2c135439d873a199c405876f10724e4a135c317051e0d3c135848b073b) (ReplayFast.packedGroup 6 0x412e1a8904aa5f34a5c40a904ba0aa44fc82590c0a11f1af484752ef854e53d273fc6bf1cfd462601b9188a58714342ea85db25834e0c33a8500a223143c88849cf87da119a405c475139e1b242e085c310161f2481b52b98d3e4e3a95ac45d084a10849a3840328864eda958c45d0ca94a86300864f28b61952728c45d17be14fc0d18e50a50f1434929528386c21bb28cec0752339486e31193b68b4b1a7c2d2938e957f164c2c88abe852f1a7c14b48678f621f4443351b3a38251728aed15d24c146961cc91a4853355fc35e8298a35b16a42b751ab80da119a8aec59122b9469621f9474a33b01b42345173a2e646da8bfc611088e18aa3a8c7a50ea1457690e902ea24b49849d294c8a1ff028c12950eb8de643aa87ec43d2b9143ae2879388a1c30894199481f86a2207a83ec5f72249207e189881f1fb10af61a782bc9ab70d446ad50498b1a40fa7ecc4d5252d3f2e21e86529f8f111c3174fbba1c214821e7c5fd079d3ad622e938a9d03178c2134ab395661dca72cc44d14f93946274860108ba0fc41f49535276d1f1e3e390572981384e18982e69ab71a4467f4d0589aa000a67fc2911d69313e609814b0a8530be2ed85e30ca1304e2a180050a892fb61648184801f18b4315800f0d612fae07495268b0f18842c34bdf88ba15125e9c3af08652ede04e840708492ed6116939c97671a942604b6b81524ab25a9d311046d2c5ea4986588b8f11d42e34b1581f60b42578d1fb1bf50406080814c900f188440385a90d4a429c79348fd8c0619422e3c8fd0b82171c61786c086f74a6c3dd837a8b130ebc2c6858885330a648a64ad38c4a1a7cabd4ab78456521a559c75d05792a762a4928324c12a4e020803b084d28fe977882a947319bc2804a0d87c2119a501c78f286d033e1fe80ce939f20ac412880b226e4a824c3d35d023d260ea8887bc92c347d486790a2900f17fc403494b8c1e5292495c2250e5d241e10981f291fb2024405883710564112433c47310cd02661fb809891b310f4a7f48bb8c421a9c0cf4899851e1a2c30e82252641225623e92f890d717ec95a90c303761634a408650900f16a4328472f8c3e0fdc87f471b8d7a347438d8df28e43055483e903481570ff4055454d8bca09621b1c60304ad0c76340842b0812142218cc4db06321ad218dd4f329ee1402167c15d08161422165c60304b10a662f2911e852f067c3e4426d833e20aa0d6c6232299067e34784cd08e61eec3e884a1033e42520a9c353059d033e1da921a80270a3c9419362802305fc0c2808302c9000e0678013000600440af835b02a5058e55b8a8282a708b41b48346819f000c00882a51321004e0a98013019e0c9c62881630dfa2c5c7408c1682c7180c3118003045a00440af835b26b220849fa828b0cfe0ab4761840908164cdca7188bb10d6252c4c3892f0d2211cc0ee86190595033e7f080028027000c0088e5102be004c2ed919e80271a84288822d02be0d6c9ac919f1042058c9fa8409055a09b487940038006004c59a81ad02a647d490e854c8027004c46c81ad02a62c1c8d54013835a0d440098297051e0a6418d92bf019e288218dc76f106247d214cc003173611cc3478a0c852f054c0018a83153a033e40391f48027054c1a881ad09c6000c184831b063a0c5c44a88991506272c54e91f508e61334347882d1056209483887e10f621f448348299052e49cc8d68491212a033c1c7839507222acc2c686070ade0d8c125824101fe1c8439280130e1e01f413c8d5a86c72c5496041ad835a1cbc0a9832714e20c5c47e83631f0d23f600885110d42054c0d68a710e5e2b4c1468691062e000c59a847d06aa47d47e5882b09924df2397c1ad00062cd44f8872f16e6238e345861d2091237e89f91f48e5f004428881ad13e21aa40a98a71062e000c59a88df11c611f435e8bdf06aa47d441894a90e0a2dbc1b9860304ea1cbc28085ed0bce1024205842b0d061a1c81494f902e2072c12b41ad86a206b2215c2a72b6d06b621588d902a623f413581ad147d23f64e5917f157523660a98003177609ac541442b86a20044288815311b210ac14785fd247a053c81448d982a6000c54182cf14051cbe18b919d0d524a64260943905e242b4709442b939608948fa85fd104a41a40678663029e467c1fa92871525054e00887db02a509b6a718063009e017c875415384da054c21594dd0d22000c87e872f16e647d42fe882520621b3c30d8af08e5f0d44215437b90724482136c15308560dec1a8826c8857054c1ae842b0dee1cae1b28fb68857054c1ae837b00060d8467f437b80224ac40a9c0110fb6004435e80030e56054c215835d053a55cc8ae9223251a181cab7868525861a9c1908323073e16ec0108079050e1e1a0a9c0030e5643f400886bd0d5211f495c89cf073212641ae81530dee52fc7ec943907564e041d68fdf004e0dec7fa807107920fa41f3804b0b3e16440578feb1fca0eec6f184db017a1e3c217892b0e111cae1ae81530dee000c39584e3120e3f1c34584cd173617f4954472b86ba054c00886bd08fa1aa495c80030e561aa4008847d0dee3edc39783991f7650e49c083ad07d2130c17892c08e5f2c1c627472b97762ecc59a85f9104e280a0a9c8d900221af400186a32ae60d744b081530856138c6828fc7176a)))) (q (q (ReplayFast.packedGroup 6 0x259420094db045a30dc0ab94fa901f075440742c7819e0b1c986870186ce3fc2163c0cf0d0a288c63089a1133e105c00182c718ca1c0441291370eb630ec78e8bf88e0326844cf91f50d8a2f0c301834d0a53561c26c4417819e288c342851d09aa1bdc20b8b6d1406267c4d08c650a522dec5be86c5069a0ec461d81a10e022fe2294c4d50d1a0d44362882b105e20c43e887030e0a40bc2c681a10a5223641bb4a0394461a1406784170d1a13549788a3b106e1ad489f86c511d30db453a45798ce2264220bc67118c21a2c30e925524d230d44c888ea8803186434686cf106e44fc41d87df0bea164caf086c303af0dac316400f8c321a342a584750bea164c20b8b6d0d82437c244804903ae136c416882b04be1fa43ef80ab0fde1ec43e885790c5610043c58a03001d1c6e13a90cc819f1b34067800900061c6c0d086cd00124eec001471b8d9a033c004800309aa1bf43118a230e3608941a886c51056209441788310fa241a438187050666197c817858d034214a41bb843d04ea521238dc6cd019e002400184d50dfa188c511868511d22bc45b58511168e138c05491eb0e362cda5b5c0030d0a19bc9298b3723ea20b43d191c9168d2bc68dc86e10ce219bc1ac815f069217b42844a2da43a47d2474c68516c225944b386230c06029c5848fd9102a44fc8fa84d91751033e5118685019e000c26a8b810f4228b44748af116c220049878b0895e3188c11b84e30006135480e4a2d89aa17d45b690230d8230d4288882f183a1c0c0d092ea91d32ddc5fa80a915e2536a3d0c4d5248d033e5118685019e23a451682c717c243ac400920f0f422dac11283510e412dae5aa8b47076a2daa5f0cbf51e3a1f3c3e6876f105e4b4c0538b76945b1a1451180cf11d218642a586850cd20b1c5f08a2d17e52f86342822506a21b1441685e1186e2f841e78ba919fb028c62ec60925692fce5b08b771673188c9c148e997e623a42f08c3491d311d478e87cf0f9a4ebc3b7882f0bea1b149698c5d100223a2067ca230d0a19c40678b1d17e6349c05488eb06b2541c6fd40cf8cd2288c0679147058e02940ee83131f5648447a942c78c32435a067ca230c321a14338850f0a1a033c69381dd06262ce45b08be118120d6416380a9021e541ca844b3988ea483c3a587b925362f540548a41a75e17141394a238d0a2ce40018a41148e00243428a2313c233f44f983510bc2077c51745e18cde19a428685e12705288e3428a1510de21b469389f30eb628bc23a8f1d0f924ebc3dd85f52536290c8758a22858f43bc1638f8896eb0d747e940cf963a2c2457980cf15fd29063428b3900062904342868b24aa441c5178839106e1eec89f91f5140a4e5c5118a1508e649b259cc68509aa2dd45208a470d1a2ce2934c3510d9e48e686786c4a41328ec7ec4b758d0a290426a86850d1a2db45ba8a430c4613549349209061248e2934c35f13e6491e1a881a124d148263388669060204245c08a2f1836288c8a2c1a109cd2e0626a81a122f12dfe25784e296eb2dd45bed209105d2dd626a8b6d0d0a47d436086c50be20d34a768351148621bc50289f30c4613625b6c68d0bea164c9d644178bea105c9d286c0943b18443098a1c96c7189c37a4b57905a1f7ca374b498d9a002259cc1a1248d29d626a868b248d23ae5be8b5713ea2db40d09443167223a43628825206229d44758b6294eb1014a2e8b49225e2e02475d3bb16fd23a64fa8b6d0342510c59c88e911d60d5453a93c316ea4984412913728b617e493b843d27e92df64fa8b6d0342510c59c847309964bac91387d716c61ec4ac9848e93eb4e4c1a6947916fa17d4a3b8b5713ea002434a9443167249545b191450d9e20ec3ef88e911d649dca788609087a14c422c862f29e653e413a83a904565652a3cd47716ae27d4004869528862ce492a928116c54e4ea3b8b5713ea002434a9443167249545b191450cb217d49408b7ca28b186c5a44ad7a4ee53c49e195d293eb51dc5ab944316722b5c5c0869524aa2d8c5a490a310761f7c93b843d08ba2df42fa92cd13e92b5ea3b8b5728862ce4a3c8b63250e14342429393023e451456b5479a8ee2d5c23994431672483c40a8b49275e17c42fa8b7d08ba188c327858d212a2dfaa3bd44316724e5c5b1847528ee2e048758b4916fa17d49d75477a8862ce49cb8b63241e20dc8978b48a88747d441291372886516e5b18f1d1691510e8fa882f0e0620948188b49225e2e048318b6d0012143481150638342418aa1bc27b20f950d621e9276a80344d441e86d30f9a197436b53f58d821e7c292518d8c0646329f7d0dd259943963ec90e4a75310bc73d539d88ba10829c9c6a3228e27d45be8b49015209ec6ff91691ee94e3e1f79434a71337fc0c58e88a70f0c5c3595381887e417a9bec69521a94dce22385f50a421e7c360537184f60dda9b4c6d526cb483c41b53398c1e1b5299bc405233d12262fa848921294ca63d1843aa22b07e49f741ab8356504a67dc6010ca6194422e86f6915f4c34457834d05ba0c9c1898d2719f60d6c88a8a7a915f4c3416e832706263e0c1aa88aea61b002437b48af85ba0c9c18988af000600247d348af9a4e29ec45788ad1fb2205487b83b1261a2ac2990c31323614c4621e8526a61b3c7454c51d388f6474a958c6012561) (ReplayFast.packedGroup 6 0x6445a689770fb62f9a0c8c97710d619c40c88c3113222dc20c8c977019e17e4930882d105e1e7438191a503222d9c59e866f03424bac4854191819e17e4930882d0f3a46944128731145e068405486dd032128be505818f0c02033c930882f0e0625dc31181a125d628d4337866d145214447828c1a92ef25dc502ca23019d25de067897722da49824bbcb4d019e11d4a6d9261029e4dea435c0cf031e19a431186f3270643ac3428671145e25dc5f3835d10d62d9c400950729b642945024a2fa1d61bcc5118bdb19fa47c45ca4a238bf23dba50ad2131e3928163018359181e25ec5f38a35161e14a4054810f175e2c6c1cc8d9290d721ac3c6882b0bf245d2435c6030bf215248e78a35175e187c11283f710d60ca413a8c0694071bcc59c498388ba151a227c473089d125623a83990929113e265848e84fb260c252426f84fa113c317418f819e09bc2f986c1031e09bc4fac60f2495278e95e8a3492cb0d444fa48d9906e44fc4074339a57a286a137cc0104de2094818833884df09bc62189b51366033c8de875b06a22e0a19cd12f031d09be0c780cf0bf23dbc9078c01106e4ce20c7c0cf0cde063c19c826f12ca2fbc9438be724c2209489b88d892cb09bc06785f9031e147437e896493431e7c975496583421b048118825105e44dc38192eb17b614445f388d9a56e45ac0a794db169915b62b694da84df033c2fc88d904de3dbc621426f84de23645c189650671236613780cf0bf20ce40c7866f11b226849438b7111ce242e4858b5a934317e47b78b6692cb19bc93a48d9819e259419c80cf0bf219bc7b7927512f625dc46c8c3092cb17e44b2490b8a22494a137c0cf0bf20ce40c785490cde242c1378c57250e310c5268f1d07fa187c8cc426f819e18444d080a9044a0d4413d91bd221e09ba4d0c90b019e17e419c818f0cde3dbc51e92871469242e06785f91216259622391309217293406783390bf208941a881a10e424fd4a1a8c4291cf111c360879f20bd1fae34c87ea8f374fbc8fa47999426198e06d8468867352f44738663031e033c34287990f362ebc1cc844d1ff60ce480a479ba4c220bc381882d0f3a1f8428e85f908ca1e6c5ca8447202e417c2888ba28f370e6422690c3234a3fdc2c6858f27964ae45fe479991ce033c2fc818f12162ee41cc8bef2ba2184422083f70f361e643c69163218616342c7896518a5242e0c788e70cc6033c2fc890b17ce2ebc308844107ee0e64a3a879b0f321e348b190c30b1a163c61f896597a64ae2485c5e1031d239e33180cf0bf2063c5e58c43101e20b43ce94bd180246942f08c56901f49840674663819e462c81592b7029e0554a6d8b3c831f033c3318b87031e203c62348d986b214a2407cc6f0be61b74af1418f8cc62e1c3379275019e2f3c1cc8c6f0be647d4416879d031d1e86861919b0d91198e63780cf06a246f4416882510621d3c834870513c629420c7d5d1180902ae2a480ab105a4982067c80f104a033c34287a1031e2c843378c67014e2de4522835120d20894ae58663029e236481a8c3891b3416c5e085fd0e5e2fda407c0cf0d0a1e84633818f16421b141a880a716f11e8634280cf0ce21e845bc8a450c3a26449b48c388f431a140678351148a187411286d18da247e22bcc69724a9063e34280cf13362674338866f0cd215e43d0834d2a7a536c4c8814f187218fca618bc10e661f5441b85290c12313426c912103424754633818f25d6132437381090982307a3d0c0cf0d0a15e43628825226e266c4ce8bf71e3a1d6c61c45898d2e33fa2bcc685019e2de41a886c5104a41a48db8a44882f0d448a595ca819f105c06780030af21b042df86c50d16135453a86cf10721f449dc40cf819e15e64129031082e1a2c34286cf0c364bc450a40cf882e47d406786850cd215e43d0835d0d1623645028b8f01524af441c87bb0fa216244078b368b13242448594e129f2142c5ce8473099a42542c484a091b349dca78956508b2117c02093cb07520084ac380790b16084c2c147a18af2105c34592550d0a28bc20b86cd11b115e620b91f50d161a143388359132249544b28967175214a63048528882f033c20b857900061e84004920a8b7b0f9410c85bc8f431e8420b8579000614342878669019e18943a1868511ce30245b08965033e20ac8fa86c1175217c426c48e78f4215e400184170a1e19a406786250e861a1423a88e716aa25345ea93af0be217f426c8b9c91cf19a4918819f0b8620ac36047a18af2000c20b850d0a1e033c3128685052a19a4604819f10560d4436245798d0a033c20b85791702239c3d084d50c4a19a45a38b6123d6144459b8b55033e1f5ca1a852091cf2e042bc84d50d0a19bc47387a1168e47ac9298b3691cf13549238b608af3135420b86850af206848bc85230fae1f4494b80a71611105e3428417261a26844cf8671148e0d9c1ac899129b630ec0a7863f178644e4304920109b22fe4ac380a90a2e37fa31fcf7b216e47d220bc685082e54f45bd4417a61a40b2200c63f0bdd0b1e3e587a32559033e20082c71446105c00180cf11b30d9c342868b25e220dc89f91f524aa19bc362835116c22cdc47388e5168e416c05491fb15ae378a200c2c70d16288c9788837227e47d441c87d1082e000c34283590af2495461a8ba912ce)) (q (ReplayFast.packedGroup 6 0x20445cb44958562025419c80cf24c220b441287e1226e430c5d88f1d172d11e634693aa8563033c0c78339012a0d741588685261a33f2158cd05000617e4360882d10561f843d887d129fa40bc35c81bb0cba0c2458a849081cb180422e8405083d02ae4bb90c2812b063c0678599067202540558bcd1196300a04ac339055e033c0c782b1015611e45b585f908ea0e648fa863f105a20ac3f0879d0f6236bca3d92e3092a123c07280c300fa04bc07f87250e32025223cc59f0b2216741578bc9135a26a41cc84750bf247d431f882d10561f843ce87b11b5e51ec9718495091e0394061812f23c90ac6067818f0b220ce41588bff019e063c2c8833901560ac44658bc8856311e415880ab16d60ce44658be88563188415888d90cd218842c687431e4e02ac5b58339031e232c4a18b4f1a4e571457c42b181562dac06786690672063c28582b111962f7223cc6850cd218842c68583279602ac5b580cf07321bdc7fd40ab819e17e40c785910b1a0ce423c8497186e02ac6208621187e1b0441787030dee3152525c5ed083d15b65e98524815730dc067818f0b220ce4623862117fe292c2fc92610156209411291370ada23aa623c18f0b1a125c61b80cf24c220bc3818c4718ab18049db864f000634149884c4786724c3261fc009276d30de067818f0b320ce423c8c45140a300a61ad261182348747ec4497892e063c0d08002892f033c0c785990672125c23c8c4524c2301e4129137149f3c746014497892e163434286690c4211742c193cb24b1125e23c80cf031e164419c8c4123163c745ff4479831e033c2c885990672293c6359281019e17e40c785910672293c62a86c1105e1c0c41587d10f623414603859918d618044d489ad080a167c2ce82af0a4210f4063841f071e51cc2478497026211e48f24c07831e033c19c8591149e17e46038c551a0a499c3604c07831e033c2cc83390b22293c9408c6a949f19bc82d814f0672063c06785990cd2163460385830c42293c2fc866f24ea105c5c24c078d0a4f2ca7845978d1e165a158c4cd0d1e0ac2465c685019e17e4930882d0f3a232c207839906724c347fd93cb07560eb4803802700e210bc0578dfa971f48743614b6b867209b45b58b3f261a0d441b38ffc84db033c2fc86690c4a2dac19c818f17fa000c6038b8f0c4a2ccc5fc8351173209b43614c0796d6033c9308825226e3c748b58b2e866f0d4419b4bfd831e13540678bf3a47649825c7c00927052df65a487c496d7536c5b5833916fa053c5b580cf23160ce46084b7d82be2ec25b5c0cf16fa2dac9308825226e2e3c95b4b6b8c4a033c19c818f0cd22fcc930882f0e062dac5fcc50f17ef00243744bf386be2df4312818f019e19b45f9926113fe2b844129503226e11145d04b7d831e033c5be835f0fb62f525f9c18f0c4a033c3348be184da49825eaca0115c60c4ca818bad24c220ac3e88fd92a52000c8758b9896fb18940c780cf0cd2166c930882b105e067c38191b916f92f4e3cf9260971f053c1a24b7d9732143c5b5c003167334148ea4af18ed62cba3fcc5910ff1291e2668a45873247d49249272945f16449ca471b8c423c9c67d81d50e35278e63a94a2939b25249b391bc937b56bc4bbd19b23e9075e3ef81d6923f080ca7e47318d161cc2485c0a32b06411a46cc66f0ed521ae2fc92c6901f2cec9cb8b588ef3186c30e89ea8ed7057c83289cc8e630d4495391bc8e1f09d4958470b8fa23f620f2d3dd03c90ce646c92e1031f063c06785f90d822094818833883234af44fc418f831e14740c88671101e209489b8c051e3a311c37b835d13221de45c3418f819e063c41b913f24c1063e19c818e8cd740dc3e6883c867344bc19c44f1904a40c44f144138d2a4bc20d7c825147a40c495e418f882606444dd89bd170e063c3ad8c46831f104c0c88b8718b626f44dd80cf0bf2063c27886c9069a180c11694db0a52053c5e783f9035d13c60c88825226e3c7460244458c06536c761814f07ea13ca209c191019e17e41a88413088a3d6c62344c58daa1b4c2e59166888b033c1a891bd104a41a481885f906a211142e586d4888b42d4199861b0cca13c45f3441386a2064406791bd104a40c42098a51225e286a209c0cf06a246f44129069032217e42a4866f044a209cae5814f20b62f3c3978c048323033c435819108260d448de8825147a41a40c8886b0826033c4bb8c3106a217e42a4866f044a572c0a7905b17721cbc5f74413819e06441a891bd105a1e744bb85f9082611145d791a517cd1116067819112ee104c4ba8979031e188c157860117ce0d448de88310e0a06841ba8377040e09d44178703104a41a441687e10a4a491c21e84450892135c329870b0e1e1634840876b29fa0c7c26290c0882706441a880cf237a20c438281a106ee09d44129069105a1e740c78623055e19b433587311216053cae583370442423c30185ef0826282a485c351237a20c438281a106ea0ddc1038275105e1c0c416879d0fc2188c2fc9337233e176c209891b123e2e542929247087a111422484d70ca61c2c387858d21021daca7e84c529960c7a209c3f50bb617e41cc87a1082616347e5473183220d4406791bd034220bc38192eb105a1e7441285f90cde1cc40a7905b174646945ed4731a0d21b76ae58a288323) (q (ReplayFast.packedGroup 6 0xe4c071812d0b223c7423984a10f220ee2136c10f09cd025619c83cf092e063c04c84cd0d1e033c04a85f9148a2e442c886b1102a105c89f9174812b063c04c84cd012a033c522826c892f063c04a866f250e203a20bc18f013213340678a450cde2bc21e7c669012a0f3c0c78099019e18945f043cf831e026426680cf079e2fcc00143cf86722f8c0c780990d1e133406785910d62205489f83390bf22914361834d124e24a45c583510a522d0a19cc18f01321334239868f012a033c3378669092e000c24a8a4506721eec3e884a10d624e6c1d7858d25720f3c20b8c3d0de6486a1e7ca03250e2f1219cc0cf031e026424b8003012a0ce43378669079e143428085e317ed0f3e06785f9031e026424b800310561b0c26684950a422594067818f0132133424b8003092a17e44b58969148a105c1e786c28a43033c0c78099099a125c0018495148a105c2fc882b0d860d3404a86690c4a1d0c5be852106be53b42944521831e033c04c8497000617e441586c306a20ce400484cd092a291420b87ff0d0a33f45b2859928de27ba24bc4cd17e5105e04a826d17550266067818f01321c3a0dfc62306c2306a07fcefb03e5026604a80990a1e43ac07f83390cd206fca5e9282837f033c9308825226e20b43ef80950132143c87581bf01fe0ce40c7866f297a540490580a5224a2fec78e876b187902660c7885b0cd2025429080cf0132280c20b44458c3e02a4a474099888a033c930882b0fa220b442d80950a42125c31181bf01fe063c61a94a30006163437993b706b22f443018bd50c3e0262222c0cf24c2209489b80950a42125c311866d0889216e06780ff0cd20254290818f24c2209441791370e06481c0018a0315f63c745774497819e063c334809501fe06fc290885b00064984412906910561f443d88417159e089424b8b0109c634141a883330cca197c247902f0ab2163479391011e6e3cb43708f3490b70d84465452181fe063c290885b13522c0a290c52110b7033c0c781bf0c26216a290c0cf0cde1dac5ec8a23181912ae6e98e5d03163b921e7c34d0a5106fe07f8095031e033c33488d9037e0f3c4ee8c350006280c4bb8a0e879f025433491470c46063c067823724c212ac4128691226e0f3c4ef44aba1d634140019261092e20ac41787d10e0640bc290858d087a407432b84ab22d24ae48038dfb085e285a4d6cd05248d25de5118a1e837f23640df80ff12ee289a4d4cd2716b125de0c789770006033c61a89e492ef02540c780cf0cde143c50c920b149216440558a0514124a1c51948d98672002446c4417986a000a158cd2713dd06fe3138095067252f446c85e1031e033c2cc8095137a105c19c88d9037e18442f980ff0cd2287c5fc89df0d22349c18989ef1efa4e441ab81bb056106fe33781be91b3063c407c0cf0e1f000c6828bf2882f033c9308825226e20ac3e8818f0b32528c07f83cf9e3a276a07fc0950672063c067868517fa000c46c835f01fe00241e784170c4e16644078a230e1d203e19c80090bc20252387ca1f13de143c1a8920b0b662dd220bc3cf031e2ff400180ff012a19a45028417140643ac50f44178672002404a85e114650f3e07f80cf144625dc0c78bfd00060ce400480ff019e025446c835f0d0a19a41e7850f21d62fe490585d50bc616cc20b8c3d015216440558e01175a47bc5db80b2882f43ac2fc919f029e105c40788eb0b2202aa1e7c977031e2ff40018339001203fc04a88d906be033c2f0861f0a922d44606822506a2188c05491bd105a1d3c1e793010e1e2e624bbc0ff0c3e063c067885b8b323772390c049222903fe0c78bfd0006236404a835f01fe0ce40048a0f168208941a887210bc22f4207fc095067219bc334850f21d62fe42f180ff14322d2c11283510e4214045f240ff8cd20ce404a8bf90c16063c06782af0cde16644de80ff1bba06fe508928713f903fe2cc847524c2437c416882b04f61f843ef87b10fa2216c0df80fe8d57089435548d9831e2ff40018339001219a404a818f17fa000c46580cf0d0a1bb43e2850f0a1a16cc46c8c0b0b223fd246cc0cf012a063c5fe80030cd21bb428787c51196288c5078bd9001e2f5a465c6f31e810e5e1cb859d0ab51ede311914e8eb30d7487f473d86a24be2399c59110211c961a883fd02aa41e491e47198c124342163c2c709ed15ee0aa83fd20f61ccc87b905509ee19948b844958d1e0ed430b8a2e84670d0411942c78f9e1cdc0ca42b184ea5202100c0a9058e3c7204ac0cf24c20ac404a8339031e20ac412882f0fa244dc3819095092a08042bd8b3918b1080638c820089b734a478d4201892a033c2fc8095105a1f7c316862b04ea43f207fc5f90c5a18ac06494fd0402156c1cb803701561c343d4845109aa03fa0dfc4db0eb21ae207fc5f90c5a18ac06494fd0402156c1cb8037289a1c44392873d037e124400680fe8e330ce450e457b8672309c9cb8a4f1889125606785f9012a20b43f0855b072e53f441587d10fbe1fa405582b10672063c1578bcd16d62f24346860d21d21ac4316862b03f2136c06491888563025406780ab019e0ac419c818f16d62f2424b8003092a209493044978d1a457224ac7b7031e0ce41588b6b17921a3424a8095092e2e9428587b712462484a7c8b970c2e15ec0ea94e0892f) (ReplayFast.packedGroup 6 0x88c594810f252a09c413480a9180109c60538c6f066e2e0c1118b2904ee310c0ea81dd18d21a7c312858b18020ebc1004269814e088c594827104d209d41d987c90f9e1d9439b82e906e2064a1d9c0a704ee310c8159139179509c605382771886483c3a5422386be088a134c2710b9609a21a5cc010696029c19b8b8318de293428786a104ee310c054861f00121bb4905835f18d22ca40ee8f1d0f961d3c520434b814e09dc23a8c42866f029c13b8c43149a300423a86aa84f30c9c7c4427784ee31bc13c850b18020cdc5c189b513661c4a19bcc250c361a54367883706a244fc4da89b320e61b2414785f9158d0a4e97785650b0909e681186f504ef1b3400482771802178c28693832646482c33a86a3184a31a47aa850316520ed4852810f1ce109de28694f30d9a1cec2828c250012482c6008c69078e0ed45268c0123f647a2111c6a30d9a26c419b83c318021f2c3e78c250e9e1e8c3f487370a122e0c152868503aa03fc634859b149a143430f8c43015249ec13892ad04e609e413b83cd07660884113822321660a4c1a545098d9a0cdc3e6882f0f9e1dbc28483510aae4132342c3c30d9a1a8c152881900124bb21e1c6a30d9a143c1e145f18312378221cd12f18010cde637843917060cdc28485578a1a05546214509878631ba19bc33718dd10e66379041029e0cde19b83c380121bb219bc50f0a1a30946218c0108f6550a0edd10721ce200a0d6c3e1078503fe34c80fe814f1c9461886bd131a262c2ab81db014e17c42fc85f5189a06b462b40a783b6029c3878ab8814f029c3c38b7083b7029c5b88bb90bfa076c3c38ab883b72ee40ed814f23ea28f44129069066d076e1ae81db0aae029c5b884390dc20d447d844f5812a1af42f3840b1d4110e64c5898d0e4a30c40ed855707fe306421c86750db61a7c2848c5308122fbc1e38fdc8873262c4c687251862410c5dc809509ea1ed421c8471090655bc62685fb07322fc221cc6bd220a14221ffc0950d7a11f428886a122be467a1cec69507390fee220879a83b7155c51e8685029e13d439a8bef015206543928c3117de029c5b88a3d09ea1cd4342814f2646306483d861f01521d7c58c8225066e1dd43a787e903b609ca19bc0a716e2089419b41db83aa187c05480a716e2089427a87a513124a140fd80c50f22314c1da881103b610ec21c83ff07f60f6c85947918c3e02a43928c3109ea1e943129491075e10ec21c83f7087a49dc5dc475f814e2dc41128725186213d439a90bd0eea1dbc3a7883f0ebe316c5f780a90c3e09cc0ee8c53241614440ca810f18311d7e94e8bee8d0b1c9461880a716e21d7c2028bb90f221a1455c4791814e2dc43928c310ebe10145dc85fd0f0f52ec51e475f814e2dc43af8ab90e1e2ee4342c3510d091d7e3928c310a0e11f460c8471014e2dc44c6898b051e0d4c2ab8a3d20a21dcc3b795a5106251646298c570c4a180c414472597de13d43e680a72baa2dc238dc09d084d1c3e27a87cd014e2dc44c6898b278631342fc870f18621c945f7470fa9e20e3c0538b7106a2262c4c693c3189a17e4051835d012a029c5b886c91f7220b441287e120d2157c0dd825327824d4c51e83e701b646dc58c829d281e0b4c19080788d0b0d742fe86c91a0220945f780a716e224ac51e45cd8aa2153c2dc4557931a262c2ab85fd0bf22ee462685cd27862ae22e6c0a716e2155c2e285bf18b60d441c985f9189a17f45dc85cd18ae0a3c1ce83330d121a4c3ba8c530e9e16a438d8a3c8bf747d48cd92e88b9b17d42abcc5b014e2dc41a88827147914862fa86c289eb28f40538b7106a220bc8de8c4d0eee26344c592bf15724f0c36185fd1771139e2c58585070e4f22250c28f257e0d4c55944979baa3b9c0c58e5e88d70b4c108930a882f025416c82d5042e2bd2133d54d0dc239940c58dda835f371c0c58e5681ff185c86540a7845a029c152835b28d20d2451e8c5b029e18744c88c310fb21b52053c35b163206bc6268607014e2ae4116832706aa0c2c20b8a3d2952315c31180ff0d3e16a43038f270b0644043f1956081ff28f458c8c5303ba03fc79d41af86b6029c55c8267035e316a20bc6f705b70d547c14267947a08b4a538b19014e2ae4185832704ce2ee42fd85570d7e0d54a548ceb18ae180c31185ef05b64c7c04f917b26aa2fba16dc14f02be47fc6184267814e2ae42ab8549045a18243f19139014606ec9f882db263e11ac62d94a716320c9c51e9201061617e41aa84172636371c79d83f50ebe099c864446b814e2ae40d7c355035e46f220bc0a715720c2c86d8623147a52a462b40a7882e2ee44638c4d0fb630c4a6d814f24c22094053913709ea0ff45f74417853e17344c88c30814f2094818882d0fd2105c62b829f012a11c432e90d518b6029c8438b19147a52e462944178d7e08b4a6d83570c0611ac20b898d13161f6c6188bb907f2053c27987cb0fc21e74ac891d1189911ae14f86230c42316c6298991079e30c220bc603131a262c26c43cf8c2a1a4c9b286ce87731af4add43978c4e1bea1c9c6650cba0d4419cd493162e5314361418f88d644ba071c58b0b7a1612067c5ff10cd02663038786812b0abc067818f01321a3c23984cd012a17e49308a9d105a20ac41287e10f621eec3e89137072e123c24886b50d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13124c5c69720a526267b484111ab923162029404917b17fc2b74803807e010445e88c50bfe15bc9a7858d10061aca473c359101d1ca6023872890cf0634722480f818a53b2401c313062e22023cace8d1b5238fa3a2c5f51edd1cb62fa88e68e473bf47868e068cff1a8498b45b7876a42e22a9d21d0d71124e516909487c30a3c2fe9242835b1aa404a829d077103e61478353162d031604a829d186502d604b842f092501660d0926a801b003465640558d1628ec359400d801a0154040817319910156006808100aa05a466440558cfa19fc07c800d00aa063465a405580aa323202bc9b310b5015601d85550aa62aca006cc770182339c594872307c206b44c58c77016e020405a885b071e153c2a885b7018a003416e8a050016328c63e8cc719a2276c661849d183a200c8fe8241189605ea006c7f1018a2ca42db872307c206b44c5808100aa016402b80b510b6203c0058cc71976276c661837d093a0eec3968795001a1d12407c0c51316020405a800b1945031659485b70e460f840d6898b18ee02dc04080b50aa2203c502898910ce03146558cb1194e27f44f24867947a32fa062c80f140a16dc1f081ad018a219c57c8d3690cf153c2a88b21164e2c144338b18947b15446638cd113b627963578b26818b28f44078a050b6e0f840d6855115f234dc5938b051a1a127465780c5190d26264078a0513ca262433043e18ce619f41f084c29313203c50285b700ea05049f58a3d035a2b644c4885b1956123464c49899682216c2a78989091a34146508c9d0ab2307a5a0ccef05be338256cc85b0a9e15444c48ad91a1a2d046914ad990b612346828c9d16091c8e56c8c7701860204662814913161c8a5a0c55916392b6605a898b26920fb44c58c770182020405a8cbd08da1934669498b98ee02044c58ad90a7214ac6664ad981860204662853b1a31262e63b80c3010219cc33e898b098613045178ad91989262e63b898b16522dd468e8b4119592dd642d838f16e3179c2eb842696830304040885b0a9e15445638cbd198616dc3f8849d13b62e7c1cc8c1c965331dc0618d16931715442a983c687c30f849f54723816a069a062c04d007a216c1c786730bce19f429994070f9e0fb45a04081810202fc05c8c7123de1c8a040c081165202d497f40818aaa03142a893db017202044c58a2f190e216c06285b71926090c63f8559016a32042bb8b710436325c326828896e3322c649854f0aa232143578c5e931702e40408a2f190e216c06285b71926153c1218c7f0ab200ec05a855107da2dc463d898b190215dc4ca9181101e321416f8b1c96e302e4040941d1921262e0288a052302203a433c85b071e262c2bb8866810302048ad80c4945f15442a9946c8b6f0fbc2db43b786fa0eda062ca2f019603125b5cd351966507c65b4a4f8a9e15445274b418986144a59cc54f0aa216642c989949527013c54940c5818a02fc6394b15962a343a594c0c719112c6669194031a252be629e864d0df925962ef854f0bae15442d989650ca9216e685885b15f2342a09dc13b034d16de2a785510c9616da4d4c2f513512c5668e849d19592be62f390470a9e154c1d54af185be22da56cc5351a312b3e09d92d8958f14f46984ab98ce619f4027805309852a7654e80a69567013494f4a9d8a9e15446244a9381ce438a527c6470b65021e0268086835b15442a981ac949b082499d4a4181824fca51ec67f0cda090416a93f0945f02e40628c82943b16442c780fe8c5b18b486e8520940b15442aa820f03e127964f28cbe915f22bc5654087807a15542a9808701d200ba4fecca5196215dc65449e5a7c232ea4edccc3197615dc66849b58bf2518c93049b39a3a26c62468c9e935315442aa93c6931b15442a983c0931734242ac8cd6931333642468c9a92ef14dc276496987e2523403985cc92cb08742e64963862e5272495c35506a229ea2f4c5e90bae095a493c3f10b991fc610787f091b314e49b748c7807e08548c3486799aa156466f485b87ce4f9240cd1af2379203e2a8855527b64c92401ccc119711c6e2f385d70e351f3e2aa855327a6392a3e5c35905a51ed666d85591a151e862fc812b017e1e8441a46f980121be23cdc2b705723ca23c8c7e507da11b2328c5dd0bca19423c3c3ed232613b23afc5f521f11d5e00180a68e9b3c5480e851f202907ae01681eb07811d2e68286b48e4b10ac82e470f88f64992376d0111bf210bc80246c99bf63a140c58f148d57405c804842f1bfd1a16350847d0765166e031805f09c9155e30d93ce8a13189434f87428873017c03184e883af0f0c2fa860f0d164f4498981d710750f0e2fa89628767013c02984c6869724ec49c802e866f039c94742e980a6512a13bc5ed0bba2a4a07fcce904ee209481880ff087231ba13bc9b51366498436291f518c60d4c3ab42238d8e543413940ff844603fc28e86fc81ff293456c8c4301fe31a43128237184a088c28e84e30996407207fc225044614742ba8c01015203fc0ea8277184a0ba43de87e91022138c2658df728123d32174cc01184a1a641da8223099642e213bcad92646310a07fcad918863004054861904e61d343f380ff26463092138c13d25b109a67dc8e1f091a3f0a111c223014e09dc62193650871088e526834b184a029c63783371706) (ReplayFast.packedGroup 6 0x182413b8256802b006400a8859002e24e430985fd0062015499a827b105a1f7c317844d001224b200cc01700ca00ec0208069003200f41448988807b005400b893904f6216200cc015002e24e442c827b00ca005c0348289002e0194035840f08d23db200ac017002a21d422086110bfa0fdc032806b081e11a40558019007e01a401e91f5105a1e8c3ef84330c560ebc2c68281257207bc43885771e3d00f60208031007e3cc401e8e27057206f47c54281807e01042c685590501005600a80170bfa00c4a5d88ed00ca005c034828913f90056032806b002e103c2348015015e00fc22082bf015236d215fc017057e019401e8069051209ec70742bf8062005c0328069057206f4144827b1eb106f60338069065d03962f684228157015400b89b7128617d443e80ab07f62482055c055006221f400b89b7266a209483492bf101e23e2018c017114a211c13d806500d20a2402a88ad002a02bc018888b015237143708dc28063211c00a8065015e005c452827b00d20a246df80a91115005e00b88a90062005c01d8041037a192c05585fd08422222055c017015622141a880e4837b005c055888506a206f4072c6c3002e039441587d1108e02ac4428351104a41a4870865f0d62015445690951a0a43ac44741bd8076180c01f8257002e17f413b88888063015400b88ad0c4600ec01f8031113a06f440a913f237a0d341a893ff2b0622143018ec2837b005c45480e500aa22b403380652946220435181bd112e069c0d090891de906f600b8055115a188c37990eb14064edc447889123e22222072c0171152005c2c68031113a01544568847003201a42c888a12b424ae40ea81ed075e03948de882d0e9e1e8c222888a81cb005c02a88ad069a0d44a348884802f0154033806500d201ac00b887d13760c5c1aa80e50b1a00c40de918481cb01541aa89bb062e154c4cf80e5057d154e02a8355062e21f40ded1bd104a180c83492bf11f206f413a8818857f01544dd89ab0d1a1acc3338814837b00ec01f91ba806300fc02088bc802f00fc0208031117a01a4033832f002e00c40de89a5003207bc43c899b0bf21da446682bf297623ca15fc6a306be468a0dec87906aa188c00c806900d61544072869f1e4e160c4cd81ed237a209483492bf11e6180c761835f277a0a9484b84b9060100c60348067065e005c2c681bd0062266a0dec879003200fc02080690bfe03942b981ef134a19a43389177119a0bfc1af815311e500c600b887906aa180c8de882520d24afc8d088f2802f0d5418b80170bf246f4416882b0fc21d743e880310b1a1acc2ad86b90cbe0afa018c017062e00fc02080310de63b72018c317002e0d548de882b0fa21d740338065007a00ec00a803f008202bc0d38ec100623c946b38f8f1c36374435c81bd008a0f543d04031862e00f401d80310082167c2ce85531c2a357c6e5812b017e011403d91968aa70c5c688865f1a0a40e200bc03f0082154c45e831706aa15e42e3898110da019c0328017002a02bc0d381a11db60dd4370877f2a96415408c92bf06be23922e3c86d00ca00542e34579862e1bcc7d34553862e154c37990eb0af1171e0579235126115e601e8e1d00823e44033806b09d212347d14553862e16341aa8d050aa61b1207cc3171f5903161fe90c51e39015602a86270af2203c07c857900aa17d406288030b8e0d34425840511b62854469484b80aa15e42e3834d0a4220b43ef85f501f2182401d8041084610f496645c78c1200ec01f804128d503162bc86090b8e03e406280550bea00ec01f8041110a209c1a6946a90070d4c41340f980aa183c020884f100621b49118879108e1a2c07c480380aa273443c45c790be15e40208803109e212c14886970b8e53c4432480390be200c02a485f8af20154313880f80ca00ec01f80690c1208b414482568af322c442f80550bea183c48e868b27a2196441b834d101e15e2458c05513ea47d242fc05510be22cc466894923e9217e4a58054901f015489f93349007200c4a588b0900701542fa86d186a2209a062c0550bea183c062834d104e52d44794579818a2222135c35d101d03962ff885e80ab0154072884b119a1a2c9788839106e1f4489f926110050396072826b10f223cc195c61d044a0d44368426b84d615e4062426b84d60cac1aa8351110909ae427826b108d15e61a6832b109e09ac1ae884686571a2c91c92f081cb03941ab80c481cb0394195882520624bc4345912f127d0cae01d803f23ea1b141a68355111208b49e040e580d2019c1978879108e1a2c18b8859225e20e43e8903909924bea055c6032341015602a806500d20a244c589fd11d901562bc806900320b740f68697007e0104195887911a20c4c904875701ca214c2fe8055221228ec2c688712a5215bc81f80ab1299217e01f8041235902ae52380ab2092217a468c6010bfe214c4368a470156217c2c68591207e21c2195c5790656442c41b913f23ea262c4ed888911ce23424edc04129e10cae8858837227e47d434b82dd00ce010403482af0656276ca78891c93b720e43e8803d00820c347c686b48af3276c4c589e50af22194448861d06aa505c13a89fd86b655fa4f2c697110a236c14685c693b71a5c04a898b11ce236c2e3828b06ba30ca4d9d0d5219e11da262d0692062)) (q (ReplayFast.packedGroup 6 0x1e22f5c5f50c5917662ec85eb084926e613a89b893773ac478581871cf526e6776836f06d63b924dbc5bb0a1201e21efc05307be01e24d5c0451b292696745818b1c01267e0c58e869337062c6a6425d87a609724ccc6e10ded046617c811885af42b404a82d6932707fc1058ec693173b340fe8ee292df082c4b74989889a111c5ca47959c6a3a340c58d9e89531e540c481871b210b5e25482d690cf260443381871b35260674988671b6125d680a8d8708223fea4aacd41085e35d2101c203040e3c82111c1dd076a088a4a6c47b241a474a4a4c155226e41a4595903484d7051c06c826a8f87153c30385ee8ecf17b42f2850d25811b1e1aa86c4844702a430f86c704461d9c2e8932887bb0f7410586af0f85250e1058035025a4cea1f7c0db0c960fbc234493f851e0d3c83948678312219a15ccf2f1f0e0ae4711493d8212390c0c3818b1b4524e6027805105f9084e028821300f124d630986110c1a285a2cac595202d24c601f92d116dd00fe01f8b35088e2cba496ce9b1d6218a475e49218d2e0b922d3ce3b031636922acc55907ae169a2c4c3530b11247e3459386923b0554872430d861a1d2a48dc0b30162009403781ec819b15d40ee92111b7647ec05980b11d2e008c03680cd02323b3c0c38e4c8f3f0a3c1a7833289eb102427a46cb8a4a1e7c3654809821e20243b192d6922b1e343e8855d0d6606ec18482d2922702a4602490d9c420ae4795446f80ea11ba484c22b28c90ea61c283a881db141c0768106920b086c10b82528fdb1fb4890430786a60c1a47fc0510362234247cc20b123d23c614e82d291db0854169484587f24ec48fa473981f60c2416a46ad841a1ab20f4c1e90b5a1ce20e8c35729b608b414f92b30c0e0744aad47b3a33a15022afc463242905e642288430abe1ecc4ba871311e20d44476803902f23ee2476c9b90a1a210c47c895522a223b449e48f9937243aca5e932291db00cc01b83b51f7e3ccc1258d72914f0ed48f447b39086157c01987b31236028c0048d868abf1a4c2af925512e9157e30a8693108a1c4c47883510abe1b3c4cc883720aa44fc183904d114e053c94693990b1a24f4252895490bf118c1438656894b217c40842e18f7611cc50382e1094905e60198039006a35b40bc8e28913f11d43c54843908600dc01c803511da24344da89931166227c1aa86c510561ec43ae878b0cca0b02476c9350bfa23b43ce89d88abf17e48de919b0abd23ce8fa9165239123b601980392abd1ece23a878b0f661e7401980390bfa4b8a2afc0370072157a473c35506a229a20fdc0c103f646545204015802a2a4a3e7c0150f9d1e1e00a878687ff00541ff44f5802a13d2174c01505d11c9600a87248467005411948e5802a2b5a294c0150a51237600a90a088570054215431b802a0c6a18ec01506391c4e00a87128eb700543ad44d9802a136246dc0152b1d234e00a907e91a30054a7c48cd802a464a45ec015207522ce00a93c291630054a4548ad802a51f2454c01522990ec600a83b0914b00549e948a1802a41d244ec01521e5225e00a915691230054952488f802a4c1a445c01523b1222600a8e7e910b00548ed4881802a43b2414c015105121f600a90f0902f005440b4879802a424a43ac015211900be00a802e80f3005403c48718c460da2436c08f0819219635d923690bf439c8514859a3de448a42ac67d0cea19ec337898690a7492c290484f802a0fb45604281828e0a02425c1410cc11c8601b87208fd71b345fc47438d22384a2f9c5f30e850586046816089cf178c27346178c2e1faa423c09521090ede1e583b680cb0a7c03241f983f2513a33fc5110cfd2066154928a901f0254a07410d812a0432402c09524dd200e04a936a8f9702549bc42d3812a0b4a16cc09505b10b5604a82d48d0f025434346858a221a123dec095245d1e9604a953a8f43237456f42998c0a0a623b4c5ff12251d0e306913a8d731264999465f812a420a15ec28f057915ae2ff856a8c5f0d74aaa462b86ba559a2e3c35d2b0d167e2f394ac8b3b4fe442d45798bee57422b9c01507e208748c74307a27e415414793630b8a0cca17fc47b094a4ab43d187bc81e70c1c17f80f32a1515c600a815f2766544a2adceb31be6063473e45539d0a06346fd444583123662219c6a50e85109e0548854880f49dc48043fb80be01740d343019e1236c42178f0285ef014c02686ec846311dc867937c82c30054118816085af0bdc34142bf812a0b5a140d309034d09de3d2880484d700549c741d3828a52ca0dec2fd25760c020d9d353268e108412b8567290902ae7ed8ddf085e3f8a035c0350066350a034c7d10eca1a4418694b705ca1634569406784c23d1a032c0950f95015604a82a305b10106682875709962d6a01fc44d08822d1201ec25304b206cc0e9403ba7b60c0a018c027080e2edc9ef8426803316ac32740178baa179412d401584d600ec2c6806500d2005c1448015015600c402a8067007e0104035801910a6245447f827b266a17d441687df259a111c482803d121215c42b786690baa52f45fc832f23ba247201ec0150032005c48a803b0b32247201dc017002a00ec00c8914807700f40de8030803301940348017051200ec01f8018837b2d5c99a403d80ca01a400b8289002a00ec01f88530033) (q (ReplayFast.packedGroup 6 0x22f23fac04b008a379a3e1c66924b9198e80b93411ee90f8e8088d8308223fe201bc3e3006d181609881251cb5179e05e80b71af50ad688081f505420b4a12ece1f1c2e0ad470641ef9d763c62095d335243a40e201bd3fb178100165f7812b028a2d04313803724162dd40028bbc82572fbc0f7813f000a2d0401b825d03de48ac3518b41006e1ba4095920b0c4e05dca408ad71779158e7bb8fad06d63f3a0f7c12b01462d0401b856303de189c2b4825c8ac72d0401b812b03de032c0cd844502e2554c78c41ef8c4e2ca409580d3269214e42b1412b8bce04fc0f7812a8bcf2fbc2f38b41006e04ac271817d0a8a117c8fe8c4f03364714aa545e782560524a128bfc8b3f179c78b412b97de04aa2b4c3ed0cc504ae313812b07da2df4234412b82561fd45a080372416189c5ba8b410ad204ac5be91fd127909762a284e2825715a45a080372416189c11d859f027e506491594b328520bc456982f915b22dd44cf8bd102560974595459f968200dc905862716ea2d0431485698c4e2ca4a1285639682189c01b920b16ea2ef2255c6a306c111466018f48878b17d4a38852083373b544ec8e52806f276c01b816d033600dc0a281ef89d200140f7423987da10820cdc9db283e00dc0a28b7d23fa189c5e9816709d20fc45a08b570c52020e3138288806f00dc06580370146189c0cd8b750d3e18945a087c516ae4b14271850d13b600dc04186bb078a08e43e1840d09ce475c016835f214d0f160cd943d13b600dc5a0817107e22f544dc4203915a0b620cdc9db1682507c271852f0a562fbc314403793b630940cd89db1682189c01b83f116ea2f543e28185067a0f145ba869f0c4a154435d842108a249041014451884218142b18919295500de01b83c58a56138a01bc9db03360f1401b81850842138c2868451067a2acca9844519682276ca0f819b13160f165ea81ef87d2108201bc19b081e276ca0f8b410c0a138c5ab851d0a1a14bc29583c5030a1084212880d07d213a40a5898b0dca0cf42cf8a470ad207bc01b8121008e031c1e884ab139a25544d2820b12de20d43d4845092ab355c75f883488a32554228420387e2485a0cdc4e30a5e276c618850d156650bc3138bd3283e2d0435d8c050dca1b9c21c8b5716fa565c8fe8b6b07e2259496289b7287a048414481851566066c02380c712ea080c255837113f9080e7728d571df2080c41a4b6b89c6276c618850d1566507c5a0862717a630145be91fd0a5e1b9c0c2886d029e1aec3148b6b048d30162718c0513b530c6271852f13b6061419e8c05980a30965be91fc980b14bc5a08c0513b530663728a928c53267c4d289fd0c522732602d41f1315099e13384aa96d7325c5b5818b19a502fe05c80bf1a81300e16f8e72980313eca8a4bf98712121a5dcc18b1bc527364e68f0a93b7276c271852f0a562fe4a168145168213a41f48bb908412ffe1c2848697fb52cc2104bf993b6028c271852f02f92906202851284bb290413f83711ad23e4412e8e9e9483290479c4bf7814605f25f9c5d51d012fc612190ae97df189c5944be99b7a3a640c68e4e97bb0db47d349f58dce17ba4ddcdf11d62063473d45538aa63ae2133c36d04cd26e64dc89f4927b267c4968187137624f43148e8a93b7189c4ed8bdd028a284c2744be197c23bda4edcbdd028a50ec271852f0c4e2f4c4ed8b7d0161276e5a089da97c348147544bd197a238425eecbdd09c614bc1224bdd8c4e2f4c271852f16fa2d5c5a0862702fa032c4ed83f1136e04fc4c949db933e2cac4ed862923c52f56297934497a70fb4295846f09d52f4671986291c5d2f2e0c48de29793055491e4bbda02a3dcc31490249773032c4c949dba3ce24b24c9c9db1326369c0c58e3c9657267c49681891be129060248ad31aba3da47ae8e9b03fa09724c9c189030e367249ec9931d351116595893d088a390a033c0671ecd267e8458ed68bcf267c6fe40e58bba039220fc5d70bce107a1e2d2b9078a49045204b91915a0b524d5ced31dd20dac76f419b8aca066c0e588a50b3d011e02389aa97070fa4a974b5780ee2d5a5bec07100da13a25bac3f10b762d5e03984e896832d242714b2b927a38e2594ca1325ce13a258bc0c31069091e12391b480cf019c6ef4249847209242f74581a6121f2ca9f454d8baa15321f1c5990b262ef21e2d21f0b0108ee1f183c4833708ec0cd4af986162bda2c0c6bb2b424ae484b85808117022c0594abfa84650840b2423d849e08f238fc5db0e3d2af63138abf0b322af2122c17d048a05fa56fc5f52746148256cc04b009201146db4a47804a291a56bc3f122a92b4e01a80390066351a50bd43f265a285a4d5c04b1355058e3138163088e3962560c51102c900de01a803700663512559c0272ad52a4e19f8682949731440534a4780520592520c5dd149506f635181bc940b011c5024a3d830e3a9a176c2ed064d28b6a3f802e942f15543414a1582b600ba502c049008a363a4feced71b8a062c72a49939dae061c72a498b9bc63bdc0c58e6a8f2b264c4c544a989521e524faced71ec60db47ae43d193ea40641e8900093eb0f6c1e6900a818f031c4fa80c3017a34e24facd53016e36b2063c0bf018e02e469d49e5838a0afa4edce951b66063472349d98316370a4e6cdf1031639ea316c1a3034a) (ReplayFast.packedGroup 6 0x10fc20883b718ee1e3c3848209040a339c1218cda81bf216c69683d7199202042ef85d707ca194c099824301be31dc62587f10cf220d2099c85b07ae00e41c787b519b60e6c102877a81bf19b4a6b403790b6249c69683d7007215442aa8121028a052c09f8c9f19e632b406f820b0e520b7416f81f119c5005642d838f006e2dc468e848d193e4f6438d8015192500de1d98037010e153c68e885b1a0a0e6491087cf187100de04385510a9e1d5c9f48cc91a3a28bc687804b0266020442d80390ce619f401b8c59091a34142618c9f0ab242b466d8c4b059a32621d9cd2d0766293c69843b3810e4fa43ab40878ce619f404384390e4214ac1d94721957217340298051009e15446968ce31a1e2c546484439810e173433985df0cfa175c390864f118e14b41d9c3b30871231e42d838f083e014c0278ab9162a253a390c08710b60e3c20f81ab12a50f962a8854f006e2efc50e8bc4810f021c0d5cd2b0a5a34c2043cd31010e14c469540879992265c2ef85d70a8206ac4c6807100ea0f943298721010e32b407394548e43332412291fd191a062c65680ef28a906ae2a08cc91a3a04cc42d83d5010234c44cb86f300720e3c2ef85d71a1e015c58c8139066e42b416e82af0e4234b432983f3118e1fc466d81ab19c51c86040854f0aa24fdc673837119e6312c4d48cdb0e42338a58cc7cf0ce619f4261851a932f00046984087830e062c65a80871919254e02780530b9a2ae44a78b190a9e254c59c859d1339254e55c85cd00a6013c2a7855112a6265c4d18a1d1631285e6818cf306d6339a4d8c173136119e633c820b03fe337233cccf903fa3392336c85b071e19cc33e86790a9e19b41ae8a16993333cc1b68d02929f216c2a789030732253a64bc21905a5324e6648cb5030e32b2648c57712a1173603180610b99322e62f843f18b131ee3118c7a99131a8c84f4c878c46180492f808a8c673f9428f8fea85fb1ab417e44018c66100262fc4cb18bd321635e909093eb145c9af851886831afc1a089f48117022c2f741af835e3b6263dc65726a219524c2c98511890f361e6800495f31aa41814ab784a62adc12c47538d164e1435a40bf817e30046ab47418e821d4a4f3c5dd2351106e20d838284a31a04261423f847e09442f7488f897e014c44749bf937e0c5c4f3499f98f6267c57c47bf8f7e2aba0f9c1f503e6009403780ae88530e842144c838456222a640cfc5093a398a63fca5906262a8a63ecd2101fd31ee4cf8a96807b182401e4c7586160c5c58245b78d3216da3e9c7d3171211345ec47d3888e1f4a530c8eb1a4e29823dfca6f1a4e296a35bc68f10221efc35b4c73a57223aa27bc4f714b60c4c5574c678d2a319a636c6990d1e31b227bc31718e5063e0c784f698cf1a5c6334c73955e0c2c5874c7186262b32637c20f043a5682635d2e711410afe14e82be98d34a3453d4c678d162c123a1c28f20d91cf630d926889370a4439e81112096126c3b1874280d30a340344c65861652a22b0c4730ac1318e63190a2921b24347c04c63a0ae572a630c5db0bc6193a51eca3d1de5317e26a8bda980302fc05b8db2930f0254618898688df11bc9b640f781ee300262dc21705f9316626584d51745315e6ef8e67031a3a9262ac10d15662e422d8c90504a60b2419745958b2a3c622d7c5b10b5e01e2629c3e72a5d31462ed85e30ca5313e6f08ea7031a39a2626c29d05a931267c28eef06e23d92620c64d25cd28f66208a3d1c69311e2a69484988717742f2865296832d047734c41830e39a261fc1c30371266e6aa899b1a7d30de6f08e6903163bca1d5c3ad075601dca064c33a03a3a1424e900688cb10142324c31812a4dda612c4d5099628a2602c68b09aa3eea601c1c505a5037604f80dc97fb3f9c7f1851f1de12fbe34593850d652f465e8875697ab1bdc4c94bd39f863ba428f8fc097a31bdc8fb4b6b96d63c4a5e0c07523551566102855896eb08ac0174b6ba022147c80d4b419eae0dac7684b2b8dee145628a902293fb18d44fe4191a5c20642594c5db0bc619524f2c2a113c92b8e34590b095af2ccc6ad8ae295a7188ca874a2d8296446242bce8310ae3ada4fec6410bdd276e7398e8b0aee39324ecd009204e15dc7a949b7948e2acc0778a2c934b0fc41f6865287d30fc41f6865684730fa411c43cb90b60f5c1e58d12933f0c4c18b8a569303401c9b08f5092df06843f64965850a0a1c03c495f8bfa10fc365483d834220f2335d20f0cd620dc2e486d4907b148c381883c8f0b1e1436247ed86161fb249ec93d084917c62f88ea692ab45a44c943cd879a189c9738a1309d924f620195aa91bb3c4c741818b1bf1219e6f18e6b031a3aa2429c78f0775198e3318dab1c82063474746638cc636840c58e368cc706240c38d948b4f219c2d38980863b0b3c18e4629a7123c621e6c3cd095e04fc3148791291a198a314c3cd027e4ff21e6cd29079a1e44a46814b12bd0f361e68791127a1f948fe86288f23189c37e43cd8c4e1e4204ec60f10a500c604e803081e71a0407940b5879a02d2294c35d0a5122266ec8eea856b484415a420f841e0a22433c14f10cd15f634c857c8fd71a843f543ff8d0a0ffa19fc33f111122a630388a88f7b1a343de41b38c0e06ca05ac0c3016922f635288dc89b3182426c480d8bda)))) (q (q (ReplayFast.packedGroup 6 0x1e0e3dd927c8f03043c6ce477b829e264a2b3c4ad2175109621084250ace560a3add52925fa4b822f5c61d139112861f689768917013c8e544118c46136204cc5f72b6501a604c806917450b6e7de855080d3122c5d2806909422e84379880115c2188c48183130bd6180c208835b05b6025414f94db01e21d6ca9f93e30f1e2bd40e481ef11020c723adc09513fe2b8448182d3220207247a1888103ba421c5cf42db86b6122c5d2806909422e84379880115c20c4c53f832705b517ae2458ba500d212845d086f310022b8418987831f120d6419344a19746128453f8317295227fa250cb890bea240c3ad8f6f1731122e04c8ba30d16240c3899255173103c608f80f10ef50ce61a984c5060e209482c4069973601a45d281a114ea2e8a034c099067227fc03486230fb60744a6d860317322e740a7841124c20fd4592433997360ce45d2848b14fe0d547f08ae10616205c8d8448b94fe0d5459881a1060e1dfc1ba831717450ce653f835509162cc414783390d162e8a245ca7f06aa2e6c1ad822d03421fb457082a5069226444ff814f17321f6495e4069974209ec5cd8ba3013212843c1835f15c20c4caa0848b25562e7c53f80690f0112865d0861304f62e6c1a687d30789122e2458b3106a230aa245c31304f606841bc87810fa243d40e88b9c81332cc44ff880301322e745d185f906a208943618827105a20944178ba50fbe41a438186a32a022e8481a8b9914062e6c0d08c590a45026640189ff16622e8c245809912c629fa04ccb3106a24a342c68099173e16a45d086130bd50266946922307d6163414e8b3106a2240c30c85eb1742413c04c832312c9122e5988803174627fc13a827b1742122c2c685a9173e1a342508309062e42ac53f44a186a2240c359881520aa0c1c8708a7f05160262245c351251a29fc1478317257e52ec25087730b8206ec9ab90af0cd250e424594570d1a2e7a401cb3115c2349c5d147838f06200c1a8953d1661200e5d1884b17423edc3798b9b03423b9c40c880290971b340028faf1f6e002468248198612065c1ba88178cce1dfa3c1cba314fe0c5c40c881703422e6c3c1832727da4c24351946911962cc42348ba1069e0a3c00285410a1a2e642fa8bc890332e8c53f8317102e3b9c76d834f064e51a4598481794fe0d545d18a7f062e3de419393ed26120a040a394270d4621e44658fb52b422e842c98b9e90073de44018313276a3224570408ba4be022a408c18102fe032c19b84448ac3152c34c8561102113be1a891f309dd202e23d8948899f0a8426748058c6e0f5a3f8c28f06a628fca2c47cf94ee349c53147cb89860c9a20ec22f16e9106620e841907ad0f062fe868303a22a020f7c3c103dd1f162fe85f9177d1ed603d80368f4f0ed44a6478f812a53923bdc337274e0b52394c60308211c962ff85af0c9d1c861aa8a548e370a341aa880a8e2b0d5454046838bfa17e45d4467d9fd23f5c2468e248cf32d9407f8d271619133e0e482d28563277c1588a34862b0d64086413786a20d5453b40e7805e223c0738818821703f418a81990216133c09b467396f20c4c56a466d967a133459843d399023efa1e0d1fd0c51084e23e84610d524e8426083c1022a0f4a0a6c303029a084a006c00d19090d0600683408c6300343184401801a1002329c00d190d022e006808a815b0034056423f801a08fa322c00d286117c600689868493003412445ef801a27f22f4c00d1861177e00689b68bbb0034a194247801a091a2c0c00d0b0108f6006823c85af003416b45d7801a21920d6c00d035917360068724877300341dc459d801a52aa2cdc00d11291566006947e8aab00348474551801a20122a7c00d2661130e006942a8587003416144b7801a1912256c00d26b910fe00692c8887300343e5433f801a0cfa075c00d01d5107e00684b6883700342564411801a3b0a1f2c00d1e010f5e00685ee87ab003434143d383d223321e5c5dd0bca193a1dbc11f023a008c03680ae8767003435d86db15250e6e3b292de8733009c0168409102d0df607790032742046a01cc66500710c7600686bb18310ba62c68492840b1b4c95e92e104090b86852898a859b09ec1bc427daa96167c357824d1e1d099e2f1840b11621612104cb4f08822cfa102c695145107ee34586b283e317c4779403787a600da0decc7518fd06ae0378c6e82671a0418e41258d7a22a2079c64b18d5024e0498c0081bf19d407940cd810a106a043c41918a502060cb826680af0b740664033806607ea025c69d05c100e634c827c802b1f140de400d802a00e4025800d0292177c2eb84ed0cc22692025c9691a5a2a74006814910b60e3c2a784ed07da107c68b83e50b3a113421f8bf480730054006805702ea05cc42585e91896285a00ac1ab0a3a003442d8d1d07aa00544cb40378822030ca0d919108ad005600a86271a2e00e463b84110186115c3d38715006d00e642d8d1d1362003201bc48d2836327c03e816719690056563800d999200540438721001a12642cd400d8b9a014c1e5804f001a0144021885b007232b46718d0f1a5a04940ff837d0aee214c38440159992020400a808710b60e3c27187e524fe12644938757006e01e417483ed1a1e345c695804b06fa2dfc65681250266107c06f41338096216c69683d70072) (ReplayFast.packedGroup 6 0x122e3a2897e85ef014c026804f1cea365c2178e6e849b09345a4804d009e0fec46e424d85ee017c031824d125e122c492894109d2133480d448b809a013c245853b11b909364a2851d00be013402780630c661394492925109960932319c51d00be018c276848a8be7014c02886212921179e029804d009e198a2b8c04d009e12a44c989990b4d07fe313805d00c209ec0ff45678c223f1a277c3fd0cca13ba26ec18117d60612262c5a92b4112e6189830b015912c61b991292079115e8b986c4863f1e7c860831e835706ac1444419812a22b41ea422f8c120f5c1178c8287f352e4a9185f285ff014c1cc83c68533143428285030bc619d49c141f58c46155201ec03d03e909de46f87d4807b0d541a8803d11ce09dc4e0403d86a20d54443834d014649dc01e9281087a0a644c781a1024a15b4539427786aa0d4453583f905fe04dc054943704ee0bea1fcc35506a229ac479898e85ff14343798a0305d712ac893403d807a0bac11588da85f718441fb8441086d0bae051927708be447c95793c083eb0d541a88a6b06aa0d4449589c1225e07d441d81370fbe17d413d92cd286a10620fac35503e90b1e2fe82c683eb07d42fe892b058f4b1c05641f583ea0d341a8892b11ce29ac0519277225e20dc89f8299024a498453942998c7215320fac351110d02b614c81f5155e02b453c82c7159612c42858aa3152e1a5439e42c7853207d455784570a1a4c8ca79920b15460f1c54b914315890a660568a7906a20a640a7949b058d0a660568a7906a20a6456584c523f10a6605381a1015a29e41a881f5155e115c5a984b8807b49dca7883e701464cfc9ea829900790b1e0568a792b96274a0fac0ad052a29e2056c35b11560ec455780ad15964d9417d40ad915602b43898aae815b115c056835b299e274c53282c726b207d4551869d021e2a5c05482ff075e0ed4a578ac483eb29944e984570a1e482c56281f50fa50b1e22b89d3015a0b1c28791fb22a62a5a163c14f1546115c1ad94cf14ca043c23d89d31156020454583f922260b1a056c9d3015a2b2c95e8ecb029e057c89640ad814e115c0d080ad1dee0d7c19382eb06b626e2175c0a70342115c8b491131b6502b622b80ad01fe09ec99e8f72815b1afc22b82eb0c4602b42598a968963408c22bc4b114f222ac22b80811515115e22b9221155d12c61a8845703be2aba22bc4dd014e002422b8a8b0bfa137405388ab0ace29e41d881d9069a12c22b3c457151617f426e80a706a22a5c30d856715461a5432c4567a732147e0a7877c88af137405384570011137626e8a8b23ea20bc3819063152d1376455851d0a3e137453c451fa4ea057c2b88999277d137628e86f703420d4488d84b9a4d62a8a22bc6cd0dea117422b9277155d12c655191032281115e455808114f22a5c1a887850011107e412852085f74af44e942d785f60b5ca16441994d641f453443e58c663bda1efcef717963aa21eec17f0306034c0d343bfa4f24bd435084ac85e7159c258922a85571444002423981de49e2105c5470a8a106ca1e41ff85123dca0dac1452816506480182d68353515425c83be82f73e6c6b28dcf016a3e4a091c517204504860d0875681af147c7d0408186b60ec406b822d0fc6072c9ac8609004a44e40bd815707ca02dc040812301460482091d139014608b41ad86bf0832061446c910d0c9a226a090c185127a01d43304093832e273428f8b1081030d6c9ac802522721afc8ad82ab045a1f8c0d881cb036a028c2078157215a059c0838143282201d4090842127aa4f5c32686872046145c520841f012602046ab4093a046145c50280810f2a3bfc0498834816f035c116835b02ae44e43f181cb014602dcaa381072822108422e92e6816f0d6c11687e301ae06d49ac80252272456c0d881cb035200b410a80a3034a068c0b3862d11a6108499580b705121bcc67e40b7834a068c1ad822d0fc644e410a80a308420f7c11c83c90a3a103c0ab88950c4e33f49f682f30a6a0b7405b87d8818704d41ee40b795b2030c24c812303fe02dc05e8d7883ff07fc26e84570f52082c6b08d7f128635c2105c035025e1c346c2820b1ac5137601a8d7d1aee35bc6ac812f282507fe03d809725b61c5c3e081ff1f2e3ffc4a1900c83ff04bc26e8f990d5e404a091cad91bea373c69f8dfd1bde04bc1058b1681872b6408d87ed1e9e048c0ff888f0bce030c69f4895834a0d6c11687e3255e44e2447c8351b05030e0618dee83ff07f40ff8fa882f7178c0bd9046901b188c144417ba2720d6c11687e3042a036c31c828881af035c0abc2ad02ae208206bc0a306b608b498e880d21a61f8c89c82150c1205ec8208821054a21c406b417b81460d6c116931d101a434c3f19139042a18240bd4429915e299a0bdc15702b6035c01786390851035e40692e70512041c06b80d502f60e8450a472b8e562e8c43cc6950da60d4491c472b90f21cac41b8aeb20aa223c0d68a8b257e282a447c91d175d1cae16e86cd0a3a1cac545834f12dd1cae198835d0dee0d443954879a25e2e52432c6972551216e4ab861712f5214e23193e690971a7438d4819888a0cf46eb48098d3a202240bc04f1325200e30b88c08af725ac49b88730af623aa3f6cd9b1a9a39c405a8e788fb338ac6a48e2d016a36323e9c1dd1ea5)) (q (ReplayFast.packedGroup 6 0x7942868a0302be0baa0f2c1af0c46007c22e801d00360084206872902c906be311801f08ba006c01081af0532103439441af835e0bac8a341af803e14cc0268816817b007c02e806308d902d6026801f00be013c9b686c8808702d44a2401f835e010c04981ff10ba06bc12681af0086007c132809304a2248c16f8053009a251435581e50882142c80080bd12b50b7e491922112fd09960d78043003e024c128894524ee122a128c1af0086024c0c5c60f0bea493205ec18b093a14bc8074093927601346fd80a910ed007e02181af017a007c049805f00ba007400d804d009e069c49d862913262b04002874d125d02f60d78043017909361fd818a803f007c05ec24d012602f200fc0610a12018c2dd809300ba007400d801f004223541a58251000a1a1449481650512055449642518a1224dc010801f003600741a589410b26018403185bb00a6014412889250a1e2762128c05300a2013c805934d093a276a126c053009a1aaa049c2510a1209344d1887703ba007400d801f0042024c1a5424d83fe0944126850910e6017c03080630b7621ec19691e084a3093446481ff10990936351835f079d07f642881ff11dd010e02181af1fe107960268dfb00a6013c9d48e72817b01346fd805f00ba014c027806100c6062c0d3850d157e26ec2178e73031a3ab2049c04d1bf6014c0288f49085e3d2a021c043012625140d780b5809a37ec054887e812706bc05a868500c2018c2848c7b017a24944a0805f00a60134027824d116a1a8c501866109d624bc0499232817b017c029804d0d561434330818a816b01840d780630a1231ec05a90eb0179062e0268053240637ec02789cd031610bc73940bd80be19840d7804d009e1b2205ac061035e018c0268dfb00be0174029804f017a103c0fe81e5128224a412688b506be1a8c46a8abf228e028c0aa89bb0a263ab46a8851d0169093602f804f00c20b74189810f065a39720f2c1af00c2018c2848c7b03fa02f430087b70b1a14240f2885b134d0796029804d0d561b94284806300c216e42c6805f00ba014400e804f03ca09341af8abf014610941ae8107065e09141818197051615842bd424d900622e20f2c04d1bf6017c029806105ba0cb40f241fd809a37ec49280a910c107961898250817b0184031850918f61aec0268dfb00a6014400d8021009e103405e892500d2251c4a883f70bfa47d441688252b7e44dc11084f30802076e0c689da817b01346fd80bd084e240205ec04d1bf647c449480a910d1010e0d7824d225e20ec41c88370fa2076c1bc82df0d161f8430d81af009a37ec0298051009e01840318407017a16342dc86b10be6188421981e5085e0f6468a8f4908a207f445f88410bf2010a0f2c05300a2013c8008e7b1e96127457840bd8c3601346fd805300a20f442c38843132a15242fc88f9008640047a58431065209944394043809a37ec02980510086013c05e842f085a39cc7a484510652049c13281e4880f1fa40d7804d1bf6018403185750b72101c0d7804d1bf602a443744078b221fe4217901886f344bc41f8705106e44fc30d804d1bf6017c029806104a20de420389a70be60cb2203c04d1bf6014c028804f00c2018c2ba85b90cae276c13a956886f301346fd805300a2013c5f7858d0cae161c13a8379080e062c4ed4407a4c226520edc1af2716076c4d3840706120c4c18b88c12156228a203c61b009a37ec02f805317de09442c68657251a44620edc1db05bf12a443d41dba25e20e43e881af009a37ec02f805300c2076c2c6928d065e09442038317109109467ce842f1f29076e0d78693009a37ec02786b3094a4c1435881db061210bc2648e7b05be12a4028804f10c2094457c884c895306bc203c04d096509364a092e10d1620ec41c88370fd21f4489f926112664e2c49b824d0d660c2442e91bf116a4e1c855888c849b4e2c49b805300a216344c041af835e093437b43cf854a3a42126c24d035e1b8402f805d034e013402781e285ef018402f832d009a013c46784b91b910946029804f0cee09420d7c24d05ee002488388370a6a0f3c20389250a16483c0d7440785ee00248838837227e47d41e784070932093400486cd0a350f3e004824d05ee0f3c8838837227e14d427281af0a1649dc8fa8902835f165c88386cd003a006c026804f035e05941b384a8835f0d6c0d781d1053e1ef44b341af80be01340278061065e224c1aa8317035d165e4bd850b12ad13968838837227e41541da84e512f6179c0a7815f259623d2272c3b5220e20e43dd859685ef0bdc272800900a6014449b85f30b0e16344a088b522424bf4a5144e585ee1d1449b42f7849a0bdc3198b49134e26bc2ab883b106e1f8489f86630dea1394451928d06ba26542fc91f5239e2442272c55710721f4434584e52071198e2ab88390fa21a2c2c684e50d6118ce02980510c66198c2c687450be618842d4858b0cee1a24004861b0aae2fbc41c8837062e0c4c89f88bf110646f42fc834d12291d1628486f48cc7142402980510b0e1bd2319c5090dea17cc31088cf0866043c4ab42f7849a14b4029805100021bcc17b85f30b0e18842c685a90866162c34480090c361b3c41c88370f761f4489f863324c22672319d4a3145622da17bc2f7135e269c272c68b099a49544a8850b12d5) (q (ReplayFast.packedGroup 6 0x12dc1074575a85a0cdc27990ac8ae319141b044a38dc2374a154c71d012d088e35382a907a900e6111810f076a00e223dc60d272111e688e870687f702a413d8611088e159c3fd874922c642fc94242e986aa4e1c90e903c85cf0d6ca6c41e783ce06e20ebc3691ed5006e23e82cf00350426008854f02fd033e06789fb0212161c4f8412b89a220f2067c12b021227c40eb89ed0342033c01e926a819f0ba44fb8623025602541738483090a1074067855513d10b9e08489f103ae27b44fc84d10d1e16ec21c86b513ae204c08787610f260b9c33284a285d304244f881a103ae15ec4f6412b83ae27b408489f10aea27ba067c9f903ae27b426680ce821304ac4f7810903ae27b44fc82e90d9a1434004920b07f623ac4f489eb0fe639444fb42e993f2075c4f684cd08e61a3c4fd82e906ce4b847f58ff310722df429787bb016215c45dc84a287f727e40eb89ed099a291424995a313e50ba64fc81d713da133408480950dea0ba44f480cfa3ea291441580cf13e50ba609589ef07f60422095c10903ae27b44fc812b13e60b7c94682e913d104ae96e9260821327e44e0831703ae27b4a948815227e042499a89f6821327e40eb89ed138204ac4f783172a522054409879321ee133423c800908f627ec35d868f0b2223ac2d289eb0b5a16ac8158a2b085a27a408495450ca61dea2c8c79313f2075c4f684cd0b6e27aa095c47913f627e44e0831703ae27b4347850d08e600242669529241604ac40988eb13ee152c501937f0d46275a23cc1d713da27e44e083170eb5075e4fc859713ee075c4f884d526e627aa0ebc9f908f21a2c2cb89f703ae16342cc89f324aa27bc2c883c288f327ec28789eb00121a842cb89f7241623ac23b89f90b2e27dc2c986110bea20b441587e90fa211e47b7847d13dd165e2cb89f30b5e27c487585f913f24b1c4fd45978b2e27a42d789f121d627ec4f590fb13de1de42fe89f90d1616e42c886588b73165c4f485af13e243ac4fd89eb21f627bc2fe89f90d1616342d488eb13c6275c0d689c1007a2e3c9c3459793f216bc4f890eb13f61a2c9cb85968b5f16bc2dc92608b7727e418b8313138210e44eb45af93e616bc2dcc82f0e06481c4fc45afa3ea27a416f86c71381161e4fc868b0b0e165e92a89ee8b0f27e43458587107220dc3e8913f13f2498481786c513e616342c8d28d0079161e4fc855713d515ee4d084768aeb0684913457383ce30fa2b8c3671ded158611595568a930bbc4784529957a02b20cdc19b2a960dac4444513aafa0602284c53110b110fe5e0936c8607083462d41b1854a10fc18181b10179013e0278ee089eb0c840e688f080a71a2c02992e089e71aa42f440418a3a0102272c0eb020d13668ce8546895311fc43640198c42118400c44a5a9c2076a20cc1a106ea0c1c3bf426b93ce09ac32843d18c461ca213cd53d04f102de1e880b6833f067c3eb401b80361062117c01b045d02de00d80b68103006c040441d80361072073c01b01cd127600d87248427006c109439980360e62135c01b04d503ce00d80f28917006c2d7446d80363152228c01b0bbd10ce00d89648267006c099443180365462217c01b1721080e00d8202885b006c316416180360582215c01b109d109e00d8572884b006c3c344118036236a203c01b09e9100600d85cc87f7006c47243d1803614a21e7c01b25410ec600d842a8637006c18d437980361da21a5c01b0e250cfe00d88d28653006c2e342f780362342175c01b11990b7e00d88b284fb006c456412580360492132c01b0761094600d88a4849b006c4504233803622720ffc01b112d07f600d915883cb006c44841db8036222a0d7c01b067d035e00d8884817b006c44040b5803620a2049c01b10f901e600d9098805f006c0174063803601e2030c01b0466155202fc01b09b1013e06b8f9a809b006c2084021888e1b2a00fc62307ad006e00d8021003e01340278553009a013c29e85310b4d006e010801b0d9a013402783fb17a9017619689b880a720e43e8874a808714dc31440218042007c02f805d2892006c366804d009e010c0af836703c5010e0108043003e013402780518a621b22021d13300350086026804f11ba007c02f805d034e007629e90228037010c004801b0dee010a00dc04300a6002405e801f00be1284379805f00ba069c00e801b016a1bcc030805f00420cbc00f864700ba0144027806308ce101404986a3060624e434086e10a01024e02f805d0de6069c026804f01261b840f14021803e193437986350d76017c02e8051009e069c01086a308720a74181857106ba017c02e806100c62afc31784ff05b208f40c2402180be017437981a7003e1934323928d06ba18d435d802100c2018c19681af0bda15c455f862b047a261423341af80ba1bcc00f864d00c6447c23340b582ca15c2029c04300a602f400f864d00ba018c89c84668127018402f832d009a013c13e82f680a70024021c0b5008606bc029805d00c20a2400f8063227211a2029c1af03ca0d341ae801f087a14240298051009a013c04985f5126a37ec0ff884910e621441478adf247a16340ed41e5835e07941a881fc83cb01740308289003a006c026804f049a05940f28be911de09ec428424d8a1a3f420f2c01d00360594751815512e607fc43441af835e) (ReplayFast.packedGroup 6 0x3e457f8161037e2c22086c10d161205860b081b1164505860078b1f01f22bfc8758b1303424eec590410d83ae03e457f847d021a2c8c350855102c1075e07c8aff001e2c7c36288252062075c59192bd13c1075e23e86230d42144460d82370d0e0ee41d9823283a703e457f800f163e43ac0868b2281b30364591416186aa297a07cc0f9034203e4265917924d62c241a8835515aa1f6c52f40f996262c840078b1f03622c8c37986230d1e133423980f9161214349c186ef241619d458e92870a962b9c2fe86c110560acc52f87db06c103e6266868f001e2c7c0d88b230c462bcc3d38f1d052e2c72007c1611646003c2fa81d301f22c4a0e9c1d303ae2bfa0e9c00f02c22c8c287851103a62c4a0ebc1a10af5048e58e800f02c22c8c3138b210b66164c09187910a1a143c5848aff0c2e2bca091cb2102462c4c68281a109b64082091c00f02c22c8c287848915fd03e62868122801f075c589816100122c840b08b230c4e482c58e85b30b2603e41ae8fcd06a22b543ed89e1001e2c2207ccb2114be0c9c07c41d7a04614743c841d395e647b458441c5800a150a0dac6fb1f9906c6590810d0d16495458441618bea0434091cb091ede2bca086c10d029e0d2c3be8ad4821b0d2c56a80d916264e645798aff0c361a541a88833013a17f458f928115cd036606c8ad515e6043458490fb0f0a1d7c573834d163e08b4040805f10e23daa086caf301b22b5428e86cd02be110c6c48ae681b3043406c8ae6821b1474366891d1612147c6c440d988862bca050c0d901420fa414f804d0cae025435f810d05aa052c105948c821b0514a46814509d2106c2a240a181b20a7c04a86bf0142106c81140a18142138c06c40a1a452056c14f80d90d7e025402685450836028491480e9021a00b409181ff090d048e06c829f0d7e02540268545083648a41168f6b063a099428d410d853e08b47b586bf012a106c074802f021a102405e831d0a35043614f804d04361afc04a841b03a605145be8063079e458433a86030681036602680d78a8e1d343ab40a1853e535c16c404d81ae036402680a1036a2f442a1851b03fe1daa06cc0d7053e0364230842d0436075c1a4865104d6325a06cc0d926da002c10640d7809a035c29886f681af035c32680a102460434a1691ef0335048e32694d901ae048c22e8461036a193431a82c902c254bc39441619ee209a41b78f12824701345e880d7809a14f437b404da9b60344050804d0d4603c406b953d0dca237206bc04d0d460a7c20b816729b5013635f8095053e0f5402681ff0906451c9ba81610c8213fc00f404d8142025402686bf053e0f543118fbd0e51028614f80950142175c35081e50c46035ca53829f012a1ca405e81c908d65382050c2bb01420a7c11683490362025435f84f30b3606e409181c505cd048e175812283731afc279829f06923dac2a481b905cf056c0ed42bb8d7e08b42f7829f06923dac04a86f708ba0da4279859b0951075e0b38847042e0b520d8c22d00da01d414f80950d7e3dac1a482e703ae0da415d86a90a9204340d8816d096e0b2a0ebc29f00ea01b417382ed03ad0b9e14f83491ed6554409c810c841b041408641b5853e06d416a814b05b2085c21241b5828a109414f814505ce06d42508651043e325a0dac14507da06d419184e8836b0a7c1a486bf1ed606d40b3820d00de051417383ed06d20aec17684eb0a6e26e2191d0eb09d90bb615d8af8841b084410682d285cf10ac10dc21b11d90aee190832300c50ab634987ac849f20ac41c9044847b0c5c54c4219922629420fec6091279073e3cd8f2305763dfa069c22d0c1a0d24a6d85e705da177c06982e7034f000437e40d38c1a08b41a480d329b60a941de85de81a708f430694db045a0d2415283bd03de093c89c80d3034e01d40d18349054a1bf437b801f22f6119c376899f1f49069e116860d06920a94156823d29b64d640f7809b005e44e493c868101a6069c29e81fd04320eac0e7839f085908661c68c51000107f6340821903fa0e348bd8856847b1834a6d822d06920a941de81ef26b20ab404d802f0bce1afc1c3823d10e20e0436f86f4877b051c4114381a27207bc069822d0c1a0d2415285e70d7e4d64156809b005e0e1c11e8871213a19c4a6d8381049e15fca1f93cd28a214fc5ab83bd0ac515fe2de857f278918360b481ee8bcf179c0f745918b223f322f3c16925ed177e7e68f7306d63eaa0f7c1ef045a0b2c37a902283df08b4165854d176a51a42ef85e70cee1b6c34f834903de18344828af48c1b059c08685b30ac7158c7e683550a5231f20f7c22d0bce15342ef94690cee0d2435090a50db61834a9f81ee8c1b179c2a685df0db626e2196c9050659179e116854d0596179c37445f389721c822f3cb490df9177e3939270879f54dc1e7401f8d76007a2e6d2e11679171e26183688683057c28d8f4106823ef418e45bb8c06096a2dcc36702be264a2d8c43311f913be277924e8b5f1bcc3db45a58de64ac210ec21d130610b405183eb273916162c593c90b0915ce569851a883302542618c4c869f0d3c20c401b8d7a006a117c67b045d0efe35d83be845708ac2b945978bea1f1202fc05f0101050e0a185b08067012401945919c620adc7d3424d884e093429f45879f123fac3578ff4841f))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec5d84353844e05445584227844e0d6c1aa834981320c660048fcc844f2da41138225146d089e5b4835529361e7a104ce8315d2406a0ffcfcd01420d445b440fd81fa069483540fda69214ec297902281331bdc7e6405b81322da402d80ce8133218c23b405b96ba17d41a48b3f23ea26f44168b7b0f3a1f7c5a7820907ee026420a858d18d22cfc8fa882d0fbe02642d1907d10561ec441285f511ee23ec02d865d0cb6123c248872f072a03f411380c080b717d459f91f5105a1f7c0ff882b0fa21e8c3ce8b6d0c2623dc47d93ad0b42168c18c8b4f0412016c1fb907d0af210543cb839101820eec03d843486934e5c5b99373169d0c161f8814b00c50b161628bec85b30bdc9ad81c9060a0b643178504868313e420340c18182465a199cfe71faa1234711430381962222159c0cb22d215320a0c14102e6198416542a7854e235a115c2a7045509765a4850f204508ee1a6826482c3023c23981610d1e0716147835320de0a3c1a99363002620942e7949682c305843ab808f08e607145a4823b0a1a482c088847309322c9c2a58699002617f42fa8aeb1ca203fa11dc35312ba2c3c3628825226e3c7457b41c5811e0a3c1a9847312ba0e745964161811e11cc0b0811106a61b1441587b1089e0e3c4178703104a41a489b828f066617443838b0f29e22bac9c08af682c3023c1a986c5105611cc24c851d09c6132c3478d1b0565023e0478341015a349c52c8161000613349234161815a023c6938a57060609745a48161068229641a481c50f7e280c286869f14c208ec8a141c5969213348f88a23038a29540078eb514c10d26056830304ba2d241a0808f1a4e2964266901c82c302b41a0808f1a4e2964266830304ba298c00285f502c229745a48a571ede407c28687be82c31cb452b408f868202b45298a6d02c229dc047800308ee1e0c415408f82c229dc2fa80ad060609741a0800514da13345298b490d72023c5358f6f0f7d0586056834914e2294c1a08a6d021e28ac3dc913f015a0c0c12e8b49241e47d43df816114d10d26529834114da043c05683438d2245121a0c343015a0d043ab8d05261e294a1a1c0ad068226b43ab4341815a0c0c12e83218d422d242879282860702b41818a5306420dec5364321815a1a2c92a87bf00021d5c682883c860702b43458d5b060649543df800114ba4aa460285fd087a49dc52a4303815a356c52c835107861f3c095875725261efc8a08837227e47d49408a5484bb29ec6938a66839f073c12e40d9835a0c8462688f1285a0c0c06c8411297d0cb63518a0282c31d9c0fa40f78302061407b8160864720640f1421ba3de4bcc2a341238612189c2fa827b034e3dcc509821b22de39849468ff50ffe048c3c6855d037601941b0431d897226fa13bc6bb0b4e07c442a86db0be1045e0d082770a490376000850b205201cc0ec803d29e611f435493970d7a0c7406e84bd0982084ca1c85750a8205ac13440dd80020954343873b0bda176c28582f7005240a403984e109be549c08b853b0a6e0c8c0c280cb08660372191c171039610cc38f411789be138439d85e30a16045c2d8431d80024e5c03981d90a1640a401e873b04aa0bdc0d386871f9a05ac0b881cb0a8615142b4871e822f000439d94f304aa09343438565022e084a18dc15b10410bce256952085db18545f141e596823d5c0f283711ebd0966402825885cf1cac5e742d3a0221b847f1401b8a22006a164c62100c616b42d841af812a54f40d794da8577262c8fd8be0852f189c0d3426b895e41aa11cc2f3047254820f4c68d04d5079e3518678822f102c2f686710002138417581e929621f0c08b81e7005d09362a2853f165231840a4824c80df01dc037846884fb051426c426b8b2611ea12ad3990a1608e6043826a84071fcc47541eda3061b4a03ec07d006d071634c87a683870d747e64073835a0002015c11d023e01cc015802903da1612047c1c30a1a0712043c681054e03d418d4017a55e005a000c0010a1607646c0925a8003000429e85370e76142ca7982bb169207641b28087066e19f2000c50b0002023c2a0940b2051023e285823920510006047825500024c8c1014255811e43ac101c1d906c9023e12a850b0e764e64a79808f02ce080c13e816b0a1617b42178fb3052e4c0c1a1803c852f137c216427da732142c0b381d905ee05ac4f2803d1f65080e57a8327042e05ac10142558a161af439d85db0bc6022c61b41c38a160b4c13e854516922d8a06ec25501ba070c031427d8a160a5ca79939902ba0764313816702d60b2429d8fcd007a09f420b42c98cfe1bd416442d3852e189c285939705a6069429c909d097d0b4e39d8ec50a160a5ca79804305750b2628594f308fa2ecc25f946d0a7d0b0e18987528577142c23e8bb3097e51b42a042978c4e142c9cb93990472502c3d991a681c716cc34f80e284df44bc5f2426b8d520ee2119c35120e1086e2c68599251a003a108cf810dc23de2106c0a3064e0d74ab2832c80371a84a79801a84170a84a7081c905a608443c741ff8c2609ba0f2c309069a0db45a041d386b2059c0e941d780da041a0c4cdcf03123b820e9c29f082d0336066823e8363159c526917e82c303a4161410d81522d2a07ccad7175d03661508c02801f058458481d316260364086800f163e) (ReplayFast.packedGroup 6 0x28c88f875901ca06ec1c789b480732d941478aac8057092c0be402796923fc200bcfe1004e09740028b49016e0d6c00b805d0a8d005e5a4802706b609740ab811f000a00ac10d81a50a66005c01c804b04a62ed488080e31779012e0b4855280732d2401581a5002e009c1ad8fcd06aa097405b822d000a245c35d8a13035645bca448289042a019401c8173013609241c1889a8073096c30385292049005e1ad85d50dce41040b48017238500ae013825d000a2d2402b8542804f09743fb8917004e02940158c0d14662f9401c8c3c80572d240528027005628645138a491e3a15f41da804b0f9100ae052802b17b22fec08781dd01a60d6407882b51c9100ae052929101521c6c015829f06b203c415a95070f023084037c1dd1b7100ae56180391541009e0038b49122e1894967802b014a0154037858b0b0a0ebc01380b3024630345198be5155a043c23980a9051a31e4404412381a63c7410087c9144e0e6c4e840d397b2212c54a406f814a246c1ad806f152a2a840878d9901522742037c3550616375c7bf81a3064901565a48625259e001c48b86bb012a0d642a8838917f21614075910100a901768ce806f0f32017202bc0b706b6034c3cc853e800f015c37280071692408a079c2e107bd015e33b92d4800f1d5c02b80f30996001a079c0f3203e1b947f540f38db21b6c7f440578d42138a007c3590141001e33b80070db64b52003c00f00ae029c35186a115fa0c4c34f8c1504f21b8c510838103ba305c39480071e860c9ca9f83570016028202bc6bb0d421a7c5a483430dca1b8c02b86030e52022c7aa80f3141e1aac166835b06aa01344e340f38d421a8c5a483430dca1aec371869f00ae180c04587291eaa001c7a983f502460a1413a81e90d561174079806903e62c0461183130152374c258832715ea0d3405041f3815237ac2bb8e0083d32f5c0ee8aee82472d24351869f0d421a247b985a511fa01a42c68f5304c6098412f8c950bfa174c3f787e70fa220b409191bf2946308a091cb05207a0dac3594007920e001c61740578d421a7c3518b49068a07cc02b8b01160617d4aed827b03d2048c52c405786260e045ec8c210152077402b438186265504a818c1d2952074454f43458d421a7c3518b4906861b944ee8a251452289c18980050bea07a4af0854304ea2054069913f069a1b0a0f9cb0501fe0c3463280ac80af015c7a181f31ba50d0e5a486a30d4254f419381bd1f110b0e51480a917b5003e00786a1059a02041618068859b19dc1ad82cd24e1003e351869f0d42003a166c6db1f99003e14f82cd29b607444c88343029e003c57d94e900d10b361668069068754f4371805e861b308c51480ff03a20fe460f42cd86b20b347e686d90db63eca166c359056a068428e830d23ea0c4c415882f10621f4438187052946418c955858d04ea283c166834328a22bd479f42cd859a077461086230e520134628434386863b22186c34d056a06841868b05184628a4a6d953d03ba074c1a1c6db1d9d0c361a680f1053e068418694db03a226440a7800f29d22c3a186c10f061a1b9436d8e88861b0d140e98e3e85870d548fa882f0e06418c05691d509a22a3a101c03d14dd067e18b8faa83232cf40cf8b3f0586080c5668343035a01a48a08837227e20e414e819116760c3459b91bd069a1ef445d88ea861b0b0c1018acd068606b4034819116760c349464343833e2cfc2e688e724710c362c685a911d6067c59f910711c220e2161cb33033e19ac59f4255a27e11da0c8c19f03222cfa101c19f167e1a5c16e825511d6080c88388390fa22cf4638874a84ab067c59f825512962cea12ac19f167e2cbc30d869704061b3c41c88370fa244fc9308b370b524a3459e830d14d1080e0cf8b3f165e186c59e82c3033e2cfc34b82dd0cda000492a8b328073077430c8038833f2cf412a806904062cd40cf86a3159a043c1a1419f833e2cba1a9d1d50faa43dc89f8478833f09540348b3d04062cd40d083530702067c975438184062cd412a8069167a134447587f3092a2cec59b8381071a31c418b8a69053a0de21c6c25500d22cf41018b3509a20ed434786b510261e4c85c438184aa01a459e87f31676080c59a84d1092a2cdc2ff835303421a3c1c086b50d6e20742c687032622193a1c0cb3d061231c418b90ab14d10d4e59e825500d2188c31283811675080e59e825500d20d4c59d838d07222cbc312820287230d4c59d85f516924e0c5978f6f16650e3612a835316762cf4034869f070323ac3f98b2e86a70d4c59b85ff0c462d2435d8b2f019e022c259435386a62cbc5018a2316650d4e59e825500d21a7c35188eb18e248b440d87e90e662cba12acb3d04aa2ccc1a98b3b21d62e0459a435384aa2ccc2fa8f6f165d09561a98b3b04aa51721a9c6a114062cd40d08b3d08fa1aec1a98acd0bd229a401e831706ea1dfc1bdd13f0d8d0d4e3508a03167a2cd40d08d0511863f620c8c477104a40c40c842558c4e09540d3862708ca1014498901484ab178c5a4850d0dde12ac9c1422784aa00020ffd30d03fa2da41a8822703862ac20fec22715620d641a98a3703fe311413d81d109ea1be47b98a130512431c06d81fd17620eb44ba41ff844e2ac41ac829f009a0744a6d81570c0630ec98681ff108e05a40dd81c90862)) (q (ReplayFast.packedGroup 6 0xa2c0528715017a296a052c00306aa0d34a34832700be1afc0528a83138629f48f680a91512188c301808b0946373a052c355015a000c1a6946923ea20ac4178703014a02f48318a56817b0d54001834d28d202b48fa882b0e1602963e8876514ba272c34882e5294607540ee858d2b422ad2050c04b029e028423a8355015a017c4228b81150502860018355009602b41a6946900be007c38a8aa714b630448fa404b80060d34a348157000e0a7c2a894db2a7a082c18d81db029e1e9405e875707a2012a02fc003069a029414f822d0c12055c02f87e30636447c2f181cd039200bc0508007101a15441c280d4814308b43f181cd00be178c88f86f702a2203c33080a10512036c82340a58102000a04dd401150a29542fc886481270a1c8c6405385a64052025c0032a7a0744003855108e23f8400f8bff25ca2fe4049804b014a00140298c330dc20822029cafb108a01a2025c01f0096014c31f80688127017c0518bf280a7302c6068a1f07f23022025c69d034209b200fc23b0007000c33580528007012c3ab8351003e000c0ff8b87241e34143ea91d480a7012c3ab835100062d9c47480528097000c00f83510096024c106809a81270d341a88137003e000c0258093018a026e04d8190818b13d440780a3067e0b14485409b8bfa243c2fe92c7244207fa049c36700b63fc2048cbdd1e29021616f8609014600c4289404b803e1c0400f804b06da0d9c778805b8a6a3fb2025c01f06ce3e1a001c01f06a2000c5c38003026e0d44025819106a2110c5a6404b85be1de436a8837227e49845bc4003803e016c986804b026e0d441a6809116f6498441587b10fa202140018c3515ba0a740d6809b16b9024694682df0b1a16a40c888eb0bfa124c34693ad16ba01cc682405b809604dc1a8805b251a0b7c2d48191239a23aa02dc04b10d604dc1a8805b250201cc0c88b5512c22d1a02dc68b026e0d443ab812b14762d543a581ad0ce5012e00f813706a2012c02d8b8525c220dc89f8cec80b717d402581a706a2007c09b834d0d8220ac41287b10fa240c49e88085000634147ec805b022e2b72042c0731fe22d7408b836480970d4400f8137170e03fc118894b024606b456d401f8122012c09b810f069a040c00f81ad037d007e35086030c461aec04a859d012617a4407848108fe0f7420e8141003e0604042840c81271aec1b0808b10220efc62b4091826e012c0878351069a033c0d586a10c06188c35d809505be028c2b081830872175c0df82a30b3a024c045801f0122068411088bd11d6152c30c80c527762d8461a8ad0818b2de45b38b4d0bf203120d5c1030ead043e081875706a2043c0c891f5105e1c0c02091d4822f0a7404d410f82060d443ab810f00822e041a98122821f0d441aa81a1021e1e845a889a124c1043e1a8834d0096068409b82df24ee53c421e845b075210e41b080f10ada399c5aa810f15a9012e081804b026e0d445b781a1035607a408b819105be15b45bb41e996de2d6421e81e9032226848fa41e996b249dc9138b648357012c081835116de04dc0d581e916ca07cc16f897116ed07ce910819083d310f493b8930835706ac00d8b6483570684292920f0fa9060e2408093045d040e0818351019e2d24013804b069a188c15986e7021a37fa081c34d026e0d440818191004e0d8427a880f053a1a8c5a4804b22224e0c0c1860310a60bac03186550c9e0fc41f5854712ea090c32f418396ca47c45ac4103809604dc1a8834d05be182405185610822040c5a58b7714462d92081c6090146158420881e8809704dc1a6835103e6064430480a30ac206ac21e86bb012a012c013832916921fac2188005020614fc0c186e50a9d012e1a881f3032204dc0d5843d069a08042238477104a44dc93b80a30c120b7c5a38b43009640dc13a83f50b92108c86f93cb0b1a163c6394201a4ee17d45af8f6f168907ce0d5813706a2033c220861304f6437c2c6928d168e26f45a641ab86a217d406792cd04aa1ff209bc1ab06a20d5409b8a6b0bea3dbc10141ab86aa02b40d5892b06a20d5492b820283570d441aa8203007a0d340d58a7121d629b40f491f1032107a65a486230c06028c22e85af25622edc2898427043906ae1a88355040606849dd80ac81c707944cc89b881a717dc518409b95da1ce4a9440558136034c614812300aa2d6c51488270bf217f407140d38246526c069814f0246015436e8b5a824701541a88b5a81cb2d2414c40e3983e0b7c03440d380aa2d6c1a880d303be303a069c0d31692029c0d3862317b6068402a8b5b06a2257c03484050c0202d2069c05516b60d447e6835d013702b402a8b5b02a628a202ec28f249d01561ad805528d20174a6d80ad064e06f41aa82111f99017602e8c0f00aa026c0d3862300be4884034409b80ba0d6c02a9469160a001c0ab8fcd06aa02b42a881d301422fe4186405580ba015428e8b2a80bb28a4037837f17b602a40af80550a3a536c1ad946925ee02b419381bd13320d5402e406f82be3b2a02ac0a700aa30a4514861d00de1f6c9b48c0e80df2f6c0538055185202041a5806921f6303a02ac02716920d7c1618055015a06f4193835506b601766e3916925e626e202ac02705860d7c5828a2906b20a7c02a9507056a01bc611405781fe00862fa80208097) (q (ReplayFast.packedGroup 6 0xbbe940801685d7131400b42e59176005a170c853002d0b7e24e80168427084c00b42dba27a005a16bc631002d0b4e4ac801685970b2c00b42cd98c2005a162c8c5002d0b0e2458016856b189c23742b3988e005a152cc51002d0a8e6218016853f17bc00b429991fa005a149c433002d0a361f480168513543c00b42878abe005a142c85f002d06ce0d9801685074ac400b42799306005a139d0eb002d09be728801684db317400b426797be005a131cb1b002d09862b5801684bf0de400b425b8aaa005a12ac2eb002d094e4008016849f521400b4243896e005a11fd3e3002d08ee1d3801684634e2c00b422f9e82005a112d147002d087e84d8016843b16a400b420f8b5a005a106c5ab002d08263258016840f192400b42058c8e005a101c643002d080631e801683fb18ec00b41f38c72005a0f5c637002d07a6311801683cf188400b41e58c06005a0eec601002d076e326801683b3117400b41d188c6005a0e2c461002d06fe32b80168137026c95841a7834e06aa0dcc447086d06ae1ad80a4832b000c1e240a186ae02820c9c4fd10d9021e043813283071a546364181969217820a8cb492585050e5a49382821b000c36140ff843e0c12073c6a901cd02de0018098808b081c38882070eaa1db418f82250505005e00b80030d8a20bc38181a10a46005c26a80fe805b000c362882f0e06068429184d70a4a20c4382837706ea081c0648044802f00b400b80b7228200e641b913f021d00b600b8143005a02dc3358c0c805b0d2c01c802d019d00e601c8017016e00b4001893f228220dc89f91f5237a274450482df148500e60168143144d00b60168017065602da016c143005a0d2c5ac402d8072005c05b8413106e44fc8fa8757005a0d2c93b8b4b06ce142201cc34b002e02dc2098837227e47d4016810d06ce378c8f79276805b0d2c59d401782861d5c5a48151002e060401c8b6508220394286802d24160f1c4758b4b076a47ec067810d1bd100e60c081510eae2d240a1803914661044286802d24160f1c5249143143100e63ab8b49014a1d5c0c1814f01ca054400b81e717ca187c05482250302009c35d8143069a0d741b08aad00724afc3ba87730ede1d3c503883104e630f481e81d50c4a52442738bad248208fca774183830211cc3ab81511692060c5f280a90c3e000cae587750eee1dbc3d18735106206543618fcd0b82170c1ae843b155a127c3a1418383021d5c0138b4902861044286802d004a482c1e380b30306064c1f08df901522a54a70835d0392152415a41939726229c5e241838eae2d24208876725861aec9438681080a00b493b80a308be45f40e58909041e1c620c0c1430eae2d240a88c0d144e2f640548411004a02cc6fd4151852a1d5c00b800312d902de0a18c2702a2311400191df179a0a545c280b70ead05461a581510eae000c00481c282a32b240a18c2702a21a3c07f41518286309c23981c51709050e3ab8143000605440c08073272e2b245e6903d104a41a40ec8b852b5a0cd20c0c151028631140018c070d89054600187570cd648e406e826e828709743ab4141804e1bc209bc68b0d2a015209aca6f13922a6c5488c63156104ae16b8336825348647ef41238006070a08bc131026a3c3a087c0030d89040e4c5941f07bd036e3a0828281ab1a9c2c140c5830a050c0f2405980060162048c00301220c9ca8e9032812302441a581fe81230a9441080b7029e024205ec16b1f9902960018fcc813708749db408ba1522e0c1be405f8bda00a401692ef0aca099a025c5e30bda1aa426384c109be47040f58292808b199c3ea852507b2526439b86c524423d8441584530f621ea444f870d025201140c9401fa44a01a2001c08b0136017c001804b016e007c1aa80a514b61c54548861b226a41da052c003003e012c14f831b069a026c10581d106aa02dc1e0805f014a076c2a886a5018a02f45d740c5a3ea2094884903117c64a7458540bd97162ea45d587bd225d0296001801f00960d5405b83c10136017c63392a88137017c001804b016e007c1aa834d054a0c6c04583c10136028486c8204814308b435f84f3037207240ed409b86aa007c0258003016e022c02f80ad0e2a238c4e4408b8cd6017e001834d00be51a402580b71d96053c045801f03fa074431f8bc30bf23dbc5cb408b803e000c0fe83550c7e2a3202fc05f261a007c001805f03fa012c05b808b29b607440a781d3001e165caf140918c7e2f3a045c3550851017e0258003016e007c35f8355000e005c5a4862321d6180c1e8808b05b60c9c02f8fa70be647c40de405f864e13dc54892351391012e1a683550006007c02f804b01421bdc04880ad15022a3434592930f5a4a2412789b300d219940a7876515124d6441082a514aa026c40385f312422a1c0ee89c28123000c00f804b0dee0242050c003003e012c37b80a10123536c3ab8091053e0c6ca9e86bf0a2a02940e991f6814b025426182ef0949024618a8167012102860258355015a47d44129031003e000c05081fd0d164bc44e440a1a3ea209489b8003014a3b2a025c003069a08b4a34804b064e02841a3814f1f0e007c02f84f70c7e17ca050c3550096017c001834d28d20284525831d097217cc4798a56814b053c7bd40a18006012c1a6946900be007c1aa80a11042) (ReplayFast.packedGroup 6 0x2c98c80150dc2080c0068fb1007a08d416840158036001c0059319012605ac2888acf28a2059c05a81e9017a00543758677014102f600d8007012605ac05a84fb01c6049a005c01b0126001c0b5816709f6002c05e82d50cee0344062822e81a3001c049801b02d61b8403740bd800e024c00d816b016a00f405e86e11f6102f605a803d012602f400d400b8b02002a062c01b0126001c0b5816903ca059c05a84fb03d21aec370836105120a6420c843f156e0b1200dc0930036001c28880b5018a0d3427e814f03d21aec3ab80d70dc2034413882471892317c0208c2503421dc2068c00701ae1b843ab809300362ff406881e281af001c0498511003607a406b80d101ce1ebc07940e78036001c04980d70a2213ec0f486bb01ce4b6485286451782049434340e78126006c06b80d10d91038e21c8360818b006c0038511012613ec05a80e3087203c406280d701a20d8407340c5800e024c27d80e30872144407886e101ce480406580c481cf000c24b40e38eae006c0038511012602d401e8fcd17a61b8406881db092e09c407140b582be024e04980070a221d5c0d080030d8a20bc38185251916148a049c1e903ba101405a40899cda3aac0c68de4809f156c2468e031b1606347024007803607a4049839901fe04140038133009e169c17c808908fa175c16786871212039a044c1e9012603fc0828007009e169c17c86a3277e0e643ab801b0d76161417f8089178217743378502811306841808c5f1e1d013e00d800700ca03fc3ab86bb01122daa003c09301fe1d5c00d800707fe01641938e9d009e47bc0c4400783d2024c07f8105277e1d5c00d80070b4e1e2408e8bc10b2a013c13b8058800f024c07f875700361aec08b80070fb6022402c8327009d045e0f48361020b306c2da8a3d076e07c2044cec5265e022414f40ff8126140c2829029090a102c9da944110ad028620b812681273fb40ac811901fe05aca2880930502051c98c82d8812703fc0b480a102be05640ae811705a605ac17b816729e6024c3ab801b03d21aec217803d03ca0f5c0828fcd0db60a9c02c8210820b243404792ef020a3d541e9411783d24db408b8119a9e6107208bc25b178103fe050875700362dac8f788dc8143024c3ab801b01de2b3c96c807500da53cc5b58467083a07d2049c01b03d21aec60d847d0cfe4a64077809300e201b48d381190c8a1a1c17591b2812707a460d801b0cfe11f494c87570d7604ec049815f147215c2049c405141a2daa00dc11709c61f9400d80ff07e2523409f81490a22024c8cf917b0b4d024e288847d0d42131c0fe81e918361aec2ac80a10a0210248e0821d01260582050c2070a2247f40cd401b89c611f428881e918361a843f286bb02ae096c694815b02f6069c2038b83139e0a940af84dd02b2006c0b68bf101421a1c11c41a7a8ba138a0bdc4e30dfe1f94271847d081610245c189cf054a090404990af02c31a1c1ea415ba44a138a0abc4e30a2211f42f68500822f07a411b84e2820b01a454788f3138d031e123824903090286181818481270cec1d8836080df000c7d840658d460892026c27513560dbc6eb404785f208e44848686801f01bca6d835b045a011c04d94a703ca074c10581af001d011e1ad813102c201bca6d815b0fb608b41ad8f6b02ae1afc0f28093009a069c2368065099e059c082816d039a00bc007806305960da405886f704b20f2410380a1018e14741c392d90a36011c4cd817b022e4d2c2cf41a786b601bc116809303ca536c0ad87db1ed602540ab86bf28a60da405885c701420e2c28d81a704b2408a0d3c16911b90586037822d06b63dac1b4806f29b6056c3ed835b0142203c96c816102d2032c28d88dc82c31afc03787db29b6056c050835b101e103c1168161034e0794026800f0a3609641c183e2834f0a5c5e8851b182505861ad806f09ea536c0ad80a1081e1f6c1168f6b02ae1afc0b3841917fe0e2c0b0829712ea0ad41ad81a5010614cc0f74161845a1afc0f2804d04b225d2037c1ab00de08b41ad94a7064e0164001821080df01bc0b081a7000619ac27886c4834f0584583806f010205843459255140200e4978416186b60584001831882c30d6c05b4131852e0292095c15f06cd045e08b86051dc1006e00d803c824f00f47e641178262049c08b812d199e39140958e08800f001c04d82248033079400c82c88297012c343407982960344193862900f2094c0af851a80f3052c068898b0c5214ac0e281d903a2058428d8ab303d208fc03c83a51135058628683668297151ca22814b223206fa0a0c00307850186683957280b301644cf80031ec213da02cc99f0972000c19581410136001c0d38143149601640d086c5037a257c417851118361c0c030852309aa2baa0a0c4b90656023c18b8adb02c206f4350851106c20502195d51d06561a2c18b808f065a186c4cf432d8972000c32c85fd01022952195c0ad2a3a267c897837b106d069e0f4809b8c4e069a00bc09b002d015e3138056801f003c00b40938126005a192c32d002d0b26164801684b3096400b424d849a005a13ec62704f90136026801683eb07d400b41b58c4e06d218fc5bb002d0c762d8801686370f2c00b43158ae6005a189c97d002d0c369ce80168033006400b430586c6005a030c061002d)))) (q (q (ReplayFast.packedGroup 6 0x3c541b88ff11f4e47bc3c486c8802b00540af80010a6a00540b384fb0a1a1af40b58fcd007a3fc420c8364802b000429a852f004a005444d8025085a00042859149002a14bc29985350a1a50b40ba82651f9a00ec01e80d906c90096000852f0a6a00a4012804102ea226a012c07100ea01dc01288750052000429785330a6a142c28687db00860d9c01dc867019625d40948068804b00a403a80010a5e14cc29a850b0a1a0fcc01d80950fb601149798024808b1af49da84b528be04741118f54807700a4000852f0a6a142c01d8043a85a226a020c34b024d00ee00085350a5e00a401d807500e245ec076889a8077000429a850d10ce00de0078366805300041f580050a6614d403b807101062ef2002c00f0009005691f952f0a0d00160028015000214cc29a850b0a1a06940d182c3037e0b348b4836728c2219a012c36710cd005600a80010a6a05d40524015800a0054a9994150a0d0056000852f0a6a226a002c16b000214d405240018d7a005417b81a5034653cc0128029006e0d2c0208005000201cc23e86a908021cec814803d020e00ec34385db02d6017c161808b0ade071c21684df04d1010601b8015062605a49df4005802a0bdc01b800505420d740f281c90cbe1582002c01505ee00a49da834b000a0094a20803d008205ac1b38c4e80830d9c7d9403786960a5c7f98367000b005417b800b122e09745a480e5000a013c0a881691f9a158401e4015802a0a5c01b403b844e1cec17b847d0296000200ac037002a1cec2f6822729e60bdc000847d0d0e012c08a803b0a82137c115806303960a4c04f83048077000429b8212806f00542a1873b05ee0004113868708fa012c9cc8029010e1af40238ff2802b005417b8025006e4cbc61b85a702be00ec2a18b4906cd00ee17b8025006e4cbc00a8042806f15145a482f7004a005405985a7025630da00ac01505ee00a4a90854316920d2c1b34015a85a0bdc014811b023e548409e85410a86009403680af00ea53cc620801501be494c1d28332802b07c488b88ff036e0afc01e8fb302e20c1438c9482802700540058b49014a00ec00b85f50006026c361882d0fbe004c28780372416033c67b88ea8027000c00a800b0bea2d24052835d0d8620c43828825105a1f7c04d803b002e001402081970a8e10f49668013019d01069b88375019e0c5c6e689c88077002c0c0804f044e001200ac7570076005401f8295008226b458740418006068421c847100261b144158825105e20c43d890690e061c143c5837506ee26b414a800303422f9c4bc92470a4a135c2698449008900ee3ab803f002a00ec4d680ac80770a541a7831702a628d200ac04102421d5c0038015079a408c2888053000e317c01d8c2480a7005478893430502403c93b8fa300a60c5c4c44041802a048a01fc057000e048404d80150eae408c155851100823c449a1900f24ee00fa02bc00f0eae068402b8065005a2d9a032c10f105e1c0c682852280af026c2fa8003021a20c4382875703424dc40674053887a49dc0b1404f96920394286816b0a8500ee1fd85c30b7e171413d80a9250a1d440dc4027a88e014a009c037002e0a5401d8027000a2d2410d801301c2287a009c5f50d1e13342398d251bee004c0548123139100ee14a803a806f44ac01b803b81c2284201bc01704ba009e68293730ead005e04d85f5002e00dc05387eb121e009c2fa8f6f1436017498a80ad06522e5201bc09b1c3244ac5f380030342015a00bc09b002e2d9c013c0e11469005e00b809b0bea0c4200bc0550006202c20f40158dee0a5c003400b801e002a006c1d905be09b2005c00d034a002c0b381730346009c1b0827301fa50b45a4851d000e07a435d86a300ca14cc10d82df0d0e03ac272843917fe005400b8de51bda01f469e401780fe063473b8d4b006e39b200aceab1a9e368c3da8eae801700340d281a304e62d24013800703d21aec01d800b0a5e1b94299916905be005c34385dd03ca098c2ce8014807700340f4800b03ca087a00ac04f01110046107820d00c500360058011001a05fc0be80cb004e09cc5a4800703d21aec122828305c20a2406687dd002a1e2401d401b8a8e0bcc4c9400d802209cca16800d002b2d244c9400d84e62d248b491ef0a8e051400640118016001c00a816d169200442a386bb04f22acc0c9802702de144c046824304e61b9435d80f713710056005800715662d24008801504f2064c0f486bb003500ee391830f1f3d006e0638298802b009c00586e50d76001c0f48b490022151c100859d04f20254338845104e60a1c2a38ab303260b5c046816501d207141b0807902990046003802700161b940f486bb00360044559932704761672008c015001600440c28273000e2acc2958b4903d21aec186886d048e0c5200dc015001614ac5a481e90d760b3406381be8023005400580270dca001c35d81710022042407a8095000e009c29582732832291c3728b49003628b4343823100760d8200dc00704e62d2418a4015800e05b40b785130d7607a40f28558801b0a34274400b969201941b08026800f001c5a482730a1a0c94005854316fa039491591fd11b9002e0f48007028619d433b8669064a03940b3816b082e245c28680270d76016401e87cb1f01001e003809303d202d400d816702d6) (ReplayFast.packedGroup 6 0x540d281a30062003c00c803505f900de0108015001600dc02285330a6a06fa022c021002a002c01b801310ae05a40b385910a7a0aca01bc44503c63704026833d006900c61578059064e00dc7c3402d82ce073a008d5b90041002e01082af00160044022802d02a600c2008c00f0042002c00880dd0cd60ce45b3400b8b1a01a4010801101ba01042c6800b00a64e1a005c02100220374020858d0016005c32e80150042076400186c5104a44dc14d400b80060ba432e800a80a7483c40a401180420054008803f85de0012008c021000600442c6803f00aa0c5c0308008807f008400882af007e068c0139427033e015201fc027055e00540108267007d004600a8021055e1264035806f000a009c008803f8a8a0fbc2a19445238d0046010801500de001400b81a3034a004401f85fd23e2000c02080530cb1006e00a80210d7e07640ee891904ca057c93a80cb02ee19bc33a801a80970054025802080df008400a81d900d612648239277004e0932035c06f002a00842c68017000a00f434a91f1001e01aa037c03d002a081c102858d055e0ce40018069228220dc89f91bd0102028c0d98b7880d724fc1748b6680d34b8497e891e80cb0adc7114063806a3fc2030c1fb17de20542df939e80bf0ff40c7405d888a14d442b405786ba003c01a806e80a7186c176404f8a3a0082025c02704dd01260898100808f003c00b8047006a016a023c00f06ba0212003c0070479011600380908087001c09a4041800e07fa01fc007030500f6003930c8073001c5524037800e0da201ac00706cd00c60038a50805b001c5c34027800e146a012c0071531008600386f7005a009c28c80210fb606b41b2802525e600c40b580a48063001c28c946710ce12ec1a04025800e2f42010c00f000e009401080270dee1d5c0148367016247bc15d826b07c900a60038028804b001c01686f702be1c02010c007005a00840af816b007a0262010c007005a1bdc00a8d89087e00940bb946700421024ab682cc804b001c0128098805b001c28b8027804e00ae0038036804f001c37b8ff2802723740b58856801740f485b86d6800f00540058757000e0cc400a800b007d001e00a8007004e004c0158be68027004c00a800b1a0a3d14087402b852a2d32013c0270006199c3bf93210025009e0138015000e00ac009800305ba115c158402b89de009e00a800716ce3c743e6882f021d00862108975002d0056001809d002a0d74098401f86ba203a00ac0150026003c00f82910bea000c010933529760c1c1859061248a532c41587630efe1fc40cc819d030e08842e582290eba0dcc01a82e325ae0af413a827f00921a6c0dd81c103c21c6456f873f002e112c384402180260b74047401f802a003c00985f50006007c0138a71034200845354027808629ac7b78a6e803f31940674015801e005453d801f169e4cd441687df0f461e7489f88f711f617d47b781ff01ba2d740858027002e49dc21e92cd13f5009e2fa844107ee0bec83e841501a601ec13f80c0802b005407089d4802b17d4007892b266a0a3c91e8825029e055483481ff0f3e172c007892b003e009c00a802b005a032c0048028805b007c00a817d215a002413e89550e3e03b2015d33510561d740dd82c101f600ac0bf402780024cd4415875d24ee53c482d843d08b214cc3378adf07522fdc2c680fb25464d5a00fc00f1256007c00b8521104a41a40138abb16e6017419a8f3d03fd009e007892b0a4220bc381882d0fbe0e5c00b80a30c1217d40da81a1005a49dca78843d07ce009c1d480312796416c997816f02d64b3405f8db31c1601ac6ab8f070a4e04bc154809703621c5a016c1a1001e24ac0ff81df00422d3a013c0a30c1249dca788125087a0e842f2860b032a09d412b81cb05ee09444fa401f8bea003c4958757034211343654017802e003c0c84017802e01045e7801f151a0c5c1a78bbb004e01a406e82951761009e00b8041179e007c6168a8c803f005c020800306ba0d2200bc0170016001c00186c510561f443ab80131fb200b45d740178136064400982dd002e0c844ae8068802f026c0c88013052217d40018017029e48f200bc0270136064400982dd002e007c2398038802f005c00181a10041009e04d8191002e44ac5d38447004d005e022809b0322004c16e8043064201a424d8016808b026c0c88013171a207c5ca40438a1a0002020c00f0d9a0d9c02280410322000c1c987c7008601a435480dd14022ebc36888990d160504119868315020a2c12f8060808b0114023804300d2010436686f7035a0a7404a90231a6613cc20d8471203a34145d782ad178d011e02180690eae01140c580410d5206443668095035a0984173868b258e4954341404583220ce40568a7d0d161cf2021c879032101060208191008616246ad80ac808701040c8833914a90106366835d016e0d740018fcd052e000c0c880050f8e03e201dc545283e151a01cc11115c9001600280010a1604dc01c86d2804b0d34132803c800b00040058025069600ec14283670162378c10c80050a5e040a002c00b0002009401d834b06ce0a14058850b0b0e001415d827107bd00ee005930c80530d9c1ef4025804a002400a80010a160fc400584e916fa04fc05885b91315009600480150002142c2a382091ee6)) (q (ReplayFast.packedGroup 5 0x2a3a002c3a3052606ca000c0150042004c00380010a5614b400184e1034601b40028fcd003607745db8313015e05c40144007803a007c00580210006004c27084c9015a008c02080390d1e1b1441588250fa244dc35a8f1d000d008e010800b0046005c00980ad0006051427081a3001e2fdc0a7804308ea017c3878a8e8047002c1634013802a008400581a300ae02b40098279002e2c1c010800b002a015c0d1801304f2005c2fe800500823dbc01240138016008402b80ad0006004c00b903d104a40c4004868b25e2155c4e240138016015c0568013003a00f40108015001607740ec8bb7208e100c1d880a30d16000c03a92e1106e44fc36185c5127a06cc13a81ed0612008c017890903aa2b8c4e487851389008e01081a30091007600580570033003c0474013802a0bbc01040118bfa52d2005c021002a00c4009801905e2004417a800b23de019c09e8255042e07dc16e8f671e8e3cbc6ef81f90176036a005c015003200441578013027a0cbc10b800b05460c1400a804f003200441578013027a0cbc10b93ed00620bc417a800b05ba032c0338f671fde3f8c7a38f2f07b603240fc87470f56115405581a91fd9006600982af215a006400780350046007200cc01100320d6c01080351ece3e1c1b88ef10a663fb200cc0190056008e0328f8680330054005801100560a8c0188019002a00ac0058011049e3d9c7c38fef1fc60ae4711837103ce0f6c356824b025a419c7a38d6b00663a9200cd38d0039004600c8010803b00d47d84019801e00ac031805b004100468b4801100563a949318ef080230054010801d0046004c016801124ee0012008c021002a004c00c801d22d2008c007802d0076080c0f58037027200c40088026806f013c010801301de00c4005811b28aa126406e87f501aa114467a8c8f1a3e332c69780b90d5e05e4061402d8042005400581c503b607cc18e801503e6006401881390022009c35e84fd018d008e01080150a82076c2a1401d802a0084009801d027e137c149401d802604fc96c942d048900661578cf080270084011801d00260abc88c81a3003100760108023005a00742998050803b00840168023003a2372016c0150042008c00581bf00ba0054010800b037e008c016805b03c500b600a80210046002c0df8035005a14d40018322805b00d419e80031f91008e1578013261202c2009c02d00260abc06592f3016602c40be802303ad00b68fd80138026006601581e28027008400980190a6a00ac7f64013804200540d180370a6609540098857042a00b200cc0150032002c18d804502d6154a022c015039e05cc18f40198042) (q (ReplayFast.packedGroup 3 0x17f400180ad0d8a209489b92c720560102002c0210016000c02b80ad0012004433585ea800300040018fcd06ba002c000800700310006010800b002a07640008057015a002400780a3084219ac5378731000a2aa2003c01500420764001800700023f34009801b034a05dc9a3800c8037008400a81dd03b22edc1338547095e02cc4c94013804200540ee81d9176e05ac0b882670a8e0b6c21085d9094e100c16693270801001e01080150016001c02081370da620dc89f88390f76000c81e8027002e09bc023800f015a2a6c548808f099a0b942db8aaa800f001c9108016800f002c01080030096015c00492930f0a) (ReplayFast.packedGroup 0 0xa8021007e000c0008017000a070c0058001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34276 : (runProg 6 (evenMask 217) (s34276,get4 s34276 0) p34276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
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
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7822 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z5250 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R (R Z5747 u103 103) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R Z7036 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4254,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1202 32),Z5355,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7286 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4472 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1390,Z5476,Z1390,Z1390⟩,⟨(R Z2342 u110 110),(R (R Z6553 u46 46) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,Z7468,Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4650,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1689 65),Z5580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6877 u64 64),Z2658,Z2658⟩,⟨Z3616,(R Z7694 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7848 u64 64),(R u65 Z27 65)⟩,⟨Z1023,(R Z5278 u87 87),Z1023,Z1023⟩,⟨(R Z1972 u110 110),Z5807,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2833 117),(R Z7134 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4294,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1270 121),Z5386,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u47 47),Z6162,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7358 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,Z4510,Z546,Z546⟩,⟨Z1422,(R Z5496 u124 124),Z1422,Z1422⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6678 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R Z7511 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4692,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1744,Z5676,Z1744,Z1744⟩,⟨Z2683,Z6925,Z2683,Z2683⟩,⟨Z3682,(R Z7724 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3914,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1113 86),(R Z5298 u87 87),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2033,Z5831,Z2033,Z2033⟩,⟨Z2899,Z7195,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z346 4),Z4352,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u58 58),(R Z5405 u124 124),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7400,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4544 u103 103) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,(R Z5533 u103 103),Z1487,Z1487⟩,⟨(R Z2502 u110 110),(R Z6730 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3501,Z7586,Z3501,Z3501⟩⟩,⟨⟨(R Z887 u22 22),(R Z5194 u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1814 u103 103),(R Z5695 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),(R (R Z6978 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R (R Z7755 u46 46) u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4220 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,Z5322,Z1135,Z1135⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨(R u57 Z2926 57),(R (R Z7253 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4395,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5445,Z1355,Z1355⟩,⟨Z2275,Z6430,Z2275,Z2275⟩,⟨Z3247,(R Z7441 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z644,Z4623,Z644,Z644⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5560,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2598,Z6834,Z2598,Z2598⟩,⟨Z3572,(R Z7649 u47 47),Z3572,Z3572⟩⟩,⟨⟨Z940,(R Z5216 u87 87),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5726 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R (R Z7006 u31 31) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3780,(R Z7782 u31 31),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R (R Z7831 u47 47) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z5254 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z5790,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7079 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5359,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u42 Z2138 42),Z6078,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2999,(R (R Z7291 u47 47) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨Z1394,Z5482,Z1394,Z1394⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨Z3351,(R Z7476 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z707 15),(R Z4661 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1700 65),(R Z5654 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R (R Z6882 u47 47) u64 64),Z2663,Z2663⟩,⟨Z3633,(R (R Z7704 u31 31) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R (R Z5282 u87 87) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1976 u110 110),(R Z5815 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2878,(R (R Z7148 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z301 15),(R Z4302 u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨(R u121 Z3041 121),(R (R Z7369 u31 31) u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4524 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5503 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z6689 u46 46) u47 47) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3422,(R (R Z7527 u46 46) u110 110),Z3422,Z3422⟩⟩,⟨⟨Z811,Z4705,Z811,Z811⟩,⟨(R Z1762 u106 106),Z5681,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,(R Z6937 u31 31),Z2693,Z2693⟩,⟨Z3691,(R Z7730 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4192 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R Z5303 u87 87),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2039,Z5838,Z2039,Z2039⟩,⟨Z2903,(R (R Z7223 u46 46) u110 110),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z353 4),Z4356,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z5414,Z1328,Z1328⟩,⟨Z2242,(R (R Z6334 u46 46) u110 110),Z2242,Z2242⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7414 u31 31),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u68 Z590 68),Z4594,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,(R Z5537 u103 103),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6745 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7617 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u86 Z895 86),(R Z5200 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z6983 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3737,(R (R (R Z7763 u46 46) u47 47) u110 110),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4224 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1150 u31 31),Z5328,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2079 u103 103),(R Z5863 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2930 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u31 31),Z5450,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6493,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3258,(R (R Z7449 u46 46) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z680 78),Z4630,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5565,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2606,(R Z6838 u64 64),Z2606,Z2606⟩,⟨Z3579,(R Z7666 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z952,(R Z5223 u87 87),Z952,Z952⟩,⟨(R u68 Z1859 68),(R Z5731 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z7019 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3789,(R (R Z7788 u31 31) u47 47),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R (R (R Z7837 u46 46) u47 47) u110 110),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z5260 u87 87) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5795,Z1937,Z1937⟩,⟨(R u53 Z2809 53),(R Z7117 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,Z4282,Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z5365 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6090 u47 47),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z3003 57),(R (R Z7303 u46 46) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4496,Z517,Z517⟩,⟨(R u32 Z1400 32),Z5487,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2439,(R Z6642 u47 47),Z2439,Z2439⟩,⟨Z3357,(R Z7482 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4672,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u42 Z1717 42),(R Z5658 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2668,(R Z6908 u31 31),Z2668,Z2668⟩,⟨Z3644,(R Z7711 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u117 Z1067 117),(R Z5287 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z5820 u124 124),Z1990,Z1990⟩,⟨Z2891,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4314,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1289,Z5396,Z1289,Z1289⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7387 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4530 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5523,Z1447,Z1447⟩,⟨Z2488,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2488,Z2488⟩,⟨Z3460,Z7540,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z840 65),(R Z4709 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5686,Z1770,Z1770⟩,⟨Z2705,(R Z6943 u47 47),Z2705,Z2705⟩,⟨Z3710,(R (R (R Z7737 u31 31) u46 46) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4200 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5311 u87 87) u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2907,(R (R Z7234 u46 46) u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z367 68),Z4374,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z5423,Z1335,Z1335⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7425 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4604,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5551,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6778 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3542,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u86 Z908 86),(R Z5204 u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1828 4),(R Z5717 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6990,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,(R (R Z7767 u47 47) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4234 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1154 u31 31),Z5333,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z7275 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4409 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R Z5457 u103 103),Z1373,Z1373⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6517 u46 46) u110 110),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3263,(R (R (R Z7457 u31 31) u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z686 78),Z4635,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1623 32),(R Z5569 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,Z6864,Z2610,Z2610⟩,⟨Z3591,(R (R (R Z7682 u46 46) u47 47) u110 110),Z3591,Z3591⟩⟩,⟨⟨Z967,(R Z5228 u87 87),Z967,Z967⟩,⟨(R u68 Z1864 68),(R Z5737 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z7026 u64 64),Z2753,Z2753⟩,⟨Z3801,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u110 110),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7842 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z5264 u87 87) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,(R Z5799 u124 124),Z1951,Z1951⟩,⟨(R u53 Z2819 53),(R Z7125 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4287,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1254 57),(R Z5372 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7333,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4500,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1410,(R Z5491 u124 124),Z1410,Z1410⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6670 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3376,(R (R Z7487 u47 47) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4681 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z1729 42),Z5672,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2677,(R (R Z6913 u46 46) u110 110),Z2677,Z2677⟩,⟨Z3671,(R (R Z7719 u46 46) u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5292 u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2002 u47 47),(R Z5825 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2895,(R (R Z7184 u46 46) u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),Z4340,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5400 u124 124),Z1302,Z1302⟩,⟨Z2233,Z6294,Z2233,Z2233⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R (R Z7394 u46 46) u64 64) u110 110),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4538 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5527,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2498,Z6716,Z2498,Z2498⟩,⟨Z3488,(R Z7577 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z859,(R Z4725 u124 124),Z859,Z859⟩,⟨Z1788,(R Z5690 u124 124),Z1788,Z1788⟩,⟨(R Z2716 u124 124),(R (R Z6967 u46 46) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3718,(R (R Z7744 u46 46) u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4210 u87 87) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1126 86),Z5318,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2067,Z5849,Z2067,Z2067⟩,⟨Z2911,(R Z7239 u31 31),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z378 68),Z4388,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1339,Z5427,Z1339,Z1339⟩,⟨(R u42 Z2256 42),Z6382,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3243,Z7434,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z632 78),Z4618,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),Z5555,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,Z6812,Z2576,Z2576⟩,⟨Z3559,Z7637,Z3559,Z3559⟩⟩,⟨⟨Z928,(R Z5210 u87 87),Z928,Z928⟩,⟨(R u4 Z1836 4),(R Z5721 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6998 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3762,(R (R Z7775 u31 31) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4242 u87 87) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1190 32),(R Z5337 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6033,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2939 121),(R Z7280 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨Z1384,(R Z5463 u103 103),Z1384,Z1384⟩,⟨Z2332,Z6526,Z2332,Z2332⟩,⟨(R (R Z3314 u96 96) u126 126),Z7461,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4639 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5574 u124 124),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2634,(R (R Z6870 u46 46) u110 110),Z2634,Z2634⟩,⟨Z3596,(R Z7688 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5232 u87 87) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z5742 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R (R Z7031 u46 46) u47 47) u110 110),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3823,(R (R (R Z7812 u46 46) u47 47) u110 110),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7826 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z5251 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z5749 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7049 u46 46) u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4256,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1205 u22 22),Z5356,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7287 u46 46) u47 47) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4480,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,Z5477,Z1391,Z1391⟩,⟨(R Z2344 u110 110),(R (R Z6554 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R Z7471 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4651,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5581 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,(R (R (R Z6878 u46 46) u47 47) u110 110),Z2660,Z2660⟩,⟨Z3617,(R Z7696 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u110 110),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),(R Z5279 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,(R Z5808 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2834 117),(R (R (R Z7141 u31 31) u46 46) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4296,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1271 121),(R Z5387 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u47 47),Z6174,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3038 121),(R Z7361 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1423,Z5498,Z1423,Z1423⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6682,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3413,(R (R Z7518 u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z797 78),Z4696,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1750,(R Z5677 u124 124),Z1750,Z1750⟩,⟨Z2684,(R (R Z6928 u46 46) u110 110),Z2684,Z2684⟩,⟨Z3684,(R Z7726 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,⟨(R u86 Z1114 86),(R Z5299 u87 87),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2034,(R Z5832 u124 124),Z2034,Z2034⟩,⟨Z2900,(R (R Z7198 u46 46) u110 110),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z347 4),Z4353,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,⟨Z2239,Z6322,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7409,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4550 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5534 u103 103),Z1495,Z1495⟩,⟨(R Z2503 u110 110),Z6733,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3503,(R Z7587 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u86 Z891 86),(R Z5196 u87 87),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1815,Z5697,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z6979 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R (R Z7759 u46 46) u110 110),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4221 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1136,Z5323,Z1136,Z1136⟩,⟨Z2076,(R Z5857 u124 124),Z2076,Z2076⟩,⟨(R u57 Z2927 57),(R Z7254 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4396,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1362 u31 31),Z5446,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6434 u46 46) u110 110),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3255,Z7442,Z3255,Z3255⟩⟩,⟨⟨Z645,Z4624,Z645,Z645⟩,⟨(R (R Z1601 u87 87) u96 96),Z5561,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2600,(R (R Z6835 u46 46) u110 110),Z2600,Z2600⟩,⟨Z3574,(R Z7651 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z941,(R Z5217 u87 87),Z941,Z941⟩,⟨(R u68 Z1853 68),(R Z5727 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,(R (R (R Z7783 u31 31) u46 46) u110 110),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R Z7832 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R Z5255 u87 87) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z5791,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7081 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4270 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z5360 u124 124),Z1235,Z1235⟩,⟨(R u42 Z2140 42),Z6082,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3000 57),(R Z7292 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4492,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 Z1395 32),Z5483,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2428,(R (R Z6614 u46 46) u110 110),Z2428,Z2428⟩,⟨Z3352,(R Z7478 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z710 15),(R Z4662 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),(R Z5655 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R (R Z6897 u46 46) u110 110),Z2665,Z2665⟩,⟨Z3637,Z7706,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5284 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1978,Z5817,Z1978,Z1978⟩,⟨(R Z2880 u64 64),(R Z7155 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z304,(R Z4304 u124 124),Z304,Z304⟩,⟨(R u121 Z1279 121),Z5392,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6214,Z2220,Z2220⟩,⟨Z3060,(R (R Z7373 u46 46) u110 110),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z557 4),(R Z4525 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u124 124),Z5505,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2485,(R (R (R Z6690 u46 46) u47 47) u110 110),Z2485,Z2485⟩,⟨Z3427,(R Z7528 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5682,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,Z6939,Z2698,Z2698⟩,⟨Z3696,(R (R Z7731 u47 47) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4194 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5306 u87 87),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2042,Z5839,Z2042,Z2042⟩,⟨Z2904,Z7225,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z361 68),(R Z4357 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R Z5416 u124 124),Z1330,Z1330⟩,⟨(R u42 Z2243 42),(R (R Z6336 u46 46) u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z7419 u46 46) u110 110),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4596,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,(R Z5538 u103 103),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6760 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7622 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u86 Z897 86),(R Z5201 u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),(R Z5702 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6984,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3738,(R (R Z7764 u46 46) u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4228 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1151 u31 31),(R Z5329 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2080 u103 103),Z5865,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2931 121),(R (R Z7264 u31 31) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),(R Z5451 u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2293 u124 124),Z6494,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3259,(R Z7450 u47 47),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z681 78),Z4632,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1617 32),Z5566,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2607,(R (R (R Z6852 u31 31) u46 46) u110 110),Z2607,Z2607⟩,⟨Z3585,(R Z7672 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z958,(R (R Z5224 u87 87) u103 103),Z958,Z958⟩,⟨(R u68 Z1860 68),(R Z5732 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7021 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3791,(R (R Z7790 u31 31) u64 64),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7838 u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z5261 u87 87) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z5796,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2810 53),Z7118,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4284,Z228,Z228⟩,⟨(R u57 Z1250 57),(R Z5366 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6094,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3010 57),(R Z7304 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z522,Z4497,Z522,Z522⟩,⟨(R u32 Z1401 32),Z5488,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6646,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3359,(R (R (R Z7483 u46 46) u47 47) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4673,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u42 Z1720 42),(R Z5659 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2671,Z6909,Z2671,Z2671⟩,⟨Z3647,(R Z7715 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5288 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z5822,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2892,(R Z7172 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4322,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1291,Z5397,Z1291,Z1291⟩,⟨Z2226,(R Z6230 u64 64),Z2226,Z2226⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7388 u46 46) u110 110),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4532 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5524,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2489,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2489,Z2489⟩,⟨Z3462,(R Z7549 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z843 65),(R Z4710 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1776,Z5687,Z1776,Z1776⟩,⟨(R Z2713 u124 124),(R Z6945 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3712,(R (R Z7738 u31 31) u47 47),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1123 86),Z5313,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2053,(R Z5844 u124 124),Z2053,Z2053⟩,⟨Z2908,(R Z7235 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z371 68),(R Z4378 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z5424,Z1336,Z1336⟩,⟨(R u42 Z2253 42),(R Z6346 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z7430 u46 46) u110 110),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4608,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u62 Z1507 62),Z5552,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6787,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R (R Z7631 u47 47) u64 64),Z3547,Z3547⟩⟩,⟨⟨Z914,(R (R Z5205 u87 87) u124 124),Z914,Z914⟩,⟨(R u4 Z1831 4),(R Z5718 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6991 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3758,(R Z7768 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4236 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1155 u31 31),Z5334,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5982,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2936 121),(R Z7277 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4410 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5458 u103 103),Z1374,Z1374⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6518 u46 46) u110 110),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3298,(R (R Z7458 u31 31) u47 47),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z689 78),Z4636,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5571,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2611,(R Z6866 u47 47),Z2611,Z2611⟩,⟨Z3593,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R Z968 u87 87),(R Z5229 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1865,(R Z5738 u103 103),Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R (R Z7027 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3803,(R (R (R Z7795 u31 31) u47 47) u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R (R (R Z7843 u46 46) u47 47) u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,Z5801,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7126,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4288,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1256,Z5382,Z1256,Z1256⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨(R u57 Z3014 57),(R Z7342 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4501 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1412 32),Z5493,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6673 u46 46) u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3378,(R Z7488 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z765 15),(R Z4682 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1735,Z5673,Z1735,Z1735⟩,⟨Z2678,(R Z6914 u47 47),Z2678,Z2678⟩,⟨Z3674,(R Z7720 u47 47),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5294 u87 87),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2003 u47 47),Z5827,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2896,(R Z7185 u47 47),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z340 4),Z4344,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5402,Z1305,Z1305⟩,⟨Z2234,Z6298,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7396 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4540 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5528,Z1474,Z1474⟩,⟨Z2499,Z6725,Z2499,Z2499⟩,⟨Z3489,Z7578,Z3489,Z3489⟩⟩,⟨⟨Z864,(R Z4726 u124 124),Z864,Z864⟩,⟨Z1789,Z5692,Z1789,Z1789⟩,⟨(R Z2717 u124 124),(R Z6970 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3719,(R Z7747 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4211 u87 87) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1127 86),Z5319,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2068,(R Z5851 u124 124),Z2068,Z2068⟩,⟨(R u57 Z2920 57),(R Z7245 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4390,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1340,(R Z5428 u124 124),Z1340,Z1340⟩,⟨(R u42 Z2258 42),(R (R Z6386 u46 46) u110 110),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3244,(R Z7435 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z633 78),Z4620,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5556 u124 124),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2581 u58 58),Z6824,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3560,(R Z7640 u47 47),Z3560,Z3560⟩⟩,⟨⟨Z930,(R (R Z5211 u87 87) u103 103),Z930,Z930⟩,⟨(R u4 Z1837 4),(R (R Z5722 u103 103) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z7000 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R (R (R Z7778 u31 31) u46 46) u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4244 u87 87) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),Z5339,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z6034,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z7282 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z440,Z4419,Z440,Z440⟩,⟨Z1386,Z5473,Z1386,Z1386⟩,⟨Z2334,(R Z6529 u64 64),Z2334,Z2334⟩,⟨(R (R Z3315 u96 96) u124 124),Z7462,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4640 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2635,(R Z6871 u47 47),Z2635,Z2635⟩,⟨Z3613,Z7689,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z976 4),(R Z5234 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1883 53),(R Z5743 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3826,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R (R (R Z7827 u46 46) u47 47) u110 110),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z5252 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R (R Z5751 u103 103) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R (R Z7064 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4258,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1221 86),Z5357,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2981 121),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4486,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1392,(R Z5478 u124 124),Z1392,Z1392⟩,⟨(R Z2345 u110 110),(R Z6565 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,Z7472,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4652,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1694 65),Z5583,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R (R Z6879 u46 46) u110 110),Z2661,Z2661⟩,⟨Z3619,(R Z7700 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z5280 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),(R Z5811 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2843 117),(R (R Z7142 u31 31) u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4298,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1274 121),Z5389,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2215 u47 47),Z6182,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),(R (R (R Z7366 u31 31) u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4520 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),Z5499,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6685 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3417,Z7520,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z799 78),(R Z4698 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1760 u106 106),Z5679,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2689,(R Z6929 u47 47),Z2689,Z2689⟩,⟨Z3686,(R (R (R Z7727 u46 46) u47 47) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3962 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R (R Z5300 u87 87) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2035,Z5834,Z2035,Z2035⟩,⟨Z2901,(R Z7199 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z351 4),Z4354,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R Z5409 u124 124),Z1325,Z1325⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7410 u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4552 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R Z5535 u103 103),Z1496,Z1496⟩,⟨(R Z2504 u110 110),Z6734,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3505,(R (R Z7593 u46 46) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z892,(R (R Z5197 u87 87) u103 103),Z892,Z892⟩,⟨(R Z1816 u103 103),Z5698,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3733,(R Z7760 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4222 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1141,(R Z5324 u124 124),Z1141,Z1141⟩,⟨(R Z2077 u103 103),Z5859,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2928 57),(R Z7256 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4398,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u31 31),Z5447,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2290 u106 106),Z6442,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3256,(R Z7443 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z651 u79 79),Z4626,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5562,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2601,(R Z6836 u47 47),Z2601,Z2601⟩,⟨Z3575,(R Z7655 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z942,(R Z5218 u87 87),Z942,Z942⟩,⟨(R u68 Z1854 68),(R Z5728 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R (R Z7012 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3786,(R (R Z7786 u31 31) u64 64),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7835,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z5257 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u103 103),Z5792,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2807 53),(R (R Z7091 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4272 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),Z5362,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R (R Z6086 u46 46) u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3001 57),(R Z7298 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4493,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1398,Z5484,Z1398,Z1398⟩,⟨Z2430,Z6634,Z2430,Z2430⟩,⟨Z3353,(R (R Z7479 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z716 15),(R Z4664 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,(R Z5656 u103 103),Z1706,Z1706⟩,⟨Z2666,(R Z6898 u47 47),Z2666,Z2666⟩,⟨Z3641,(R (R Z7708 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5285 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1981,Z5818,Z1981,Z1981⟩,⟨(R Z2881 u64 64),(R Z7160 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4310,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),Z5393,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R (R Z6218 u46 46) u110 110),Z2221,Z2221⟩,⟨Z3061,(R Z7382 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z560 4),(R Z4526 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5507 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2486,(R (R Z6694 u46 46) u110 110),Z2486,Z2486⟩,⟨Z3430,(R Z7534 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z819 1),Z4707,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1764 u106 106),Z5683,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2699,Z6940,Z2699,Z2699⟩,⟨Z3707,(R Z7732 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4196 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1120 86),(R (R Z5307 u87 87) u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2044,(R Z5840 u124 124),Z2044,Z2044⟩,⟨Z2905,(R Z7226 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z365 68),(R Z4358 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5419,Z1331,Z1331⟩,⟨(R u42 Z2245 42),(R Z6338 u47 47),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3211,Z7421,Z3211,Z3211⟩⟩,⟨⟨Z595,Z4598,Z595,Z595⟩,⟨Z1500,(R (R Z5539 u103 103) u124 124),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6761 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,(R Z7626 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u86 Z901 86),(R Z5202 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1825 4),Z5704,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R (R Z6988 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3739,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4230 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1152,Z5331,Z1152,Z1152⟩,⟨(R Z2081 u103 103),(R Z5867 u124 124),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7268 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5453,Z1368,Z1368⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6497 u31 31),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3260,(R Z7452 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z683 78),Z4633,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1618 32),Z5567,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2608,(R (R Z6859 u46 46) u110 110),Z2608,Z2608⟩,⟨Z3586,(R Z7677 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R Z964 u87 87),(R Z5226 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1862 68),(R Z5734 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3792,(R (R (R (R Z7791 u31 31) u46 46) u47 47) u110 110),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z5262 u87 87) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5797,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z7120,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4285,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1251 57),(R Z5369 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6097 u64 64),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z3011 57),(R Z7306 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z529,Z4498,Z529,Z529⟩,⟨(R u32 Z1406 32),Z5489,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2450 u79 79),(R Z6649 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4676,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u42 Z1723 42),(R (R Z5660 u103 103) u124 124),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2672,Z6910,Z2672,Z2672⟩,⟨Z3649,(R Z7717 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5289 u87 87) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2000,Z5823,Z2000,Z2000⟩,⟨Z2893,(R Z7179 u31 31),Z2893,Z2893⟩⟩,⟨⟨Z334,(R Z4328 u103 103),Z334,Z334⟩,⟨Z1299,Z5398,Z1299,Z1299⟩,⟨Z2228,(R (R Z6278 u46 46) u110 110),Z2228,Z2228⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7391 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4533 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5525,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2490,(R (R Z6706 u47 47) u64 64),Z2490,Z2490⟩,⟨Z3465,(R Z7558 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z845 65),(R Z4712 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5688,Z1782,Z1782⟩,⟨(R Z2714 u124 124),Z6953,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3713,(R Z7739 u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4208 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1124 86),Z5315,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2055,Z5846,Z2055,Z2055⟩,⟨Z2909,(R Z7237 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z372 68),(R Z4380 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R u42 Z2254 42),Z6350,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R Z7431 u47 47),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4609 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5553,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6790 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R Z7632 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z917,(R Z5207 u87 87),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5719 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6992 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3759,(R (R (R Z7772 u31 31) u46 46) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4238 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z5335,Z1182,Z1182⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6006,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2937 121),Z7278,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4412 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5460 u103 103),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6520 u46 46) u110 110),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7459 u31 31),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4637 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5572,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2613,(R Z6868 u64 64),Z2613,Z2613⟩,⟨Z3594,(R (R Z7686 u47 47) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z969 u87 87),(R Z5230 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1871,(R Z5739 u103 103),Z1871,Z1871⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7028 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3805,(R (R Z7796 u31 31) u64 64),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z5267 u87 87) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R Z7127 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4290,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z7350 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4502 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1413 32),Z5494,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2454,(R (R Z6674 u46 46) u110 110),Z2454,Z2454⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4684 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1739,Z5674,Z1739,Z1739⟩,⟨Z2680,(R Z6916 u64 64),Z2680,Z2680⟩,⟨Z3675,(R Z7722 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z5295 u87 87) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨Z2897,(R Z7187 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),Z4346,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u58 58),Z5403,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2236,Z6302,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4541 u103 103) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R Z5529 u124 124),Z1476,Z1476⟩,⟨Z2500,(R (R Z6727 u46 46) u110 110),Z2500,Z2500⟩,⟨Z3495,Z7580,Z3495,Z3495⟩⟩,⟨⟨Z879,(R Z4728 u124 124),Z879,Z879⟩,⟨Z1805,Z5693,Z1805,Z1805⟩,⟨(R Z2718 u124 124),Z6972,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3721,(R (R Z7750 u46 46) u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4212 u87 87) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1128 86),Z5320,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2070,Z5853,Z2070,Z2070⟩,⟨(R u57 Z2921 57),(R Z7247 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,Z4392,Z384,Z384⟩,⟨Z1341,Z5430,Z1341,Z1341⟩,⟨Z2267,Z6406,Z2267,Z2267⟩,⟨Z3245,Z7436,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z634 78),Z4621,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5558,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2582 u58 58),(R Z6828 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3566,(R Z7642 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z935,(R Z5213 u87 87),Z935,Z935⟩,⟨(R u4 Z1838 4),(R Z5724 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z7004 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3776,(R (R Z7779 u31 31) u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4250 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1192,(R Z5352 u103 103),Z1192,Z1192⟩,⟨(R u121 Z2121 121),Z6042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R (R Z7283 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4420,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨Z2336,(R Z6530 u64 64),Z2336,Z2336⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R Z7464 u46 46) u110 110),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4646,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1663 1),Z5577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6872,Z2639,Z2639⟩,⟨Z3614,Z7692,Z3614,Z3614⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5247 u87 87) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R (R Z5744 u103 103) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7034 u47 47),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3827,(R (R Z7816 u47 47) u64 64),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z5253 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z5789,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7078 u46 46) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4260,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1224 86),Z5358,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2131 u106 106),Z6074,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7290 u47 47),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4488,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R Z2346 u110 110),(R (R Z6600 u31 31) u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,(R Z7473 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z706 15),Z4656,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1698 65),(R Z5585 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2662,Z2662⟩,⟨Z3620,(R (R (R Z7701 u31 31) u46 46) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7852 u47 47) u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),(R Z5281 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1975 u110 110),Z5813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2859,Z7146,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z295 15),(R Z4301 u124 124),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6190,Z2216,Z2216⟩,⟨(R u121 Z3040 121),(R (R Z7367 u31 31) u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4522 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5500 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6686 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3418,(R Z7521 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4700 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1761,Z5680,Z1761,Z1761⟩,⟨Z2692,(R Z6931 u64 64),Z2692,Z2692⟩,⟨Z3690,(R (R (R Z7729 u46 46) u64 64) u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),(R Z5302 u87 87),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2038,(R Z5836 u124 124),Z2038,Z2038⟩,⟨Z2902,(R Z7201 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z352 4),Z4355,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1327,(R Z5412 u124 124),Z1327,Z1327⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7412,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4592,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,(R Z5536 u103 103),Z1497,Z1497⟩,⟨(R Z2506 u110 110),Z6740,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3506,(R (R (R Z7601 u31 31) u46 46) u110 110),Z3506,Z3506⟩⟩,⟨⟨Z894,(R Z5199 u87 87),Z894,Z894⟩,⟨(R Z1817 u103 103),(R Z5699 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2726 53),Z6982,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3735,(R Z7762 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4223 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1148,Z5326,Z1148,Z1148⟩,⟨(R Z2078 u103 103),(R Z5861 u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z7261 u31 31) u46 46) u110 110),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4400,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u31 31),Z5448,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6478 u46 46) u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3257,(R Z7444 u31 31),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z679 78),Z4628,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5563 u124 124),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2602,Z6837,Z2602,Z2602⟩,⟨Z3577,(R (R (R Z7656 u31 31) u46 46) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z945,(R (R Z5219 u87 87) u124 124),Z945,Z945⟩,⟨(R u68 Z1857 68),(R (R Z5729 u103 103) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R (R Z7018 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3787,(R (R (R Z7787 u31 31) u46 46) u110 110),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R Z7836 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R Z5259 u87 87) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5793 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z7112,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4278,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z5364 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6088 u46 46) u110 110),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 Z3002 57),Z7300,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4494,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1399 32),(R Z5485 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2433,(R (R Z6638 u46 46) u110 110),Z2433,Z2433⟩,⟨Z3355,(R Z7480 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4670,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1712,(R Z5657 u103 103),Z1712,Z1712⟩,⟨Z2667,Z6904,Z2667,Z2667⟩,⟨Z3642,Z7710,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5286 u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1984,Z5819,Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7162 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4312,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1288,(R Z5394 u124 124),Z1288,Z1288⟩,⟨Z2222,(R Z6222 u47 47),Z2222,Z2222⟩,⟨Z3072,(R (R Z7384 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),(R Z4528 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5521 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2487,(R (R Z6696 u46 46) u110 110),Z2487,Z2487⟩,⟨Z3433,(R (R (R Z7535 u31 31) u46 46) u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z825 1),Z4708,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5684 u124 124),Z1765,Z1765⟩,⟨Z2704,(R (R Z6942 u46 46) u110 110),Z2704,Z2704⟩,⟨Z3708,(R Z7736 u31 31),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5309 u87 87),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2046,Z5842,Z2046,Z2046⟩,⟨Z2906,Z7228,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z366 68),(R Z4360 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,Z5422,Z1334,Z1334⟩,⟨(R u42 Z2246 42),(R Z6340 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7422 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R u32 Z1501 32),(R Z5541 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6775 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,(R (R (R Z7627 u46 46) u47 47) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u86 Z903 86),(R Z5203 u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1827 4),(R Z5706 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6989 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,(R Z7766 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4232 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),Z5332,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2082,(R Z5870 u124 124),Z2082,Z2082⟩,⟨(R u121 Z2933 121),Z7273,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5455 u103 103),Z1372,Z1372⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6514,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3261,(R Z7456 u31 31),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z684 78),Z4634,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1620 32),Z5568,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2609,Z6863,Z2609,Z2609⟩,⟨Z3589,(R Z7681 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z966 u87 87),(R Z5227 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1863 68),(R (R Z5735 u103 103) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z7024 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3799,(R (R (R Z7792 u31 31) u46 46) u110 110),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R (R Z7841 u47 47) u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R Z5263 u87 87) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),Z5798,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R (R Z7124 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4286,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5370 u103 103) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6098 u64 64),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u57 Z3012 57),(R Z7331 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z535,Z4499,Z535,Z535⟩,⟨(R u32 Z1407 32),Z5490,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6658 u46 46) u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3375,(R Z7486 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R u42 Z1726 42),(R Z5662 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2674,Z6912,Z2674,Z2674⟩,⟨Z3651,Z7718,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5291 u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2001 u47 47),Z5824,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2894,Z7181,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z335 4),Z4336,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5399,Z1300,Z1300⟩,⟨Z2232,(R Z6290 u64 64),Z2232,Z2232⟩,⟨(R Z3076 u58 58),(R (R (R Z7392 u46 46) u47 47) u110 110),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z569,(R Z4536 u103 103),Z569,Z569⟩,⟨(R (R Z1471 u31 31) u61 61),Z5526,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2497,(R Z6710 u64 64),Z2497,Z2497⟩,⟨Z3467,(R Z7560 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z849 65),Z4718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5689,Z1787,Z1787⟩,⟨Z2715,Z6964,Z2715,Z2715⟩,⟨Z3716,(R (R Z7740 u31 31) u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4209 u87 87) u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),(R Z5316 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2056,(R Z5847 u124 124),Z2056,Z2056⟩,⟨Z2910,Z7238,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z377 68),Z4386,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z5426,Z1338,Z1338⟩,⟨(R u42 Z2255 42),Z6374,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z7433 u64 64),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4612 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 Z1531 86),Z5554,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2560,(R Z6792 u64 64),Z2560,Z2560⟩,⟨Z3553,(R Z7634 u31 31),Z3553,Z3553⟩⟩,⟨⟨Z924,(R Z5208 u87 87),Z924,Z924⟩,⟨(R u4 Z1834 4),(R Z5720 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R (R Z6997 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3760,(R (R Z7773 u31 31) u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4240 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1187 32),Z5336,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6014 u46 46) u110 110),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2938 121),(R (R Z7279 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4417,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5461 u103 103) u124 124),Z1379,Z1379⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6521 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z7460 u31 31) u64 64),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4638 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5573,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2623,Z6869,Z2623,Z2623⟩,⟨Z3595,(R Z7687 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z970,(R Z5231 u87 87),Z970,Z970⟩,⟨(R u53 Z1874 53),(R (R Z5740 u103 103) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3806,(R Z7807 u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R (R Z7847 u47 47) u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z5277 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u110 110),(R Z5804 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4293,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,(R (R Z6154 u46 46) u110 110),Z2209,Z2209⟩,⟨(R u121 Z3036 121),(R Z7352 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4503 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1418,Z5495,Z1418,Z1418⟩,⟨Z2472,(R (R Z6676 u46 46) u110 110),Z2472,Z2472⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z767 15),Z4690,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1741,Z5675,Z1741,Z1741⟩,⟨Z2681,(R Z6923 u31 31),Z2681,Z2681⟩,⟨Z3680,(R (R Z7723 u46 46) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1110 86),(R Z5297 u87 87),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2032,(R Z5829 u124 124),Z2032,Z2032⟩,⟨Z2898,(R Z7193 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),Z4348,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1311 u58 58),Z5404,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2237,Z6306,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7398,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4542 u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,Z5531,Z1485,Z1485⟩,⟨(R Z2501 u110 110),(R Z6728 u47 47),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3498,(R (R Z7584 u46 46) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u22 22),(R Z5193 u87 87),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1813 u103 103),Z5694,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),(R Z6973 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3722,(R Z7751 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4218 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,Z5321,Z1130,Z1130⟩,⟨Z2071,(R Z5854 u124 124),Z2071,Z2071⟩,⟨(R u57 Z2922 57),(R Z7248 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4394,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5443 u103 103),Z1349,Z1349⟩,⟨Z2273,Z6418,Z2273,Z2273⟩,⟨Z3246,(R (R Z7440 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z635 78),Z4622,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1592,Z5559,Z1592,Z1592⟩,⟨(R Z2585 u58 58),Z6831,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3568,(R Z7643 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z938,(R Z5214 u87 87),Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z5725 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z7005 u31 31) u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3778,(R (R Z7781 u31 31) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4252 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1200 32),Z5354,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7284 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4470 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1389,Z5475,Z1389,Z1389⟩,⟨Z2339,(R Z6533 u31 31),Z2339,Z2339⟩,⟨Z3317,Z7466,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4648,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5578 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6876,Z2645,Z2645⟩,⟨Z3615,(R (R Z7693 u46 46) u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z980 4),(R Z5249 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R Z5746 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2780 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3828,Z7818,Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34276 ok34276)
