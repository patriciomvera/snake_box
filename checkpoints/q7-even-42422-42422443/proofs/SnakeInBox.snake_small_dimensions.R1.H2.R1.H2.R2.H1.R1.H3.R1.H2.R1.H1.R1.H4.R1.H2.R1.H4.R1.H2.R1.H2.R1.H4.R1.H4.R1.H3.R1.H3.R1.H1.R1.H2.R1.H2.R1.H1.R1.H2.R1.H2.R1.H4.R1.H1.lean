import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s35161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 936849883871707192) (lf 90117)) (node (lf 1026913085091496068) (lf 113260301500460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 1035945568885194836) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 8560136005003482988558) (lf 1941731) (lf 1941731))) (node (node (lf 1253509) (lf 117658348478550) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 1144040759793533030) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 1022420479036063758) (lf 5704933395) (lf 5704933395)) (node (lf 13651122103079349665842) (lf 972858889681436692) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 927840484519739399) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 927837186387722286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930329) (lf 1044959919260631078) (lf 136904298930329) (lf 136904298930329)) (node (lf 208914994790460) (lf 108861986488346) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1812111373) (lf 123151745449991) (lf 1812111373) (lf 1812111373)) (node (lf 12685090993) (lf 9372026952319524274228) (lf 12685090993) (lf 12685090993)) (node (lf 9003074085041039229124) (lf 8560009903114404757516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326257) (lf 104464611000356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3391859) (lf 891816086621175868) (lf 1597573)) (node (lf 1384489) (lf 1116988375703683118) (lf 1384489) (lf 1384489)) (node (lf 120960239304844) (lf 1117024657037197396) (lf 120960239304844) (lf 120960239304844)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3892674565) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 1080962874132037676) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 1022438071625023508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131061) (lf 7674593214670058078230) (lf 8121131061) (lf 8121131061))) (node (node (lf 5704687637) (lf 113254932627461) (lf 5704687637) (lf 5704687637)) (node (lf 3825639449) (lf 9371909855430677545006) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 15235268670) (lf 794717) (lf 794717)) (node (lf 140204243271870) (lf 91270202834976) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478164998020239933460) (lf 139646433132549) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 14161600707) (lf 139646433132602) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7674692288364302270476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 101166210285606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3473789) (lf 118760007204926) (lf 565253)) (node (lf 12416524453) (lf 131951999451194) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 8855464099248444571744) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7305649324896429572116) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 139646432804869) (lf 113810124972175) (lf 113810124972175)) (node (lf 483379) (lf 131948912214060) (lf 483379) (lf 483379)) (node (lf 119311441748167) (lf 1022421579353014298) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 104463671476246) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 126452897726522) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455804051498) (lf 1008905279020417076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332555800609) (lf 811102) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293455) (lf 8560136014899087638560) (lf 3293455) (lf 3293455))) (node (node (lf 855771900802187414) (lf 1144031962157006934) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217821732469624815622) (lf 1080990361923141690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 9396011020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 11140841510) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335879) (lf 139647037456389) (lf 13288325190) (lf 335879)) (node (lf 33538393350157) (lf 139648580960340) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448465) (lf 9372063014101892137072) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 101165002326036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1008901983103090734) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 1144040757645852716) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348809) (lf 1022435873407041568) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164280) (lf 87971265249306) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 1026933973664432206) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1144013269855010868) (lf 1564735) (lf 1564735)) (node (lf 1013430876934635680) (lf 81373255860236) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309861) (lf 990879885260718112) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 8855401038958056620110) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 90169483231246) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277145) (lf 936845485825196080) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286727) (lf 3260777) (lf 120958627840056) (lf 286727)) (node (lf 1368103) (lf 125354929586220) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 1026943867054456916) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859755) (lf 8560145012202737745934) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 131951999451141) (lf 1384593) (lf 1384593)) (node (lf 105015105904807) (lf 95661404307500) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 124804099981326) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 127553281785876) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 963869285229969460) (lf 10134659219) (lf 10134659219)) (node (lf 4228325415) (lf 9150512897748741242926) (lf 4228325415) (lf 4228325415)) (node (lf 1117012018962432152) (lf 1022420481854636088) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711431637323710524) (lf 118757591285786) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6241345549) (lf 125351037140999) (lf 6241345549) (lf 6241345549)) (node (lf 855787295642878112) (lf 1008919572671742010) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9003074083391570215076) (lf 6936723446222775697420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 118758262374436) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3252619) (lf 114361826410556) (lf 1597575)) (node (lf 7046766631) (lf 98966650388532) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472298741900) (lf 8486511197877514797142) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7584210991) (lf 5903651739295679725588) (lf 7584210991) (lf 7584210991))) (node (node (lf 765696608578928779) (lf 5637505029) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11216124826914795094032) (lf 117653516009516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400518164) (lf 15234924564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 96767089967126) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 8926167098) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 9150593962542034059310) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701911) (lf 124807858077766) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 792721501656055840) (lf 3514795) (lf 3514795))) (node (node (lf 88521357615255) (lf 1008923973335646294) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953868501719538221060) (lf 1080981565829988410) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 8560136003903971360780) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 846767995719483430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3383707) (lf 127556100358206) (lf 1613957)) (node (lf 15637881001) (lf 963883580558852174) (lf 15637881001) (lf 15637881001)) (node (lf 130855844044942) (lf 9371981940512506298464) (lf 130855844044942) (lf 130855844044942)) (node (lf 16040714415) (lf 6789149498030877360148) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 810743593928343557) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 1035945568885194796) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1022438072027676698) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 8117504223624242528278) (lf 974951) (lf 974951))) (node (node (lf 3825410071) (lf 136348368306234) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 1144013269854797876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12986944728738600517664) (lf 6493893502061884063756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277077) (lf 7305793446681575456800) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1144046255204073530) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 81373390077966) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375445) (lf 7010609521500759752752) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335877) (lf 95668115922990) (lf 120960238452816) (lf 335877)) (node (lf 90673421238057828838834188) (lf 1117010365936238678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595473) (lf 1022407284762116108) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 8560136008302017871892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 1080959577006932014) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 810743596075876398) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769417) (lf 15235022880) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 792718203121172506) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942553) (lf 1080977169192976462) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 9150548929844295155764) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 5903651734897633214476) (lf 1892579) (lf 1892579)) (node (lf 3391789) (lf 127554087092256) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1144040758115811430) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 8486511193479468286030) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 91268994875406) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375457) (lf 120958090969136) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 7674701321951836094524) (lf 548875)) (node (lf 96218610196643) (lf 810743601041932334) (lf 96218610196643) (lf 96218610196643)) (node (lf 15906611409) (lf 1144037459110920276) (lf 15906611409) (lf 15906611409)) (node (lf 925805) (lf 107761669537806) (lf 925805) (lf 925805))) (node (node (lf 1646761) (lf 139648580960261) (lf 1646761) (lf 1646761)) (node (lf 131403384938639) (lf 1035923578652311596) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1022407285298987028) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 6789122477532624715798) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1035926879268028468) (lf 10403111059) (lf 10403111059)) (node (lf 4228276263) (lf 1026916379263664174) (lf 4228276263) (lf 4228276263)) (node (lf 1802450) (lf 1022425979681292348) (lf 1802450) (lf 1802450)) (node (lf 1720444884563640382) (lf 6493992592248802672672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6241394709) (lf 126452897726548) (lf 6241394709) (lf 6241394709)) (node (lf 104465954111648) (lf 1117005965339246650) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 91268860657676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 6789194543922755797030) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1044938474623057980) (lf 1335443)) (node (lf 3825606697) (lf 1116991674238566452) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 9371972927815693402198) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 6789122476433113088020) (lf 8523735119) (lf 8523735119))) (node (node (lf 79174300680324) (lf 125353251864620) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702673) (lf 131948912001068) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 1022425977131155478) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114357) (lf 101165136543766) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 117653516009479) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 8855473078959908634670) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1044959922079203408) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 828750298675085344) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282391) (lf 1035945571099918422) (lf 105014166282391) (lf 105014166282391)) (node (lf 15369543875) (lf 1035951066443415610) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 107761535320076) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 104464745218086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3506559) (lf 120959433146436) (lf 319495)) (node (lf 3959808043) (lf 1117005967889727566) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 9150621013826612281444) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 6936768486617095995412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 95661404307463) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1035951066443415596) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 1022407286104293408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130775) (lf 118757322850326) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893717) (lf 139646903238714) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 8855364995867386429492) (lf 4094124085) (lf 4094124085)) (node (lf 123709890961569) (lf 78074720927756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 10805829785) (lf 1035953267547095140) (lf 10805829785) (lf 10805829785)) (node (lf 127008023109831) (lf 1026933971449708622) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 675618015739559950) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490133) (lf 855780692532379696) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598057) (lf 10604306490) (lf 14496284760) (lf 598057)) (node (lf 34637904994319) (lf 1080987066475348064) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 1022431474018287628) (lf 15101206673) (lf 15101206673)) (node (lf 974965) (lf 104463537258516) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1116988374160179246) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 95663149236270) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584074776) (lf 1022420480512458788) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 101165404979226) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959644171) (lf 1144027563506122757) (lf 3959644171) (lf 3959644171)) (node (lf 140200551768223) (lf 8855446060660679245876) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 84671790792716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 91270471270436) (lf 3408175) (lf 3408175))) (node (node (lf 1351717) (lf 1144046255808168048) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 9371972923417646891086) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 8560081961807954444302) (lf 909421) (lf 909421)) (node (lf 3375461) (lf 7969840217733447778360) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 104466221613116) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 963865988372807726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832672909) (lf 1144039658134208596) (lf 14832672909) (lf 14832672909)) (node (lf 892973) (lf 972855591146553358) (lf 892973) (lf 892973))) (node (node (lf 1812062219) (lf 95666437472300) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 927840484519739436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 1022420479438716948) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1144013269854748677) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544570687526) (lf 8265105211006091182126) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1720474) (lf 1044959920737026108) (lf 1720474) (lf 1720474)) (node (lf 17114775790) (lf 90170691190816) (lf 17114775790) (lf 17114775790))) (node (node (lf 4093812749) (lf 136347495596037) (lf 4093812749) (lf 4093812749)) (node (lf 5570601027) (lf 125351037141050) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 7969822179145682452492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 96768163708966) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3375485) (lf 108864402407486) (lf 1089541)) (node (lf 11879653543) (lf 117658348077114) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 9150666042126304673878) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 8117288049742616723476) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 131948911886341) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961229026295952) (lf 1144027563506122796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 1022405086678351898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 7969840199041750106134) (lf 8523817079) (lf 8523817079))) (node (node (lf 711652314142883974) (lf 123154362794042) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 14496325720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 7674692299359418548256) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031887) (lf 1117010363385823239) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630151028807) (lf 1035953265466703930) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 114358605185036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 114360350015526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 8926167047) (lf 114362497499206) (lf 1368199)) (node (lf 95668988559498) (lf 125354929586260) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716473473078722576) (lf 9372063007504822370404) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192074417) (lf 6936804515414115024916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 95666572001326) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1080989262411497516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 1022420480244023328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050661371723990) (lf 6789122479731647971354) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10268893333) (lf 113258623828046) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 1008905279020630068) (lf 4094074925) (lf 4094074925)) (node (lf 1013430876934635680) (lf 7231790286609372577804) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 936836689732173856) (lf 3244321) (lf 3244321))) (node (node (lf 15100813471) (lf 1117018060839911524) (lf 15100813471) (lf 15100813471)) (node (lf 8486466157489772093574) (lf 1144027563506171982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803301) (lf 6789122473134578204686) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473751) (lf 107763951239216) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 10604290132) (lf 15570108510) (lf 1253511)) (node (lf 97318524510375) (lf 1117018062517633124) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906933904) (lf 1044959917515800588) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 8560181044298291658772) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1144009971924451374) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1035923578652409902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 1022420480646676518) (lf 123709622509721) (lf 123709622509721)) (node (lf 9187586568371679461560) (lf 103364428267546) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214813717) (lf 117656670355540) (lf 2214813717) (lf 2214813717)) (node (lf 12819341473) (lf 9150611980239078457396) (lf 12819341473) (lf 12819341473)) (node (lf 130307766132901) (lf 7674566187574735667212) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211569) (lf 7010609514903689986084) (lf 3211569) (lf 3211569))) (node (node (lf 99517145063587) (lf 1144050653854679160) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 9150666037728258162766) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 8560117990604973473806) (lf 909355) (lf 909355)) (node (lf 3506533) (lf 855785090578890808) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 114361557975096) (lf 155653)) (node (lf 8412526037914533249156) (lf 10603888684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1080981565829988436) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 103363622961166) (lf 1941675) (lf 1941675))) (node (node (lf 1384581) (lf 123155906617440) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 1117024659587399792) (lf 131403519221927) (lf 131403519221927)) (node (lf 12470386349580669698066) (lf 1022425976594284558) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2023669) (lf 118757188632596) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 98964972666932) (lf 1543675923) (lf 1543675923)) (node (lf 4228325427) (lf 7896134300734210031662) (lf 4228325427) (lf 4228325427)) (node (lf 1117015867454570696) (lf 15235072038) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 208914994659388) (lf 936833391197290522) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 4093861909) (lf 123154362794068) (lf 4093861909) (lf 4093861909)) (node (lf 12685090977) (lf 9372062981116543303732) (lf 12685090977) (lf 12685090977)) (node (lf 9003074085041039229092) (lf 87970325725196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 891802892481642532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3424627) (lf 108864268189756) (lf 1138823)) (node (lf 2751782949) (lf 1144009973467955246) (lf 2751782949) (lf 2751782949)) (node (lf 129756332327052) (lf 1144046255204073556) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584211047) (lf 5903633724897170210836) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 8925954092) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 1144013269854748716) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 124804502634516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 747680007824130070) (lf 958565) (lf 958565))) (node (node (lf 83418980840614172431630340) (lf 113258623778874) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 8412724199592309817390) (lf 8120639541) (lf 8120639541)) (node (lf 761941) (lf 15235317828) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 6789194540624220913696) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239933452) (lf 139646903238740) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1017928977795809475) (lf 1008923970718318650) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 8781695141208057757862) (lf 7969840193544191967244) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 7010609516003201613862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3506557) (lf 990896377935134782) (lf 1155205)) (node (lf 15637749925) (lf 136350046027834) (lf 15637749925) (lf 15637749925)) (node (lf 130855844044998) (lf 9371972933313251541088) (lf 130855844044998) (lf 130855844044998)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 139646903238700) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170915) (lf 136347495596076) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1022425977399590938) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 8117459187627968741398) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 131950321729594) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 1035926877187293236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555735073) (lf 1859678) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326223) (lf 103364830920736) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187406) (lf 1026943867054456839) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821735768226848774) (lf 1117019159478976570) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 127552744914956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260753) (lf 127554489745446) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598023) (lf 10603560965) (lf 127556637229126) (lf 598023)) (node (lf 33538124849165) (lf 1008923974879150166) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 1022398488668962828) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 7674692292762348781588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 1026916381478387758) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 1117024657037197356) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1022438072430329888) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 738675007592628250) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393365) (lf 1026933971449659399) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 8265105214304626065460) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 5903633720499123699724) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 120957017227296) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1080990363332509798) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 9150548944137946316878) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 6936723447322287325198) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342681) (lf 114361021104176) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 12348801080) (lf 548871)) (node (lf 6912532515) (lf 126454441230380) (lf 6912532515) (lf 6912532515)) (node (lf 14832771269) (lf 1035951066443415636) (lf 14832771269) (lf 14832771269)) (node (lf 130857723248810) (lf 104463134605326) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1646737) (lf 131951999639664) (lf 1646737) (lf 1646737)) (node (lf 96218744414351) (lf 95663149137964) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 15234875406) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 5903651740395191353366) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1026919677798285317) (lf 10403094675) (lf 10403094675)) (node (lf 4228325399) (lf 9371873826633658515502) (lf 4228325399) (lf 4228325399)) (node (lf 9150593986187843141784) (lf 882806688678707256) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 120956614574106) (lf 2089087) (lf 2089087))) (node (node (lf 6241624091) (lf 125353386082388) (lf 6241624091) (lf 6241624091)) (node (lf 104466222612656) (lf 1026933971449659450) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892455) (lf 7674593209172499939340) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 120957285662756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3375481) (lf 972880879913992252) (lf 1204363)) (node (lf 3288670245) (lf 963869286907691060) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 6936669407425293664276) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 8926167084) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 123151745237036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 1022401787874983958) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6936804516513626652694) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 9060384826) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289616048152) (lf 9371954891426951331886) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701903) (lf 15235334214) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 96767761055776) (lf 3383707) (lf 3383707))) (node (node (lf 88521357615247) (lf 1026938369496236037) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940559313576148996) (lf 1117010363385823290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 103363488743436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 103365233573926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3408255) (lf 108864805060676) (lf 1105927)) (node (lf 1400875) (lf 1008919576832639054) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 9150666047623862812768) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9372026984762097385646) (lf 6936723450620822208532) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198828687) (lf 810743599364210734) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538930286629) (lf 1080981565829988396) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 124804905287706) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 936831192174034966) (lf 974935) (lf 974935))) (node (node (lf 5972893719) (lf 136347495383047) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 7896134304032744914996) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 6789041407241773760524) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 882793494203629600) (lf 3162391) (lf 3162391))) (node (node (lf 6509830169) (lf 1117015860944044039) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151171) (lf 1144050653250650170) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 6124994650483552600078) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 846773493277622320) (lf 3391829) (lf 3391829)))) (node (node (node (lf 598021) (lf 98966650126341) (lf 13959413840) (lf 598021)) (node (lf 1433647) (lf 1144031963700510806) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1022418279878557708) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919390896) (lf 103364025614356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 1080959577141149742) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 8264952088618760306734) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526963769369) (lf 1022408385884373028) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 96767358402586) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 1080977169327194190) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 1859779) (lf 6936669403027247153164) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 6936723459416915230756) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 8855446074954330406990) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 6936768483318561112078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408225) (lf 11811930160) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7969849227131725791292) (lf 286739)) (node (lf 127005338443943) (lf 95668115292206) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771213) (lf 1035953265466703956) (lf 14832771213) (lf 14832771213)) (node (lf 7584194605) (lf 8560181040999756775438) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 139648581017726) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1116988373152940076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 1022408384810631188) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1080962875541815348) (lf 12013723795) (lf 12013723795)) (node (lf 4228276247) (lf 1080959575597416494) (lf 4228276247) (lf 4228276247)) (node (lf 14765670554) (lf 1022431477239513148) (lf 14765670554) (lf 14765670554)) (node (lf 1720444884563509310) (lf 6789140497428692369440) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4093911053) (lf 131948912214021) (lf 4093911053) (lf 4093911053)) (node (lf 103366442483872) (lf 1144027563506122810) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 6936768496512700645414) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3473785) (lf 12617236540) (lf 1597587)) (node (lf 7046832169) (lf 1144013272002838580) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 8855473100950141190230) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 6936696429023057936404) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 126450682658821) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 136347495383084) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1022435872735952918) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 7010609507207108591638) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 117656804573242) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614280873) (lf 9371981913024715604014) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690051161) (lf 15235416144) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260681) (lf 8560118000500578123808) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282383) (lf 1080981565829988357) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369576645) (lf 1080987063388209210) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 891789698342109196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 7969876236634862157862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3539327) (lf 13154107460) (lf 581639)) (node (lf 3959775267) (lf 1144027565653999694) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412305) (lf 9371981942711529554020) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992432) (lf 7674638249566820237332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574581174406) (lf 95666571788334) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025198314593337380) (lf 1080987063388209196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270019068054) (lf 1022408385615937568) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 120956346138646) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825475609) (lf 139646432919559) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 9150512901047276126260) (lf 4094124077) (lf 4094124077)) (node (lf 123709890896033) (lf 5682263784414951669772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 891800693458386976) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954585) (lf 1080989262411497477) (lf 123705863954585) (lf 123705863954585)) (node (lf 7896134315035445444742) (lf 1035941170838667342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404841) (lf 82472901722126) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359063) (lf 104465416306736) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605869320014184452) (lf 113260301500421) (lf 127557845188696) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1117015863494377568) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 1022435872064864268) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 7305793440084505690132) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1144009971319816197) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 963865983540740142) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297449857048) (lf 1022424878559035428) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933528) (lf 7969840201240773361690) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579283) (lf 1144027563976278094) (lf 10671579283) (lf 10671579283)) (node (lf 139650795946142) (lf 9371954894725486215220) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440943) (lf 96768029491236) (lf 3440943) (lf 3440943))) (node (node (lf 55528894341157) (lf 1144050653250650117) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8855473096552094679118) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 96766553096206) (lf 893027) (lf 893027)) (node (lf 3391845) (lf 846777891324133432) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 107764756545596) (lf 1138821)) (node (lf 1035920284480454790) (lf 1008901984646594606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906414733) (lf 1080990361923141716) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 118756785979406) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033385995) (lf 95660598984711) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715618958) (lf 98961684070444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1022425976996937748) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 6789149499130388987926) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 1144013270325116980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245633052694) (lf 8486466139891008454702) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1810525) (lf 12617277500) (lf 1810525) (lf 1810525)) (node (lf 140204243271870) (lf 6789149504627947126816) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6241296397) (lf 136348368306260) (lf 6241296397) (lf 6241296397)) (node (lf 5033746499) (lf 126450682986554) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 828739303558807564) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 6936804525309719674918) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3391869) (lf 936853182406590526) (lf 106501)) (node (lf 12416524455) (lf 123155906297914) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 9372026971011221946454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 720657310548230164) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593105863934074886) (lf 131950321729580) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 117653516222508) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1022408385213284378) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 846759199626461206) (lf 8121147495) (lf 8121147495))) (node (node (lf 7895918115861830975622) (lf 125351036928005) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1116994424494424216) (lf 927840484519788596) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690018337) (lf 15235481688) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 7969840204539308245024) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 1117010364392734806) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 1080989262411497530) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 972854491634925580) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 8560262118987189125158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 117656804573189) (lf 972886377472131142) (lf 1630343)) (node (lf 24741897609229) (lf 126454441230420) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 9150666050922397696102) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 7674674278363839266836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 963865983540641797) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 1117018059967332396) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 6936696432321592819738) (lf 2039929) (lf 2039929))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 499765) (lf 1026919677798547508) (lf 499765) (lf 499765)) (node (lf 123709823844512) (lf 8117234002149041668108) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277089) (lf 114359947362336) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 1117018059967332359) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8265105228598277226574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 7674566188674247294990) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490135) (lf 891809489551409200) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 10604306516) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 1144039660281905252) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 15234859020) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 108861583835156) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 98964972453940) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1080959575597203502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 1022425978204897318) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531562716496056) (lf 855768597904474138) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214813709) (lf 117653516222471) (lf 2214813709) (lf 2214813709)) (node (lf 12819308721) (lf 9371972909123995729972) (lf 12819308721) (lf 12819308721)) (node (lf 134705812644037) (lf 7969714092754625363980) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244337) (lf 846766896207855652) (lf 3244337) (lf 3244337))) (node (node (lf 125906229436579) (lf 95668115193900) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 9372026966613175435342) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 101164599672846) (lf 811051) (lf 811051)) (node (lf 3539301) (lf 104465953177656) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 972878680890736696) (lf 90119)) (node (lf 1026919682161262724) (lf 117658348077100) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143177) (lf 1117010363385823316) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 8117423154432903200782) (lf 1958115) (lf 1958115))) (node (node (lf 1646725) (lf 125354929586181) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 1144046257351671920) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 1022431474152505358) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 120956211920916) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 98961684070407) (lf 1812127763) (lf 1812127763)) (node (lf 3825623079) (lf 8265069182209072152622) (lf 3825623079) (lf 3825623079)) (node (lf 1008925627905540248) (lf 1022420481317765168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208914457788476) (lf 114359544709146) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 6241345557) (lf 125351037140997) (lf 6241345557) (lf 6241345557)) (node (lf 12685025441) (lf 113255335444538) (lf 12685025441) (lf 12685025441)) (node (lf 8707908163813707907236) (lf 7674584201973245181964) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3473779) (lf 936852082894962748) (lf 1204359)) (node (lf 3288670247) (lf 98966650175540) (lf 3288670247) (lf 3288670247)) (node (lf 129757137731724) (lf 1144050653250650196) (lf 129757137731724) (lf 129757137731724)) (node (lf 8523751535) (lf 6789077440436839301140) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 113258623778860) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 113254932627500) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974708232082422267924) (lf 1044959918052671508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 91269531746326) (lf 958549) (lf 958549))) (node (node (lf 810731505810817156) (lf 113254932627463) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639529) (lf 8486511175887282241582) (lf 8120639529) (lf 8120639529)) (node (lf 1843421) (lf 1022431477910601798) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 6936768493214165762080) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998019837231116) (lf 139647037456468) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1613893) (lf 1026938369496236090) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 8117414146134136815628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 7231970444888118886438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3539325) (lf 120959030493246) (lf 1220741)) (node (lf 12416589993) (lf 139648580960314) (lf 12416589993) (lf 12416589993)) (node (lf 114363102445710) (lf 8855473106447699329120) (lf 114363102445710) (lf 114363102445710)) (node (lf 17114718415) (lf 738671709057744916) (lf 17114718415) (lf 17114718415))) (node (node (lf 96217938911371) (lf 139646432804871) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 139646433132588) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1022431474957811738) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040503) (lf 891795195900248086) (lf 1040503) (lf 1040503))) (node (node (lf 1677910037) (lf 131950455947322) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 1080962874132086836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287299617) (lf 15571116136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 855771896439357472) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802154638) (lf 1035951068658057312) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 1144040757645852730) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487591464) (lf 6789068429939049660430) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342673) (lf 8560118009296671146032) (lf 3342673) (lf 3342673)))) (node (node (node (lf 139269) (lf 10604306476) (lf 972891875030270032) (lf 139269)) (node (lf 90673421238059478307651620) (lf 1035945572643422294) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353743) (lf 1022401787203895308) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 8117414150532183326740) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288604689) (lf 1035923580733145134) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1144046255204073516) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 124805307940896) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643491687329514818043960) (lf 6789149501329412243482) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563877013) (lf 1035941173053407310) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 8486466143189543338036) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7969669056758351577100) (lf 843875) (lf 843875)) (node (lf 3326247) (lf 1044923081460269088) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 8117315068041846112270) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277151) (lf 972874282844225584) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 127555697705016) (lf 155659)) (node (lf 6912598055) (lf 136350046027820) (lf 6912598055) (lf 6912598055)) (node (lf 15906513093) (lf 1080987063388209236) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613))) (node (node (lf 1384601) (lf 136350046027781) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 1008901980485435436) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1022401787740766228) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 84672461881366) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 7986470969) (lf 963865983540953134) (lf 7986470969) (lf 7986470969)) (node (lf 1117015867454455960) (lf 15235219512) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 69826975096895) (lf 10335535130) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214764557) (lf 126450682986501) (lf 2214764557) (lf 2214764557)) (node (lf 104466222612640) (lf 1035941170838618170) (lf 104466222612640) (lf 104466222612640)) (node (lf 57731273252903) (lf 7969741114352389636108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 11006623780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3408249) (lf 118759872987196) (lf 1335435)) (node (lf 3825541157) (lf 1008905283181477940) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 9150593984532266614870) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927759) (lf 693635712783958036) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 117653515894789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702697) (lf 125351036928044) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 1022408384944848918) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966248267908) (lf 117653516009477) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622761) (lf 9150611976940543574062) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418639) (lf 1022435876628267088) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 7010591498306157215776) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282395) (lf 1026938369496236039) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 1144031961552699450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 855760901323079692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260741) (lf 7674701309857208188966) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3441023) (lf 114362363281476) (lf 122887)) (node (lf 3154485291) (lf 1035941174596911182) (lf 3154485291) (lf 3154485291)) (node (lf 130855776862350) (lf 9372026976508780085344) (lf 130855776862350) (lf 130855776862350)) (node (lf 1974385) (lf 7305658332095684329492) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 95661404307461) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286613) (lf 1117010363385823276) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1044959918455324698) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 114359276273686) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 136348502523962) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 8265069185507607035956) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944727638820388896) (lf 7010402336126691033100) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211543) (lf 8560172043696106668064) (lf 3211543) (lf 3211543))) (node (node (lf 6509830161) (lf 1144037459580928096) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173379) (lf 963883575726997582) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659657) (lf 7305586271203111387150) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424597) (lf 103365904662576) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204817) (lf 98966650789940) (lf 127557308317776) (lf 204817)) (node (lf 34637904994343) (lf 1026943870946803808) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 1022420478901846028) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367650955440) (lf 7231979442191768993812) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715087) (lf 1116988373152940037) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 9371756733043346669614) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 1022413883442593828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 7969822186842263846938) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576596) (lf 1117005965339246597) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 8412724202890844700724) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 7969687071156861091852) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 7969741127546529169444) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 1144046255204073477) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 9371954909019137376334) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 7674638246268285353998) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490145) (lf 127555160834096) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 855787289602146364) (lf 548883)) (node (lf 127005338427555) (lf 927837191353778222) (lf 127005338427555) (lf 127005338427555)) (node (lf 15906513037) (lf 1080989262411497556) (lf 15906513037) (lf 15906513037)) (node (lf 893029) (lf 108861181181966) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 139648581034110) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1144009971319816236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1022418280415428628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 87970996813846) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1116991672560844852) (lf 14161207443) (lf 14161207443)) (node (lf 3422871575) (lf 1116988373153251374) (lf 3422871575) (lf 3422871575)) (node (lf 1802394) (lf 1022435875286089788) (lf 1802394) (lf 1802394)) (node (lf 1720444884026638398) (lf 7674584212968361459744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6241394701) (lf 131950321729620) (lf 6241394701) (lf 6241394701)) (node (lf 4765294659) (lf 117653516222522) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 96766418878476) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 8117360117232259432486) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597603) (lf 3187075) (lf 127555966140476) (lf 1597603)) (node (lf 7046897705) (lf 113260301500474) (lf 7046897705) (lf 7046897705)) (node (lf 52232104534087) (lf 9150621006130030886998) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449731119) (lf 7010483405318030360596) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 126452763508780) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 139646432919596) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 124804636852246) (lf 52232641372183) (lf 52232641372183)) (node (lf 136355885383860) (lf 7305757412386998288406) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 118208171548823) (lf 123151745236997) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280857) (lf 9150666020136072118318) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690051153) (lf 124809066037336) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293449) (lf 101165807632416) (lf 3293449) (lf 3293449))) (node (node (lf 87421577519247) (lf 1080981567239487574) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026930679425286276) (lf 1117015860944044090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 8560181039900245147660) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 8117459196424061763622) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 95666571689989) (lf 127556503011396) (lf 1171591)) (node (lf 11745452195) (lf 117658348077140) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502259728) (lf 9150666049822886068324) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13577312605488510795824) (lf 792714904586289172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574514024582) (lf 95663149137925) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568025198314593337364) (lf 1117015860944044076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1022413883174158368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 10067099670) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972959257) (lf 139647037456442) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 9371873829932193398836) (lf 4094124077) (lf 4094124077)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 8560181050895361425440) (lf 3326231) (lf 3326231))) (node (node (lf 10805829777) (lf 1080989263820882020) (lf 10805829777) (lf 10805829777)) (node (lf 8486430125394151096454) (lf 1080977167783460942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 84671925010446) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 7305793455477668479024) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1106053) (lf 113260301967438) (lf 14764720220) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1144037461258649696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 1022438071088152588) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 107762072190996) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1144009971790233646) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 1008901980485533742) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 1044959919126413348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933496) (lf 846761398649716762) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671579275) (lf 1144027564110495822) (lf 10671579275) (lf 10671579275)) (node (lf 12819341497) (lf 8486529193584326639668) (lf 12819341497) (lf 12819341497)) (node (lf 107598678076773038304280612) (lf 6936696424625011425292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 6936804524210208047140) (lf 3457327) (lf 3457327))) (node (node (lf 88253503491431971867082756) (lf 1144050653720461432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 9150621001731984375886) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 7305739393590442262542) (lf 892971) (lf 892971)) (node (lf 3424613) (lf 103366441533496) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7674737350748855124028) (lf 1204357)) (node (lf 1035923583082487942) (lf 1035923582410866734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906611341) (lf 1117019159478976596) (lf 15906611341) (lf 15906611341)) (node (lf 1974509) (lf 120955809267726) (lf 1974509) (lf 1974509))) (node (node (lf 9597722763) (lf 95666571690028) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 963869282075574316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1022431474555158548) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131109) (lf 6936723451720333836310) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 1144013269854748679) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 15235252284) (lf 6510321749) (lf 6510321749)) (node (lf 17114775742) (lf 7010510433512864399392) (lf 17114775742) (lf 17114775742))) (node (node (lf 6241624085) (lf 136347495596039) (lf 6241624085) (lf 6241624085)) (node (lf 13356277955) (lf 131948912214074) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 101164465455116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7674674288259443916838) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3416479) (lf 114361960628286) (lf 172037)) (node (lf 15637749927) (lf 125354929586234) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929432590) (lf 9372062999808240975958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 8560009907512451268628) (lf 16175194287) (lf 16175194287))) (node (node (lf 113809185431691) (lf 136347495268357) (lf 113809185431691) (lf 113809185431691)) (node (lf 434227) (lf 123151745450028) (lf 434227) (lf 434227)) (node (lf 103367511432038939215052822) (lf 1022418280818081818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 103364159832086) (lf 8121147479) (lf 8121147479))) (node (node (lf 963853893275631750) (lf 125353251864634) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 98961684119604) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332689952801) (lf 14764761180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 8117414157129253093408) (lf 3244303) (lf 3244303))) (node (node (lf 7010483411371519295630) (lf 1144031961552699397) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98530627489893313900199942) (lf 1117018059967332410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 118756651761676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342667) (lf 118758396592166) (lf 3342667) (lf 3342667)))) (node (node (node (lf 139271) (lf 131950455947269) (lf 118760544075846) (lf 139271)) (node (lf 33538393350181) (lf 131951999451220) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206735) (lf 9372026979807314968678) (lf 15101206735) (lf 15101206735)) (node (lf 132507057856721) (lf 7969822183543728963604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 963865983540641799) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 1144039658134208556) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1022425977802244128) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 7969714100451206758426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 1008919575289135182) (lf 12416393367) (lf 12416393367)) (node (lf 499757) (lf 1080962874132299828) (lf 499757) (lf 499757)) (node (lf 123709823778976) (lf 666609716973174796) (lf 123709823778976) (lf 123709823778976)) (node (lf 3195173) (lf 972865486751203360) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 1144039658134208517) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 8412679181188222074958) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 87970459942926) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178841) (lf 8560181059691454447664) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 117658348077061) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 1080990365010231398) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 1022399588314824718) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 936830092662407188) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 927840484519739397) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1116988373153038382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 1022435873809694758) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121530463204868280) (lf 104463939911706) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4093911067) (lf 117656804573268) (lf 4093911067) (lf 4093911067)) (node (lf 12819308705) (lf 8855473082258443518004) (lf 12819308705) (lf 12819308705)) (node (lf 128108474179749) (lf 8117288045344570212364) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 103365099356196) (lf 3260721) (lf 3260721))) (node (node (lf 125906229469349) (lf 98966650126380) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 9372062995410194464846) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164704931299370) (lf 7674692289463813898254) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3359079) (lf 891813887597920312) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 118759604551736) (lf 155655)) (node (lf 1026919682362613892) (lf 123155906297900) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302214667) (lf 1144031961552699476) (lf 5302214667) (lf 5302214667)) (node (lf 1958059) (lf 855762000834707470) (lf 1958059) (lf 1958059))) (node (node (lf 1253521) (lf 126454441500774) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 1144050655398183032) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1022435872199081998) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 9932881940) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 963869282075574277) (lf 5570256915) (lf 5570256915)) (node (lf 3825623063) (lf 8855364992568851546158) (lf 3825623063) (lf 3825623063)) (node (lf 1117015867454570648) (lf 15235153968) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711431637323710524) (lf 972862188216320026) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 4093861901) (lf 125353251864660) (lf 4093861901) (lf 4093861901)) (node (lf 12416589985) (lf 963883575726948410) (lf 12416589985) (lf 12416589985)) (node (lf 9003056068993060733092) (lf 90169349013516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3506547) (lf 8560226102284798001212) (lf 1335431)) (node (lf 3825541159) (lf 927840489888661556) (lf 3825541159) (lf 3825541159)) (node (lf 129757137633420) (lf 8412724221582542372950) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211023) (lf 82473304375316) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 113258757996588) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 5637619756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9932922900) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958517) (lf 6789194535126662774806) (lf 958517) (lf 958517))) (node (node (lf 83572884127876) (lf 113258757996602) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639513) (lf 8855446057362144362542) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001999) (lf 1022435875957178438) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 7674638256163890004000) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239884300) (lf 1008923970718318599) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 55531042021443) (lf 1035945568885194810) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 846753702068322316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 7969840207837843128358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3359103) (lf 12751454270) (lf 1351813)) (node (lf 15637815465) (lf 113260301549646) (lf 15637815465) (lf 15637815465)) (node (lf 1071971074416623758) (lf 9150621011627589025888) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718383) (lf 90169885884436) (lf 17114718383) (lf 17114718383))) (node (node (lf 113810124955787) (lf 139647037456428) (lf 113810124955787) (lf 113810124955787)) (node (lf 98968060313746) (lf 1008923970718318636) (lf 98968060313746) (lf 98968060313746)) (node (lf 119311441649815) (lf 1022435873004388378) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 108861718052886) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 136347495383045) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 1116991671687921716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12986944728738600517712) (lf 5903597691702104670220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227925) (lf 104464342564896) (lf 3227925) (lf 3227925))) (node (node (lf 855771350710796430) (lf 1080987063388209159) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127007486189767) (lf 1117024657037197370) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205353373736) (lf 8559955861018387841038) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277139) (lf 101166881374256) (lf 3277139) (lf 3277139)))) (node (node (node (lf 204805) (lf 95668115906606) (lf 118761215164496) (lf 204805)) (node (lf 90673421238059478307651596) (lf 1080981568917209174) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573265) (lf 1022405085738827788) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587504) (lf 846758100114833428) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436088337) (lf 1080959575597105157) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 1144050653250650156) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 1044959918857977888) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 91269800181786) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458905) (lf 1080977167783411717) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 8855401024664405458996) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 82472767504396) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 10738188320) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 1117019160351539302) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 8412724217184495861838) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 8560036925811680657422) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3318163) (lf 118759067680816) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 7231979464182001549372) (lf 286731)) (node (lf 88859811084653856798556166) (lf 139648580960300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366541) (lf 1117015860944044116) (lf 14027366541) (lf 14027366541)) (node (lf 7584194661) (lf 8560172033800502018062) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646745) (lf 136350046150776) (lf 1646745) (lf 1646745)) (node (lf 131404458746023) (lf 1026916379263352876) (lf 131404458746023) (lf 131404458746023)) (node (lf 51133264076883) (lf 1022405086275698708) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 14161191059) (lf 14161191059)) (node (lf 3825524759) (lf 1008901980485746734) (lf 3825524759) (lf 3825524759)) (node (lf 14832787611) (lf 1022421581634715708) (lf 14832787611) (lf 14832787611)) (node (lf 1720444884563640414) (lf 127553684439066) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4093911061) (lf 126452763508820) (lf 4093911061) (lf 4093911061)) (node (lf 104466222547104) (lf 1080977167783411770) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798918) (lf 8560036924712169029644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 127554355527716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3424633) (lf 120958896275516) (lf 1597579)) (node (lf 7046766629) (lf 1035926880945750068) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 9371954913417183887446) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 84672327663636) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940491) (lf 117656804573228) (lf 9731940491) (lf 9731940491)) (node (lf 132503030849705) (lf 126450682773548) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 1022420479572934678) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8560117995003019984918) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 117656670355514) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 9371972905825460846638) (lf 12416622745) (lf 12416622745)) (node (lf 1576312652513853518) (lf 124808529166416) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3211529) (lf 7969822190140798730272) (lf 3211529) (lf 3211529))) (node (node (lf 88521357582479) (lf 1026938371845161046) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490495683) (lf 1026943867054456890) (lf 13490495683) (lf 13490495683)) (node (lf 57731273498697) (lf 104463000387596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293509) (lf 8117423167627042734118) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3473791) (lf 118760409858116) (lf 188423)) (node (lf 3959791659) (lf 1080977170870698062) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 91269397528596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600770206283894702214) (lf 95666437570606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 1144031961552699436) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 15234973722) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130791) (lf 972859989193064470) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410069) (lf 139646432919557) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 8486430114392524308532) (lf 4094124085) (lf 4094124085)) (node (lf 123709890961617) (lf 7674485122781442850828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 107762877497376) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455625232) (lf 1144037459715145824) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 1008919572671791182) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 8117243010447808053262) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473749) (lf 8117423173124600873008) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598033) (lf 10604290106) (lf 120960775323736) (lf 598033)) (node (lf 26941189316623) (lf 1035951070201561184) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 1022425976460066828) (lf 16175079633) (lf 16175079633)) (node (lf 1085497268139327664) (lf 855765299369590804) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456911) (lf 1116988374025961518) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 927837185984905262) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048106303450790821912) (lf 1022418281489170468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 828747000140202010) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 1117005966346223694) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 8486511179185817124916) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 693631314737446924) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023))) (node (node (lf 8338730055520019054755) (lf 1144046255673950320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 9150611994532729618510) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 8117360104038119899150) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3514795) (lf 7010609525898806263864) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 8560145037491505184828) (lf 548899)) (node (lf 783718705347707014) (lf 95668115505198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15906611397) (lf 1117018059967332436) (lf 15906611397) (lf 15906611397)) (node (lf 7315693613) (lf 114358739402766) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 95660598984709) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 98959939239980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 846758100450377748) (lf 51133264076869) (lf 51133264076869)) (node (lf 1108019663920054450) (lf 6936714444521079078934) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 1116991671687872519) (lf 12013756563) (lf 12013756563)) (node (lf 4228177943) (lf 1144009971320127534) (lf 4228177943) (lf 4228177943)) (node (lf 14765670554) (lf 1022438074309378108) (lf 14765670554) (lf 14765670554)) (node (lf 14093884494345342271550) (lf 738678306127511584) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6241624097) (lf 131950455947348) (lf 6241624097) (lf 6241624097)) (node (lf 5033730115) (lf 123151745450042) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 7674674273965792755724) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 8560081975002093977638) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 891817186132803646) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 10603888698) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 9371981935014948159574) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 7969714097152671875092) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 126452897726508) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 963883575726948396) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 15234940950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7674692293861860409366) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 123154228576314) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 1044959922616074328) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 7010609512704666730528) (lf 3326217) (lf 3326217))) (node (node (lf 105014032031895) (lf 1117010363385823237) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 1144037459110920250) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 108861046964236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 108862791794726) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 9060384773) (lf 936857580453101638) (lf 1237127)) (node (lf 11745452171) (lf 123155906297940) (lf 11745452171) (lf 11745452171)) (node (lf 12396716465226540187664) (lf 9372026978707803340900) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192074449) (lf 96766955749396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 95666437783598) (lf 1140973581) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 1144037459110920236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270018969750) (lf 1022418281220735008) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781975) (lf 127553416003606) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 113255335444485) (lf 5973155865) (lf 5973155865)) (node (lf 499771) (lf 963869282075836468) (lf 499771) (lf 499771)) (node (lf 123709823844560) (lf 6936642381429482881036) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490077) (lf 108862389141536) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954577) (lf 1117018059967332357) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466154191170060422) (lf 1117005965339295822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 6493974567954688507918) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424599) (lf 8560172052492199690288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 10603888645) (lf 127558113624156) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1035953269224816740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 124803965763596) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 891794096388620308) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 1144009971319816199) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1026916379263451182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 15235055652) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521802424) (lf 8560136011600552755226) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86871821664394) (lf 117653516222469) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819341489) (lf 8855464075059188760628) (lf 12819341489) (lf 12819341489)) (node (lf 107598678076771388835266596) (lf 7010483400919983849484) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 101166076067876) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414891845003001860) (lf 1144050653250650119) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 9371981930616901648462) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 7674674275065304383502) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 7674701319752812838968) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7969885255928744820796) (lf 1335429)) (node (lf 1035923583015338118) (lf 1080959578684653614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129757137731780) (lf 1144040757645852756) (lf 129757137731780) (lf 129757137731780)) (node (lf 1941733) (lf 9530228750) (lf 1941733) (lf 1941733))) (node (node (lf 10403029131) (lf 98964972404780) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1008905279020367916) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1022435872601735188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131093) (lf 7305658333195195957270) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704458261) (lf 1144013270459334708) (lf 5704458261) (lf 5704458261)) (node (lf 3825639465) (lf 9150548926545760272430) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 1044959920871243838) (lf 6510321749) (lf 6510321749)) (node (lf 17114710206) (lf 8560036935707285307424) (lf 17114710206) (lf 17114710206))) (node (node (lf 6241624077) (lf 136348502523988) (lf 6241624077) (lf 6241624077)) (node (lf 14161584323) (lf 136347495596090) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 7010609501709550452748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3441021) (lf 972881979425620030) (lf 303109)) (node (lf 11879653541) (lf 126454441230394) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 8486529217773582450784) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 87970862596116) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938927759) (lf 136348368306220) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959857203) (lf 125351037141036) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022420479841370138) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 991351) (lf 7674701301061115166742) (lf 991351) (lf 991351))) (node (node (lf 963857191877664902) (lf 126452763508794) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576050203) (lf 963869282075623476) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555800657) (lf 127558583386206) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260687) (lf 846764697184600096) (lf 3260687) (lf 3260687))) (node (node (lf 720663361889681550) (lf 1144031962022789206) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 1144039658134208570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 120955675049996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457359) (lf 120957419880486) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 136348368306183) (lf 120959567364166) (lf 204807)) (node (lf 26941055082509) (lf 136350046027860) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 9372063008604333998182) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 828743701605318676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 963865986829303854) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 1080990361923141676) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 1022431475360464928) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 720660609083113498) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 1026933971449659397) (lf 14563877015) (lf 14563877015)) (node (lf 1548468) (lf 1116991671688134708) (lf 1548468) (lf 1548468)) (node (lf 123709555343520) (lf 8559955859918876213260) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227941) (lf 118757993938976) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821472912) (lf 1144039658604183652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4899528773) (lf 8486466157483194499150) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 8560027918612425900046) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227993) (lf 108863462883376) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 117658348077063) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 1117019162029260902) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933443) (lf 1022408384407977998) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 114359142055956) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 927840488210939956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1144009971319914542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 124805710594086) (lf 136904298930377) (lf 136904298930377)) (node (lf 208914994790492) (lf 891797394923503642) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6241394715) (lf 123154228576340) (lf 6241394715) (lf 6241394715)) (node (lf 12819243169) (lf 9371981916323250487348) (lf 12819243169) (lf 12819243169)) (node (lf 134705543946405) (lf 720652912501719052) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 855774095462613028) (lf 3309873) (lf 3309873))) (node (node (lf 810740302977712260) (lf 10603675692) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 1008923970718318676) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 846754801579950094) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 108863999754296) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p35161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130434b51a9808a011c8d451c5858e1a5a8e1c25106c60d02429c8532225470616987f7103a1e227b8c20d1ee146fe2c89185068146f6303866aa37743a43d051b983e633c2680c2231a0146de31c871aa36b21243cd8340a36718e41b7871aa36318dc2d051af8da213dc37951ad8c7a0acc33351ab8ace1abc2ec8580a3530cc417e51a7903a1fda05cc04d01714696315858e8e6320a43988072a2e745cc039517780e645dc0fa51a38fea20c441f51a182ba024a8cfc4c7038946260e7918909e146768c191810ded466e3ee874b906a1d2a8ccc501012546060b39180904320f44108680a30f461c3a74745906e1d128cbc35115554656551835115691d063bf87e70e81464e0818130a323057c09c518f8a02463623b80928f1f20c43c7518b8d56208e41888230d011e1641e87848fbf20a43ef473b906a1cea8c4c7df230f20a43ac5185a2a61e8239cc8370e71460e0b4918181f2024a8bfc35506a2227a8bec4010de545ee07d8092a2f31f2425151778eba1cba8b9d1730e6145d63ef917390521f028b8c3810ccd1d7e414875e93c3277c4f08092a2df03c4049516d82d6024a8b5c2b7056a024a8b4c24f06aa0d128b3c63d0531459624283a107a5458e322872122c31a34288515f8da618fc38d515d86ca1fb2129c24f04a607d23ebc8310fad456e0b5824522b303f404951578f4e1e8a8aac79122a7207440151518a3614428a7c36521e54536423879b0e2219ec1a0514b93ca20e28a4c83d0fd5451e1dd8d2aa1eb159487a51458d8218ac387514381de033a8a0c6910a2d44fe1dd858ea27b117c223513b87fe024a3adc75b0e671ccc039479590521e523ccc7e70f3144e62cc85eaa26f187433251358c4a1c3a899c63d0cd5204640885fca26318e438c512f8d0e1442896c6d50e3144ae3528b5e8e4b1c9441d472b8e5644a641c8700a24f032c22451258116023c0ef51238c721c7a3f6c6c50e251ca639487eca1cb01cc872832aa24304440a0511f8c4a4476362870ea2373f041878ed48a0f137425c45038c32443c38744d78a06023c28344d189ae1a3426851198c661b141b48710a22f1bfc88ac72722271b0431587108b2715942c951118ad219041e886d70b4d1c263528708a21f1c9c382510d847a08dc2c1510b8e56203c2fe510985660e3a883c5ab0b214416400884ca20715ac2b68036a2031b0c296870ea1ff194c87ec83b107a205a87dd07f10291dbe30990f70ca61dbc4248814a1f31894388479d9e8e39c40c68dae8ee307ac10f4727a1d6211a21bc5650f3a1e8439287270ee21ffc40882770b2610dc2fe47738ee620064188800a1ef09341508274a1eb0eec2c947d9900620743ec50f385820d021a4c25105820d22878c47d096d43be2278650a1db121426c50eb909220e2874c81d0ee9439e10b8643043543963cb873390261cca871c39d07a90c06023823703c6080a17bc2f70d120c02289c4850a250436087810d0d2d438612b860aa1bf0114358812ca1bb1a3c34a84ce9ea30f8c1f68f50a1b701140b18092a1b316641fc90cca1af15a42cd860a9eab078c1004f4d8c3e18742f44f499e923d541ef8f4c9e930f941f58f48a1ab0a240f48258a1a7190430550cd80b24332868c0590476024a092c10b02491de608581630249003e115800f000209740fa8779054d433e045808900ee433610d803507ad432e02d83f9012543267b4864f1eb5431e08c8043024d43162b486d30d2d02c602180b08ef31de43aec8370eb9430602c90c0a18708dc02c81e3043509fe13f90bea183086c00f8092a17f016411c821c800b0044002800100e60ef439687b3906a1eca85ec6cd217142ee2358092a173191c1b6871aa16f0cdc19c8092a16b100c04950b38d4a1b0c23e908ba1161c1c41c872b0f36207c1a085fb0d01422e2f985f50d020d0441188310f3d30ce084812a95bf021c2824a7d88fa137425b47d394fa31743e983610d8a422c61985290e26212c392879d17820b041b58b3115be09441a98340a117317453e908b0fa542ae324844ca11712141b0836b17822cc43198251216641ee0b7851897e705cc0ba803693cb21243cd47d394fa31744f289e30fa605bc0b9817517822fcc83d908b0a5230cc8558b3106ce18cc12890b385821b141a490b1a1261c42855c0cb0c92112422683cb006e15b412a84110c15422e84587d2a0f741ec8554bf38fa62fcc295908b978205bc1ab908aa157306c28f83652085425684d85468fa7425439587d3108e1464855847b090a306c61986c309ba1c3c25c86310c6604bc5f98b310196071a84acbc1107214841ab9094a15f1a5428c45e78bce1462856c3cb006d42ae29490871865422e1b2908aa1530d9c31982510e2a424c1a250a783820a140df50a589ba151a851c5670b0142863a788290e79427e19882faa13b0ff4379509ba0fe1fa284cc3b1006d425e2428510a12b1c0c3528c1aa11f1a9c30c83590e01422e847872b1072422c3ce872510961c4c38a86710be21c02845c3430cee422a849c84b212320f43ce508f8f36211c1a1867b0e25423615f8340a1170d142fa8700a1130ffc2f65087890a1462842c36f0e3d420e1608346a1030e741f986af076941fe4248846a0fb18641ae8704a0f714a428884851865179e245848d006d17962f280910bcd) (ReplayFast.packedGroup 6 0x1f123ddc7a50f751f1e3f3880a8eff1f9c3bf47638fce1d8a3b0c7e70ec11ea641b87a8803320d400c4681904e1a023dec8250d011cde40f868089071f1c24144098f7a1022039c73700e51cd639a80728e5f1cbc039472d8e5a01ca883c6230aca441a2bac5630ae915de2b1857690a715ac429519180ae46428d4c6b12351450e02a9142a36315a48d851fb88be200a2fec61d0bf910a630e8428a2cb016c8b2477180b21dc2873c05921cd46ae07a80b0a21b159c88650e380b6438a890c0572241440631891009eab08dc7aa50d5814e43523bcc0450ef1436611e90d8824b01140925081813e02c210bc059042d086602c82188437016410d421f80b2087a1ebc05b07ad0f6e02d83da87ab016c1ea43d380b60f4a1ecc05b07b1087602c821c8403011c10041ef8ada07ba1d1c56b074504ae022812a824f011409340d180aa034206ac05501a9169e2b485a698670114619413b80ae04ea09ec0570279050602b8140827f015c09f40d380aa034a066c0550199033e02a80ce82530114094413980ae04e2096c0450259160e2b385828b0f159c2c345a58ad216922d1c5690b4516862b485a08b3f15a42cf41ff808e07fa103c047040d080e0238202840b011c10243b580920ed22c2c5670b0916262b385889b0f186c8d5472380924202130c26104ba361a00cc723003147e606680a50c1547ce10685b31f853a2e1eb856b07421a5a6b1cd631c460604745411b8d2e046c8f951f7890e122401b51f59e8640a42a2902ca3e718240549102a3e318ac2c851ed8d0a1a2c37951e380aa016414b51bf8d5e176437951b58c2e07cc13246fd8dfa466602d84d0a13b382c1378fb08b031abc84e8580a22b3bac860c17b1b293e0673081791de1381e36884d30d0e1bda37ec6d109a2134c1d083d48df71bec34186fc90a70fdc1fe83a2908f13fc8cc480f82be057437b48038c7611223fbcf171c760b3c79847679c0e40ec21890368bfb18ec22f866a80eb011c0228075069647c424ec33105ed01d603a82b30c7a19ac8d685cf217a01248d585fd0d620cc48d482bb0d1e1a5437b849d0ece24f44e889df049e1e8e1b2914f0f461e9c42947678c3201fc0418081010a43043b3824f0fee1a8c39547f7a0f60d1a3cdc52313451d9e03f8081056618f43b3829b072215540ef81ab0a311d9e1b5886e893b01248d588b5114622c446186a3093917f603a91ad0b9e42f402491ab100618642fe893d121a27444ef824f0d4e0d948da45fd80fe020c04091ad0b9e021486082b30c7a16a485e911505360a5412585fd0ece0d947c047678d46158c30c891b13d20af436481f30aea1d9c3fa884910621e6c40f883f21061a04383816f08f61e2628d85168bfb1a8c2b186190c7a23ec49f895110de07cc360862b057a032c2ba876712461fdc424881d0ffa203c4238789234a16442fe82d3086a0c2438b51158d4618648d685cf0c7a42f41b0836b222a21ba7c0c6190d463e0488ac24f222a246c48891b58c56453288ac24f03e60afc8da87669f03011c7c088fa900701d48d685cf217a227c45a88a311861a9c24ec365222a01248d591e3116101d602491ab008a01d400f804701061274358833123520bdc15d868f042e0d2c37a8ee50b52200c1b091e123d646fc1b1836511e947ae44c83631145200e7b88619237e093c1a0879b0f42212440e8839100647ac47186a30e0e148c46b51eba3d627448f3c56523cd47ae2b186a30e0e479c291898ea3cf18bc36491f2a37f18640218049127a233c49f85630d46083431786c90b2247dc3fe4f71916a226445185650c5e1b241068251237d127602491ab23e212748f08f711196243447d891b0c2a1a8c8a4c25123bd3dc624e91e123e201248d586a7229218647b888e3127a277c12691df86ce47b27b8d1f1093a45248f081f31ee2233c47a836523cd3dc67b880471f0307cc7c05149a3c222648f58f7186c60da44a849618a9a20ee8a4883a8eeb07641c8449da3e201248d58075003e020c1b082171dca1274465890d11f624442b1861504a20b041a0820d0d9218bc3d08437103a1dd447f449d80ea020c00f91f1042e3b941b08049235647d430c849d11c624f44e8824d211a159410686c90c5e1e8421b881d12c21dd63ba88030c7609d48ef8590893b47c48fa82bd06c207cc7b888cf049e0d043cd8849093a235a7b8d1f123ea007c30c86a700ea020c10b8361008601247b8908d0f3647de42488390e0e146c2134f7183e63b940238f71127d47d61b091eaa3e708342c851f1a2fe23ec8f7c359114547b6319914ca3d71a9c02491ab1132228c458908d0c2a1caa8f4c19b0e0d479e0238f80893b1a8c30a85630fe21e0c41c857705b2127438351e58d46478e30a87009dcb15a477251e18d9a46da3b3c5630fe21d9c2ba826523bf16a414f86669d2f3dd474b830f1ed547763c4876b903a1daa8edcf7d1cd60b3c7fa4429808601242378428a3b3060465c51d78c76199a225c63b08ca112a846c2512119475671f81811b053b962e786cf236139267728e4902f23c6a8e9c209053e09d28e8cd8303023b828e7c1f31ef9473631d84650cd5472e2e791c98c6e199a8a6c70121d743ac8a6500fa01e405a3dfc81d0f7d403e2b8900e9db735ac6ba81811db535ae0bc818d1ad51cae395879aa38f)) (q (ReplayFast.packedGroup 6 0x426c3875373a1f61c3a9b8c4850d2d4dbe1b28af0a6db147435286fea6d71f4c62253698bc601d404953018dd61b9c34b4133806200ac0999300a6cf04349a9536587ae434c1e95363827a4d8608a81130d2d4d7e04e80eb01614d761de87438f761d0a9adc49b26b3040c09153578bfe108a95ac5e9256a17ba9aac41d0c154d4e0b081268ecb057411d833a8787163410783c30f761d929a8c3b50c3e182a9a7c03b01c61cb232ec65d0cae182a9a6c6b30b114d2e3dd875491ef23dc1b288d0a69315148385347810e142a9a2c0f708f14d0e12386faa6830fe41ec533f8c8a112299ec64706e21c7a99dc5ff08492aee99d84e709c62aea99dcac309ba2b3299cc4b51da14cde0b4850aa66b193c83c53338122022423c53318b560eaa997c11123214cb697981270a1a1ac408650ff8c2243fa995c4150c154ca622080d08f7b454c3de53278afa0ed2992c1170d2d4c8e0f38202a64308dc10b531f898e04f298ec4ab0a094c6e0858126a633027407580cea62f1c4498ad093068142b609b90aca1ff43fc37f53138d4a1474381513b809244ea988c48509a54c3e2f88710a61b1cdc415530b81b603647935309813202e2983c0e701ba375a698c3ed1a614c1639a87c70b8d4c0e30c86a50e014c068fb84d2a5ff1b04889910510254bf6347869509a520de1f98836a5f71fd442652f9a14648c441b52f78d46445a38ac7152136152a97ac6190e094bce0b2812ca5e305a4282808b03bd4bbe26e812125db11f425152eb82b604fa974c7450e994b9e3c382d4a5cb048416a52e3845e1cca970c69b0e054b7e1ae92158d4a485296ed2dd1806139c61c52dd89c6137461052db822204ea96cc6b9258d4b5e32086d707a2167a96ac1f30d5615d2969c2bd10454b462b18822a11b0d4484652cf8d4a1c0a966c6bb10454b2e2fa8706a593185430c8ad8a58f1bfc3938712a237446c80552c589ee4ac2961c6d70d2d4b0622e926f8c8249ba95fc61f257b1acc85152558d5e4952951c6a70c324a8a95dc7cb0fa94ae6366871ca56f186437f52b58d9e169a959c6cf25514ac636892a8a4771a9c91d52af8d9a4aa2956c4df09714a461609290a557137c24f52a98d620cc437b52a782b204e2952d10523cd4556364820d23ce455418c52a386b21c1a950c5650d92208a20bc4170c154a7e1ab8342a53b0d6c3538702a53717cc37f52998d361a9461052978e6e20e294ac091011a1432949c3b70979141e23e8506a5230af45a2509f8d62427a947c2c106854a360af813ea51708ec10e5289811202340ef4aa186b60d7455052878bee1c3a942c15b027148e623e9238a507187c1da52818c92182a93fc62b06ba140a8b9c3ef046a115e8b98456a4fb212c93dc7250dfd49e630a86a30dfd49de05280d4a4eb0284058527382ce024a938c45d0a4a157292ac6cf24a949be1e88442a4db1904343868307a2167c37584cea4d71a9436184dd24d3497c2a452678b961bca932c6d30c7e1c62931c3310de949863d387c0a4bf1fac3f4925d8e4a41fc92dc6ff0be21c3a92cc5a90de5495e2d483b70b3d49562e592478b3e16942ff8643221a491c10b52538b52494626d86dea49f1c9c380524d8c86167a925c1e703fd49263e88842a48f078c2c15245873a0f4a921c70122960d0a920c4ff0baa1bca91fc23d042d48f624d8e86a4770d6c38347b187521ec4039523989be12da91bc825246b1b7c919c7fd105516062ee8580a463187c1d990a2a45f028c066522d8e4a20b2915c1112453057409c522780660f52912c16b0a19488e0ee90b6a44309242f4521f8d3a16b4370521d85320a6c12a821a8eff1dfc39a521b82c604a290cc0a301a9485e39a877f0551485630c8706a4271d2c396513f8da2023427e86fb227e1bda8a1c0a32285484605180cea41f04440bb520d88ba110a905c6cd0e31482615882ad0125481e26d86faa40b0db4901c6470e3d480612883570e0e47fe8a58344a3fb191489651f989c641c28f8c0fb03bd429628e90a4a3d7149428851a5848e17a28c9c0330271463e0888138a3031a7c27386de85571cd43bf82aa891313442678489027144fe35785e8a1ef18543834f7189c61b7a6b5c2470bd921263668834907b03bc0694837873a0f5a41ac6450e3120c626f86de905f47ac7b844378c6a10da414c05523f1209e23a918e8edf0a843b745818ace1602412c6c7227d207e2b291f0903b063c6b5481b809e464a409c56523492046122918084a700fc12948098c5243da1a4c3630691201e04f81768ae7158c2b9458f8aca163a0fbc03f03ed07d601f81f4875701041d543a980820ea21d6c041075902b601d80ac8263013c0984123807a048a05bc04d016d02ee02680ba841f014410743bf80a60efa1e0c05307810ef602983bc8787014c1e145918aca16423b4c83d0ed11f2e41e87ca8fe720f43f9473790921cda3fec8490ff91eb640987ac8fdf204c404477d90261df239fc8130e7d1f0e40987c28f73204c3dc47b79052201a3d5c8290f551d3e414874e8e8f20a43a347a790521eda3c6c7a70f191db63d3876c8fb71fbc3ed47d18fde1f423abc7ef0ead203640e88109017207440d47f5906220ba3c3c8310f0d1f3641887cc8f4b20c43fa44098f4a10223d8c7a50f611f9e3d2880c8fc71e943f147c58f4a) (ReplayFast.packedGroup 6 0x2da482c5670ada2412622d189187e16dc62251898b5a16cc620517d828e04c289cc0e50555433e345869109a537866a28d3b0dba34326eac0c1089134d62b4856d0435336e2b3856d0486080a65acd23093634ea650ccdb0936338263ac5670ad60ed24fbcd3b1a66151467449db82c604b24e5d0910685270e2b3856900fa01ec2f449a7934e31d40c68ca0934f06440ca8c628eff1dfc153499d8bc219924c4c68b0d0a100c8be49818a5a292a4a5c17502e6440a482c2410405217e6948d35096632d242cc5670ad21d26047808d0bd11bb607e84788b37189435c871085eb013c17a8dd28aff17fc30182988603057c98f42f590be014c70a859b098e386c4a582f51b920c047088723073a25ec359857b0afe3882180c2f51b92252c0298e150b36131c70d8e1f0956217c0288de9093621643a489051302245c2b783011bc215c41678e211bf61bb43b2498180ae14ec29c8ddd1c2e056c07d809321a208dc6fd82cf1bc11d2624d800b000e017c03182c902461d243d683a885eb252c0298e150b36131c70d885f00a237a461982f505e21ac43598de11bf625ec70889811c4208f489c49818dba15c44ed497b873a0ed24a5c0531c2a166c2638e1b1c3e12ac42f80511bd202441e483f907ea0fcc861821b1c42385c7088de1006214e42b889170936372461993530d66157c4e149178016017c03184ed075a243e3d687e08b37217c0288de900a6385486c8e21121e386c48b808f01220fcc09f813d1c2200c40888109043637546e4859b093626744bd84e3130207640bc8ddc922f243c70d80531c2a01446f490d91c42245c09e815b02b205746e48dfb0df61b744ce89b90936126426e8e111c3a272c205855e922f217c0298e15006600c408483d71b92166c2bf86b3076a384424d899d13121b742b88dfb05de37822bfc85f00a237a43b28dfb0dba267448b849b059e38446f0857f0769166e0298e1500a237a42cd86830d621c8c35793cd1c22378424d85711311243e0298e1500a237a486c8e2110be057c1fb813d0a12042435887230dde1abc6e48e111bf60c046f082cf0ae2243a42fc0511bd2014c70a8c8b10be057c26383f7027a00cc9b0859d07ad217e0288de910be08ec11e86fb1bf6386c71086dd1916014c70a91891bba433c70589a7099a1c744fb83651295269e0288de910be08ec11e86fb1bf6386c71086dd133a46246ee815b027e26e40ec84dd134d217e64580531c2a01446f491891bba056c42f8dfb27a204f401893610b3a086a9e8c0511bd2056c0298e15191613349e8936103d604e410d81a927a637543b2838305be380c0c18dc8a19f056c0d8813f0272044c9e8485fa31237740ad80511bd2014c70a8c8b10be433c266936103aa04e2867c13d219e16749b0485fa31237740ad80511bd2014c70a8c8b10be086c01881eb27a204f242fce1b00a237a40298e1500ae322c2cc859d27a638849b086dd027a217c1e48092a7a3132c2668696a31307240288de900a6385464593d90996133434b936103d6462410d821f011a08e411d813906d60e428c4c0531c2a322c26684cb0d2e12ac70d93d100a237a42cc93d31c42462436e8dfb0eca0b6c16f8e03031e37228c4c05d00be018c8c453db8fbe4f729ecce1b00a237a40298e1527b2162c2cc859d27a64f6c71053dd8eb2073a9edcc8b26c24f440288de900a6385402e805f00c601849ed8dfb0dba267409e808f02b237240e7849b0eb238443db839d0b8615bc1da53db82ba1d9409e82c5022a1a5a9ecce1b00a237a40298e15106e38449ec90c321b237842c38e210ae226244d684df13b54f6686c93d902ba1bea9ecc13d21b200c437d93d78476086a4d3ce1b00a237a40298e15134e260426f89cb27a620dc708849b1b924f56084815902794f4e2cc859d0de54f4629d8e1ea79f078c0ff4f9384e63e4a2d2c239048e16929e6c2030602090c2d053cb82c204a29e4c5a7247e167a9e3c5890486428a9e2c61f076216229e1c16502494e0634e9380a78303ec07e838ea77f369c7bd825f1f950ebe30e846d075e108a84dc4e70d72426c2a453bd8cc2196c30553bb80ae01540e353b98a4a14529dbc66d070e1bea9dad0b70126178c37d53b38d8a1c42937c45f24dd4ec61208206a75f18dc2e78664a75b493c387466fa2d619b633785ff0cd94eae2378664904b159441253a98dfe48b436f53a78daa1c729d2c031042d48de31385650b6648da9d1c7fd10714e86420880b0ca14e7e24284cea73b0f4436b84cea73716dc36f50d38ad2434a91ed053247a41c29ccc16f210d1fce3f98574a72f1b7c919858e8f0b1e1441653958e2217e41a053938f0e1fd441182d509261b8a9c8c6d70b3d4e3e2e486370cc94e360e984f90abd4e2e31c912ca713090c10353858b961be29bec24f06814dde2d4829f0ca52ba622e841e91b3184446c91e50d460d7437f8523151523669bb8611270a146c2918b11161e2bc41ab93750e022ba434c869b162a4e1c46b88d906624e24280937d0dea177c89d847103ba15729c4d2a9270f1a348f553858e0a1bfc1ab86a515e14e0e34782f8a70316dc2b947f38fe620b29bfd07f0e214df630f841f084e428c07b85df0bba024a9bdc52106ae1c129bcc68d0df14dde308936d0a421c141ae8a8aa6eb1a9c1a88700a137))) (q (q (ReplayFast.packedGroup 6 0xa8484791b529bf1db4422524fa49e1c428c6c475231953769ba914b2119536e2d591e6a6fb0afc1a6937ca9b30c8c35f86e0a82b1594a0a53698bc24da293ec61124f9532630894c8921f0fa4487535187e64d42178c3df05e10b7e0b182de87870f941e152378d8e48da745c05b1d1542c636290b0a9af021c98d54ad87da52b2a55c3f1295551ae35c946a8267020409952a782124a9a97cc61f25f144fe047913e8edf18a43b754cb8582532aa6ac625276552d61f194b4a2f7015c8bd540781ba501a9fbc0e127ed502606e9408a7f3052c9fc535b82964d6a920c6cf2481487e35d921ea88f090ca23549587f25252a11c1692845510e11e9442a703183c9c048258c5a20929c7c61b271d4b7e29192dea9a708fc100530b81ba4c2a983c0e9260d4b2630892c8903f1b0440f481b828a206a409c6c11025462606d82a90eef46243bb40cd81d60332a68c161263542d607790b485eb013417a497b87e625ea9f3c0eb27cd533e1fe8c74a48b0fcc92250e387e6438a7aac0471ea9533632480cb053942c61b290b1229d532e1278365068149f693e93b2a9270b14a4954c9a49e4ecaa63c6cd2261176e2ed9230a98b17c42fa9316a987101428654c18d1a145a8b6c24522d952e60b194b8a97f51541da54bd87da03a439654bb88021422a23c3ff288d52e669f82ee819b027498c8649019952de0da92110c9248ba908c1b5242152d6257842f07794af60ff92bd040152ce3578582a96303bc85a860aa95f192422354ad8a7210cc22a54ab846a055c3985445a88a049aa54c00b0751529e07a9080a94b03bc91754a38c0e1132a50c36b0525527e01483b4a89f0594a278126a93b1b4426c549b81e203426a9c2471aa55266053860aa92f03f41238663057152562ca843f07a9524e1618036a643078c99054918c76523e30e860aa2f7056c8bd490f921e0ea2a46c64706e21c6aa45c61d23f620a613e80ef1051522687e8654a90f48ec15e9296a90b1a1c34686f6a90715ac2b486910d16133ca40c3f507a94f7632387190d16182a9a3c0d927b90a6e045934685270a6c3038292a8ff1594311910aa8fb4194290852314ad51ee4259091251d51e62468510a5074a0c21254778842109430f897aa8eb21048d38576a8e303b4908546982c2049c98d810f0a2d517e0799080a0cb14840ec81d103aa146ca3490650a46517aa36c6c709be48daa2fc5110d1a517c0ec946d0e3a3042a36c1d90a22260c4bf8b9706ae122c246803728da303c34d947110961c9438094738c322af2a38d09717fe44045e7851503562e5c8fd8c0d06ca166aa36c1d9212e2ffc36185110d221a3434393670d2a11eca30946d22022f3c28a81ab172e47ec606862506ca1c42a36c1d928da25fc4c181d5109a1bdc85b85d5172e0b049508c0aa8df18449ba546d8d4e1a8c5ac8c09066207ec17e50658a364192a35c69b275951a628d909728d241960ba85149c333864832843120b551a6282840107fa519e0588420a8cb100c22254638582208aa30c68d0d0e1bcaa2fc1ad0a2950a61f38395085e50a2a2ec7330fc213c2a2dc445106e19042245351873a4d42a2cc61b0b05515e1e9940f07ad4c9608c9324a8ab187c2c15435872a50d2297c5350a5d514e1f58732a8a301041f38732a89f009400e81650802024aa26c3f70125501e04c9406a8971ba4377810ca89315440b4850ca88f15f42f55445805602c2487c90f09d9510e2cc821aa30f45f48c381cea8830ffc1da543f87f20f5aa1ec16b0de21014284543b81e602c2a1cc3fd0a0950de36a8720a86b0f841de54338492024a96dc1a925b550c604b80d7017150be2ec861b0ccd50b61fb83d2a857044409e5429896a0ef2a13c2432195225644a889301255096322871ea84710042aa850aa843042c56f541f803a0094049541d83ce0b1aa0dc01b0046024a86fd0df024d0bbe086812685bb0bbc16e8696a8330f842178454a82f021c045850ca82b20843ff8592a82704a486fd0df0219504636886cf07ad0bc602983950f610b7e09482df05e21a5a233c467108d503e32085a0a81b0ba43bc540b8142182aa04c43301714c9e1ff9326a79f08dc9e75407886202e2a02c26f016d500e0dc922ea803057c96d53ff808603cc04953fd87be0e541de83a90f521ed2390c6450e414fee34d870084fb09f4143860aa7f312cc09853f784be02b29fac08d011e16642f653f3805e034256fc165024d07de0458ade83c3088c0f081f6a7db187421350b5814a09f40684d5381fa42d269fc2f113b5207640e8d5302fa355a636cc6d032605f46324d019a6e14ec69f4cef8146440a5bcccc70a8a33125bbc2cd19de34241688c9496eb2dd45bc85b316ed33d69f68d0119e94fc6075809d019931b665f817b18d94fbe39986dd0f2e0caa64cc1650a1932460ac8109024d0b361668c9905963242166c2cd059e33c29f6c22f045233aa679c041007e33ca8bbc1e122ed4fae9f5818f02fa32329f5cc9902f232fa9f2c0df01ce31c29ecd3d918da063464c53d9831e4f92650c68b0d22133c3028443191e337c66e8ce119424f6467253e985da24129f3c09d01a14f960c98c62a7c7327c2a28c9ca7c31d4409853df8cc648829ecc42f095e2f329e9c16102594f46098919b09d94f36085812aa63f035c39951898e76) (ReplayFast.packedGroup 6 0x2b1c1b48af5147624dc34f86db0a46029c5d995a90c221894420883f22a6202c3fa908702e605d433f8bb12217550c18495488cff1b5c32195f129fa10d612a9376814f2b1c51d836915ea24dc49c86db2b8e2ec4315856506d22bd431e8a3b0a46121435f893712721a7c843817302ea252c937948f014e1c0c555824b108220fc41c86192216454c9d6867f076e10d41d18b89076253ba33fc69f0cfe18ac2b286bf126e24e4ad6858f061216a42d69393175e42645a0467f8fea159435f8937127219fc18192d30dc2487c2d49099175d571e31e85692be20f3c053c63d291e421c05382552b8d57c636b848509b2133c2cf95eb826a530a937c35d15552b1e93795eb274e0b0456355eba4de57d436d84d70d3e4104af884df2bd630bc61595f78a465792afad26f05821a7c1ab95a7107227949cc8342a61b16cc986529f858256a441c89e5253d57c6af882c10d7e1a7c29183572116531488b8c28ab630d5cad895a6abe705bc28955f1985e57be29195ed86ae422aaf5c6370ad21a7c16083572b4e20e44f283412b6b092ca47526f8d3e148c9378bb12bd62edc9d395b4abd7445c30c8aaaa4df1afc291869f22be2edcaf295b5176657a441c907f0e2218c49378b88abd34b7c5555577a35a49ee149823d2439458e3088ba30d3e2ec4abb85b322c620c428d927b1059579e0ae813c891f123c4114ac78db6135caf18ac720815796312927cab6b1b6c26b95b51745553634f85b72a99578e12783552606452c1a055e18dae0f449ce95dfa65e1362aeec23d0439576e1069548abb31fd4a9083032a01575e2d9858eabab1ae489a55d38fa2128aa77c45f29dd4c3634f847d261957462b485e51a89558e23e9562aaa71fd43e6869f0952554c36f55cf83920a7cae6c31d0721572e3e587feab930acc899531786ce18cc1289316ab8f05cc01b55c5a93205da8bcc69f08fa137c39b9178ab8727943f8559b86aa566c90a55c185660a4aadfc0cb038956f6291929ca6ff18cc9bf55bb8c36428aad3c5232b4d56e641f87cd09454c3e98786feab6f4f9c0e155b589be4102ad9c3b1074556c641c907f13ca4e52ad7c5ad103d494e96b9253273956b63158592a3bf0d54127861923bd47fe8ff8702ab574a542694c3f8b6e30faad4c6ff2b4e18445d955a786ae1c0a92bc51b212d12de35e84df08fa1f5c3fa84b724ae20c2981c3552605569615f929726e9568e07680ceab4308e415c559f8d0a159c7aa82f8ab3b40b481a86dd1fe9566e8a59168ab330b8434b5597808e011417f413b82b204eaacac633249d564e0658292ab233a14837849b20a1563e06591faab1b18cc38849819302298aac5c6250c22493a919c5ad243e48cc40f55898c4a493aac3c1c50382028c0685585a05a406c24d8e6aab07025c06b80acab030ff4286557f87f21342abec4d309a2121c1ea548ba91617f2abdc25729f955e6a4c9536aaef2e8c5c49415176155d67b18e85031a36fa969d2d3168155ce9c9883e958f137c56355718b9219a2ab7c45f084555b690981309ad306646b45527a9861014a93530d8d7a4c34418556b8daa5232ab4c049008e1622a8ec47d2a394ab623e92acaacf149421255658dbe125c2b952cd8aca4b32ab1c4df1062554c24f478d8f1a2112a8cc4252a32109a845c2c10d4a422aa2ec3f128b955862929524aa431a9423e95208cfb17ec33e8340a11711f4845555f889e1562aaec4f70da24c429bbc21526ed556e2b883aaa9e31abca7853798d0e4de2aacc3ef0e61555e090891aaaab192422455538b520e9485155518d9e167aaa7c5a90c3e52ca845c6cb2115553636f84912701552e02c805b0b4d20261068808aa93188c2d986bb0b21551e30f90a2aa8b00f402084a6aa8716cc35d86e0aa83187c2c2553f95de2bcc96b8af8aa7b189c32955218aca5482a9dc16f277154e6086812aa38b00cc01a91c4aa6f4c940bb55358fa21a02a99c5650c5a2032a98c035076253c2418c69f1061540634f9500a55711f4955552f82de1452a96c7c1283154ae22e95298c92110a418c6bd1061549e04685eeaa4b4ee4a748bf2aa4732440e055218d8e208a3b9c2750ee61642a8fc63f0da61682a8ec4df09454e4e34f9392aa3700bc0198176a55b1af4956551988d60ed2a8bc45d08494b4e35f92d29e7b4d7c0e14da59cca36940c68f3caa2b06640cd8f3caa27058c98d50998d664262a88c5090ab1543e34685188837106c3054d5f831e064c6af550d87fa0ed2a85c6290ca554262e595078d9e168284cc61f214642642c1550580e61f1422a55038d5e172ca2a55018d7a137c37154ff82ca04a2a7ec05b079e00daa7dc0f72101416e1dd905aa9f3113c21048158ffa2052a7bd081084953d62d98c52a8db015c02a81c4a78f04845c050dda1ba464426c510da78e17b48515089a21a160c8448588a82b1a7ca3647db8d9615941dd94150d020c5c3ed84bea9e7032c0e1509983f64262a78c589278e07faa77c61d0c7647ec221935f12f6108a893c649224d1e4612882c1041a0c6413a90e90f21474e31b866923a646c29c1c68327054dde321829526ee1682a76c5a90ca553ae06084448277042409d45758c2a1a8c2ba54e98916144285dc47121751c6e366871aa9cf16b48f354e5890a47aaa71c5ff0d061c6aa70c359049a)) (q (ReplayFast.packedGroup 6 0x1e161a794d90d7e0b043cf80a709ce34e423e878516d630ec27386db09ae1a7cad3960f06ae41bc41f883918621fd44f2861f0d664604aa98acf0b52093c85183470832573e0c08dbc9a731a7c35f82c11a724b0e411883f2b4d34e63cf80a709ce1b6c1a784d71a711e7e3cf8d3d88f647aa3cfc69f0d7e0b0429295a7107e34f4411434f869e4e2c3cf4a91ad0249e23cfc34f24ca0d5c34f95a7107227948e1883f0fea0d3c36a90b90d7e1e7ca7280a7210e46040b785b32106093c548479f8daa42e4b358a1e869346141a4478d886e0d221a7c69f29b20b043c6835f069e2a8c1ab95a7049e20e44f29399068d0d3e191834f02423fd44ed8e6a8f1b0d5c34f95a7107227948e1883f0fea1e34a6c86bf0582539430e80a7230216a48d695cf11ea2a5447c92c3049e1e7aae7ca0f049e55ee9cc9082a5871b6c843816f068e093c56e88c711862a542d695c715c11e7e843816f02ea05cc1a390992ce61e7a921d14b2105224e2e485848f1b58b434f94d90d7e539405384e70f0a1e34ae78567150a0d5cad3883f10721fd44f29181238616a42d988931466288c540861f0d66190cb3c92c32722182c162957a8f1b5364a7280a709ce1e1434f86bf0582421c0b7817502e6573cb3a878d06ae569c308883f1072490c3fa89e506c646041a385a90496159c30f860b0c862bb447a88f921311e3634f94d90d7e0d5cad38611107e59fc3fa89e913d6598c3c656758d3e27c44f78b812b4e59d484c55cfa9ca421c0b780a709ce1b6c34f94d90d7e0b04b41967b2be2583c5f8862708a20d5cad38611108220fc421924310161fd439483610caa1b8cae7854cabe31904af8567b85820d5cad3883913ca59ec1a35683a9ca421c0b780a729b21afc160968306ae1844b07967f18a55a0e34f8c570fa6569cb40c5ad2ce11e3634f94d916fe569c3c695ecacff1a7c16095a72216490ab3ec0cb215558b628f962cacf7093c57256798d660b0c961561ba296470a3c2c69f0d7e0c8cb0d87850dc559de31384510ca159d641f96738b521fd48c05671a45a4602b37d2792746539ab36c36f22bd59ae36a966986de1c728e1c2c12385599e1288340ac831b5cb2055f1abe22b1ab32d1a30dfd598e84c85a9230159862949070acbf114432a565d8c4a1942ab8c6372ae14c3e416882b0e4a41fc987565b8c76182a9e8c14b27a159261ab960aa9b30d5cb2446a18d4253629cdc69d2735596623d8518acaf0dac5895655a62e2c4ab29d0192ca336bc0cc8e70a13718c4295909aac9f063c74356458c925912b26c4e30a8d57c61e895f0ac970dac3ba563188de58c2b24c6bf0d3645e2b23c5b3104959160658296ac87502c058564187a2136289bc63b226d58fe29584510a8d58de1279636aa5f54bc947563d8c6214b438b563b83b249c2b0dc69f0582586ab1cc36b038145e61608365229f5314380914f22f158862929620ac6f189485856358dae190c2d056338112021c19d5603811a580ab18c61d2b9158be2ad94bb0ab958b6a7280a6ac57061c6c1562987260e2c0ec8372a97b194c32894bd0dbd589e237866c8b4718dc2d147bd8aca1ef48f35625a71a157c27a916aac47174436b86370792167ab10c46f0ab9587e0df81c106d64f9aafeca3525ae28faaafc6df0ca2136caaf55f58d0e47aaaf4c6d709a5558e24286d72c1257a4267554d8d3e558a94fc7f50d3e158caa65179a98a493a8a7c8390bf227948a7476f8b6608343b740a7814e0d8434f95f506de45e451d95fd210e05bc84b851b253d57f629183572116298aaf6c69f2bf945e605395f506de0db41b086db0c7244b426b95ed1476587c26f8d3922f1587e053836f14c557d6afa80a706c21a7c5db83570a46422c6179399251e455c42295a6ac3b0944b0955ed8a462bd4af68b18aa9b553441156098ad24b0a9c8c643272157d6b0480a70d7e0d8434f95f5058256c2afacaf50a4657d44258725256e2aaab04c0a706d6029c1b09608ac370c8cb0cc121069e0b528bcc25105821afc34f847d10461e7c1a483410316060c8bc56178c76522ab0ad50f1069584e1a09611a2961c1ab07c6110d3e1bfcaff8841107e469c3fa954cac1b0944546560b8c4a5322b04ca3b140e0b04af1551d8d3e5472b02c5ff2c09581e30886feac0b4cec21383fb08f1580e04382b8ac03168c26886d8abff158c94b9278abfb0c8c15e835b25c957ee1e583a2a5cf4b9c91d55f982ce077a821c30b20854b9e973883eabeb0da4ac655e9858642bc1e78bf2a587121496155e186a6532aaecc24f21610c66106879f0f1e0c62986c5b30d7e20043fa954906121b8233fc0cb0cfd458e0af94c2958f1214af09086814f2b1c05395e922c60b04891836322be576458c8b27164a159498655d9a67a298cafa883f2bb2457c53755f58d3e569a3edc62d0fb557a636d916309ae1a7c35f82c106ca30bc23e84df1a72208c41f930315ad56a60f88268a2c74e9c8b1510b908220fc8a987f52215458e1b2869f27320d5cad3883913ca420c1278ad6814f458c053513788be44da8b1d3a722462ecc8af9162a6ef4d840a052d3a746479a053cbb7158e029c5d195e909be11f41b48af514761afc41f88390fae1fd483f950122020c2c5c484bb01960edc85540a7814e2eda937c3030dc119fe1e890aa814f) (q (ReplayFast.packedGroup 6 0x16a4b5244b7896e09dc93844b78d325ae435c95f5014e139c41f87f50dc6460411a851d0f9a5abc4218729107241fc5dc86b3177618dc2c586b10d065a8c5d3870f0a8e12dc0a9863101ce0fbc2e087e700e6258caf889ac84ef5ae4afa80a70c661ae4b60871110961c949b686110c1a17d4989851d0d324adc4288729109a1f3442790e909ce4c3c371918117721a6428e96af046a16a4359868315b2474c8d8844f0412153413a827702a6039402682ab07d6063c25456c186d25ae2929c6990d0e494ab5fc5230dfd5ae65dc92652d715af6308936cabd74b5c9ce95eb2c815aee00c8ba4ad731acc5e256b78cbe182ab5ac3b70fae12eab59c63304a20d9c1ab90eba1d6569ab58c05300a256b2b57c03d008212a29d1c3cb09b12ee6b5893a30d665abc6298bb90d7218cc1b396ab0e215abeb5893a30d661a64b598bbf2d6a029c28e83692d5d5ad6b5886b32d662efcb5a93a306d2148c2929044ad671accb5996b117895ace9d183672d655ad6b5886b3178a57d4053851d06c24e8c35986990d7218cc388884b0e4a4adcad38aacad675aac88956b18d061c64359863927461a643438bbb22a25534106920ead5f445c30c8aacad57212c39295a685d70bacb5556ad80322e2ab55c2b30ee94e8e9d196a9abea029a9d1d3a324e31acc93853a3a746553434c851d09ce50cc35d86b3178a18acb51870f24be151c426884b089e1fd439291810dfe16a43068bbb2d4f18f4b52c2b30cd15a8e359852b1776536451e958f1715553600c8a3ea7471acc34193a2a8671aec30885b327514e8e85c9270977700645dd527180322bda907c6112a924e8c37f515b876e0824ad64bc580322efa5e1c6270c522c2a5d8c6af17612f062ec866c976318e43668580974f147435284e70d7249a25cdc64508852e36051920e9687110c57cc3f707ad28fe3f48a3e8b03186c2ec942f237e1604332915b0de92abe201943292831914842493f8a521b0c89a47e9aa9a49c45d89691174e1fa426e8b9a8fd349c45d8893f178a5a445d386c30a521fa45e08611226a212c3928af88fd349c45d8893f178a5a445d386c30a521fa42a3844f128220e45574af9a6da2e6a4a0d271176224fc5e29691174e1b0c294907f22021c3c5c68633224e2be23f4c7e924be41fc34d86a30e1e2f0c5dc86210c6650bc1598af8927f24fc30896a2927f0dbcb4f8bc30d365a445d386bd24e22ec4271954d127e250437f883f0fea1b7c37185a906462d0cb528527171a1c84a5e868d178214649cd817302ea42645dc56a5ad3e2f0cb488ba724e22ec427188430e520dbcaa685472d4a50945c656a588a25a8ea5e8bc0ad431144308854710761bfaaa6d2710a422ec2938d271178a55345e1969f86de4ae2b10c4b520bd55369388bc52d3e2f043089691174e1af41b790850e3a17fc341868d2c4214441a5851b0e0a2e6c41f87cd0fea5532b4fd271297a2f12aa6c4df273655345dc527197365a445d3852303b2149493890750a5a2e32b4ec6b90e1d5a4610894e517610846b4882112cd62f142958aaf2d2b20e483f911c955f2e6c28e86a5256e2abab48c93f12822e34843894b212e2e6cb488bc52d2a2be4893969bad1e5a66208969784aa4a02b4ad11910961c9496f8aaead270af43568820ad230dbca1b568d82d2024c1fb964588021112856c40324410abe41c907f223108461088bc10c4a18a45e2956b15f10846310821115f218cc8968bc48423188449f89412ad62f143188b8d019642b4108912712965a3c12a93bd06d64872108d0ad2ad62f143188b8d127e2504157968d2c8a0844b47c0cb17e60f2c855568daad62f143188b8d019624fc4a0825529460f2c5f950adaad62f143188b8d0c4224fc4a080cb05660dac14c8293038e07a412b90ad29455a2e32086830b42434c13cc23903d209e410b5177844645dab44c097016d5a1e2878696ad0b04fc09c86d126c15a0e1fe804900aa03bc8b656818dde130c34b567f9fce395c24d8fd8aba73d3c7af849b1c7d1e2eae9878a9b1f16b41068d8eacf715d48d1927891bb187446e55d18ace5742acfc6932b3d569e35295a6aab70facaad5515831a5452a98c61f2a6159d62328802a95b0374a56413380f204caab8c61b2ae158f6361963cab5b1b04ad6556f8c3a55ba96ac61725a959ce865809300aa1112a43c6a7290d11fe196847ea383185c96a81f32381598e30e8666ac5b16b462b5611ac224a3ab10d2052cd642140ec836f0c8a1c741c7838d0d1a14640b995e72b6b561c07781c4a30b470c8c295da86330b0418c91c2a2c3458438c5553827a00ac06854f786c6584aa5ec36f2245442634191309a730dac8844b1b88de10924dfc2132c692376237866a8903117c221447f84860bda1a7c15f2b0d0066291801882e34ee4b10846f03ba53da00cc171003218e469c847d069e1a7c84292052b4e20e44f283572386286200ccd3908fa05c41a7869f24ca4814ad3883913ca11fc1ab91c311b6237400c8b1a88ff2c74105c3572385006634f95a7107e1fd4420880b22a60d5c69c847f09021afc30895430b66188caa4967f064e0c94a5e820b00311e7e36988348f0b08fc1c94171869e1a7ca6c87851a7211ec23e89bf1382569c1ab883913ca470c5908a6b0c7a14640b7894b2b6a420a00cc1710031) (ReplayFast.packedGroup 6 0x1a1caf8d4d9147256be2948924a23b1f4c88e94d9147e44bc3e982770d0e559493e8924aacb210441f91530fea56bc184921ea23b1f4c88e93c9a9b228fa88ec7d304ee16b435c86990d0e1a0c88e52358d7248d29cbc5ad272d494e577925315e54c3e3e986b91752494c5c7526f8d7216dc2cd926f2c1d4b1e1b4924ea25f16ec89785290a562ee451b92c70d0e1a144958af112522e145ca8519224e5a6c28852358b5a48d4409512fa25e1f4cab292c784ee1a1c88c884b0e4a4c3a897d12f0fa64b1c97fd4d9172d4b1e34c86871772144428d95e5173a0bac51b525184ee0d5c8f2512f86ca1a1c8f58b96a23b4bfc88983b7109a133c3fa9250989718ec22145bb8d0e47ac2dd87d30d7209dc62586310e1e212c3929279223a1f4c13b8c4b0c6218541ab946aa23b14845cb4c4b8fa61ae413b912f24f220e483f85bb0d321854963836929b257546258af1170a563c5ce4931839a06822dec5bd045a15d2492d1eb014d16ee34391eb124a1f4ca6c86b904ee185434c80a7296e4db428e8ba7223a20fc41c92c724be151c3e687d70fea41fc07396af23021b8c38785bb0b7a0c9c1858631255a24c422b49258fa6536435c869904ee4f2430a8c4b0d6257d405394b726da14745d3911d107e20e492f85470f9a1fd483f80e72d5e4604371870f0b7616f4193863108ae5a44af88924abfb2fcc84355eb8c3a1a1434186372362523c13c8668ab63065c7b35565a9b22bc2a94d4d9171d52de27380a6a293593c8194c4b8fa6312cb549148a25f146c89753c98c2a1ae42d69145109e213442591a70fea1c94ab29278a61f454493c52fb8e4a3142976d4e517514b2e318863315dd452613b87d30d7228dc1ab91e5107241fc1b28712a23b1ae4aea92fb2735312e5dc87d30d721a6462591450e1e1c4c2f88631146e139c9b6883f0fae1fd48c086e30b520c2c95695fd1471312e13b884b0e4a148493c4bb9a9b21f4e13b911d1772148493c883920fe312c8ae911d17721ac48a487d30d6614aca778a50a29345245dc8c4b0d860d5c34c9178a2934b2c34c82770c2a2ee488e8c4b06ae45242909279107241fc3e986b1163e563c5f1852b22b94b2e34c8c4b04ee185488e85211772421c0b78acc98972ee488e87d30d661ac4625852b29de2e42625cc4b0d6244745dc852104ee49e441c907f14861f4c362870f0c62563c5c84c4b8d622e7c88e82770c2a2ee49b6883920fe1ac488c8afc9773312c5dc527d8c2a4db2930c4dd25d9474e292841ea23b1ac488e8c4b2bea313a88ec6b10d3257d456a86c5176a42961aa9178a01f0d9457e42eb83b20baa625d1090fa5304e8078f7895b314640da91fa959b0d5c1b296108fa71f4c56686b1173d2b365668ad90d621f4c61086992c912b3656c86b10fa60d945cf47d395b21ac434c8687214a144428d8c4b0fa62ef45c847d395b2312c31282770d0e144428d9279107241fc8f586b1159a1f4c361871106ca2ed23e9cacd15b2312c31282770fa61a1c288851b24f221044059153234e47ac85286150d621a646168c13188e16ac87f85730ca2204c0748c55a86a4984a0c4acd95b2312c31282770fa61a1c288851b24f22104405915323d6185435886990a522b345348c1314fe16ac3609117220e43fc328881304da113c1db952914412b363e98ad90a5209dc34385110a3649e441c89e50d6231545d595e115993156343851915b2312c31282770a22146c93c884123d6185434c8c1318aa474c93e4c558b563152625c7d30d0e144428d91eb214a09dc30a8ad90d621a646258bf90a522a0c61c95eb18b6447488b52718b5629fa8e9c365147d44761b28bc6a14b2b643e9852b0d621a1c85291eb1895429634385110a361ac434c91eb177a2ed269cc3652225315631286870d06454c40588130ca20edc227844309b21114a7594b68fa709dc6288ad90fa61894b4a47d3abea1f4a628c52324f11f4e13b86b10c2a2b64625936d107241fc3e98bf9182f18c488e47d38d62312c56c870b04ee18549b6883920fe45143e98c1309ae30e426e907098271ac4af84bbd86ca579256ccbbd17722b643588683106a29425decbb915b21ac454186b10d0e47ac53982770c2a297c28e92791082202c22886270caa1a0c85c8a21054228325ddc45126da20ec8524bb995b21ac45434b2d89ba3f9a588c3cd27912b66358878d179657d413b86150d621e346128c4f26da20e44f286870a3205bc1ab86b115ce26b612790828f1b1a0cb3442eb86d60bac69c4345a1221c94965834484ef1ac413b86b3177a0b0460b86990f1a316436283652b611e3635982770d621a0c3c690b916591e3635882770d662ef4343868306c6094453c836f0e4252f45f7915f18aa314430885190d9208340b7878c896f1b148bc427784ee1acc25b86b304ee2b6460a8a5906de09dc35989ad16221a64343915f18261444106851b241d2b6634186b304ee46dc1b78a58951f18f4a4749ad8d6609dc25b89638d0642e225bc4b7183121461b691b6896f53645cc42778d661ac45dc96b92bea029c28e84e704ee18449b68839108641fc394893f2c7e5aecaf896ac84ef09dcafa80a70a3a1acc34c84b7256e2a3cb5c95f5014e12dc9b685f10c1a2ee43598bbb0c6e5a8c35c84e70a3a1a64387925f0a8e213422787f52302))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc3384ad58a4a2b52594c36521152b565e38ad518c23084571cae322ae2114ad34ae3abc22b8a56ad4e90a22425c28a8c210d1a30e441a871d0e3249945fc864718b60f6c59a83bb150606b4b17808d041a148c10e8fb4952319142264a7387ea0f5a3c6c29f05251d7e56a8dd50ebe2ca45da83572c351d7e56a8619176a303c1ab8a73291a0dc4ab5915f0d6e30b462385650ebe2a443c6515b8cee1c02598c6c716610c663648318a29b20e4382472b8e560d1a627c5690ace17aa607cc4f176a0d945da8ad50582578c6074671a29a19c433b93148ce31c44338914ca29759f48ad94cca2530d94a6a51098c221c0287ac6c5272909d61b191c3041a46ec13a4dd5a5be303a5e9c24304012cc631690f4952311f460749638d5a048416c4851813e00da3e9c61525ed1e36160873722511d7e3528c0e890752dc62784dd18790ea60e080a3038909de0838047008a0bf2129c4611ba907d600c8a38820f07d40839265020e1a1c8f587d30752029c12982770d0620d424141f584ee1f4c1d481f50d325aa4183c52708fa1af426f927d0a3a57fc41f87d70fea12e4183950084a71e3408341f587521f4c00c82770fa607d4129810724ca28fc92b966e84a7094c884810684a70ea43e9885103ea0ea43e982770d3257d4053851d07a2006455441f587521f4c0fa82530ebe0064579475fa716041a0fac1f507521f4c3af885180322ea23afc3a9020e1f4c13b86832bea029c85c8a910b3e2cc20fad5f50fa609dc2db83a9014e49f441f87f50d7e4602004c22b054e1dec3af8731001207d23d6c05122ed167e31f912c89072a4452643a98752041c341859f090646cc5ce4483890609dc30a869905821eb412883630ec11eb62cf83a9020e1a0c8d9948d1625167e51b83a914ba167c50b869904ee041c2418683236e0d84160861504a21d861ab85bd8a42584a2cfc3a9020e1a0c4288a5c8907041cafa83a9181a1a0c8d98a5687531a0c08390b90fa609dc2db95f50c2a0ea4241862724a2210440596770ca62c3c1508abc890757d4241859f179d120e1d481070d0e1a0c39085110a32146c241459f87521f4c13b85b7020e1a6434386830a22146428d9279108220fc8d391530fea4e047b893fd09061c848af8b0124a62f4a241c27724f220e44f2816f06c245a41ab91c315150ea63e982770b6e57d430a8699172e2bc431483a90ca60a8455343a98b6e206440b87f50e4a3dc493c925717290e668a591e484a7258c08342118d7a0eec3169396820f46c4108810706ba2b12083c2770b3e08448d891e51082469c2ba86150d3215cc41c89e5107e1fd43e9856305921a1c35f86e10dbe16f41f48ba10582208c1cc91eb075230443d787ad1ee21d842418253020e420a7b8c6bd1ee149be1fc83d4a4a71aec317858ea47318743358423014246aa8d8d1b104ed2a4635d851d152148d60f28258a45b187423791d2a36318542cf87d30d7e57d4053967126d91ac67ec85711ee5167e13b87d30b5a08442cf954d183d167e3e982770b6e084434185a90d62167c31b911c8d631ac43e982770b6e084488ecc2300322f22359c6bd24711ac62d495eb0d0616a48d8861d21ae07a402d82110d620f3c35989a32bfa2982359c2110fa61acc5dcc01912a11ace3e983cf00b60844afe801914891ac6343851904221acc53082110d6229aa359c6870b521acc4bd86832362187486b8bb90a3609dc108911d0fa544be7af81931b79447622f846d07a600bc02d802103d205bc239846f04960edc86a825904260acc1458093065e074493c8389038a20fc41c834b025e1f5c4f2911d21062e8288ed4b7223a1af423e84baa23b00645d64bb988e6187428b9081084d24960d594708d631ac43e986bd09be09dc49288312a024e6c2d4847d0fa61af426f821104ee1a643418bc90a4618dc93c95ff0b3e20fc18396b4924b4bec41646b180321f4a2ddd22d27f50f462db8629054243fa175c64107a259040da844c8423249488e87d30422536489785bb0fa657d4053852b0a522e1a108c68723d62ee41758057223a44bc2dd87d30d7209dc3588699014e14ac49186150a3a4db49378a91107208445c7907f2232571c57742eb8fa609dc34c86870d06134c26c84db076e48d49e4911d0fa6536413b912f18a220e483f91190fa61ae42dd86830d0e134c26d8277225e136402d869918a220fc3fa939b0dbe16a441c907f079e0fdc25582eb15f64c3c4a1836b2c6a14ac10a80a717e607640e042eb8fa61a6435c84db0dc60c7436f85a9225e16ec35886830c6e1684929821506d60bac286808102d22fcc0e052538d724b2c388836124a614ac05381d92b6a1dd288ec7d329b21a1c288851b225e1f4c13b86b10d321a0c93c884122a649bc9ce8ad92b5e559488e84d9147e0edc2d68812ab5f1a1c13b85110a3649e441f87f5225e1f4c35c9181152216a43f4845f2bd55596b07868704ee144428d9279107241fc89787d3014e0bac88c8af2a73b44bc2dd87d30d0e4e74ad78ba8a4df49e441c907f107e1fd4937539d84ee1a1c288851b24f218543e986b10d32447451f92c1aaca445a8b1c81921df43bc893511da5ae4e7496091632c8124963e994d90b76447489787d30d0e57c45638a350a562492b07d12f0b761f4c34395aea23b447489785bb0fa6) (ReplayFast.packedGroup 6 0x5a442b38569228e0d447648bbea28f3474867c2231a8a34548a383750702088c8b890cf1a06477469050cf8ace15a45998b370b562cba5e2c2230d161a143798bc5219d470662f820d1671451e302860907020dd414a4bc58ada159c11186010c0a199c15a820122e21a14332868b0de633dc6a2969d1a2634741318c7b178a103c4f550cf9a62351269bcc430b563132669ccd319b934c6a7a85670ad22b8cb168c5c9a5b34c41f883ef1a5934c66988d3699a7334c2c68ce699fb33f46a250ad8c2a1a8ca3a92789a2b15a42b693d698b314842918c10978b2f1462c4d138ace15a4b4a8c1899fb340c2c68d2a99ab0ba44ed49eb9a8a348c2b88cf6844715a467e82230de2159c4f59221080633541c1855e99fb088c1988d129927315cb1f8b8093d7088c3788601192634544f58339056e4da24f5c68b0c0a1a442b4805700aa016c4f5844709aa25d48a389c0995b083460f4c938446335437885690ada092410d8601239a49bc8568c930ad2015c4f588f9219e08344e08cfd195a12cc67d4c9384460cc485685e119aa1814300866b08ee15a42b682490436436c85b89e911ea268c1069557192542b666a86050c02088c33584770c12478c19c936899ab33542b38c43044616a418e833116e62b5c15e86ab232a470268ac5670ad242b266acd1519a942b620193de9a2b088c37885690ada092410d86050c12159c30083391a2a0dec1be91e3052e27dc078840326d2488268ac5690ada092410d86050c12159c14a8d15056642b28eec26d1a0d3356111833119b64774111833119b615a42b682490436159c6818cf7041a335459751dd8ace15a46298b7f23ba2b828cec2490d16159c2b4868524424674b544d1584460cc437889f70706344e8ca8d1c99ab2bb40f98a94844715a42b385e5049257c42f596af080a0f743268cd50ada086c30286010cd62f4c1c389f7044633ce1ae83571569088e6798cd91a2a344c6788cf902aa039c028822300e61f1422c537da5aa570c9be56c1923e0b4c4aa56bba83602c28ecd1d9191b06340bd8c8cad730924af856b5848e313ab4ec5670ad25a7456e56af8c0a18041c0866aa2e318143009170a32b4654b56c35906aa2d2266ac5670ad2092466a56a98c0a18043354cd587fe17aa65accb5195133466338cd504be33422ddc5bb0dc147668ec8c8ead4b1a8c90056a38d161a1437b569d95ce16b45705375a11e4dd455a569b93d616b44fc5695983e16b461256918ace15a4b4852b5880a4ad2b48cb7b0b562dfab32d6650ae55a3e311862717ed59c667b8d0704be31ea08dc68b0d221a4c34281b1035a046ab37c5670ad2593e04580890bd149be2b4856b24dd53d62b494f50b6e16ac62f54f58ace15a4a7a8c58ac93193c68356418ace15b4a69563f83e62b928eec1f319ed0b4e15f86ab049e07cc8da91dd05a5588637b8405234933be0888ceeac2310142f4560fa82e57d62008478abc357843af53c7a78e308aaf8c403189d57ae30186070ccd57860538c10ab8f571c77081891b05571e0bf81951ae1545ea8b8e3f032a3582a8bc1912a2d45be200916eab5f451488295acaacb3c646c1825f1e555536053875eaa2f066c6c154719ec641a429e9074a8b73d8c837854520d1513609081f31c8d509e2ff8448a7f731ec654818d19d14f26053897ea73b0764ac3521387d6484a9cbc5430a82419a9a8c5e10bc6024a6e7cf63031a05ec742931b1e15249e9a8893929ca24cc495935112721494291939d00aa016c9a88939272e249c83a96211b9d4e7602a805b26a224e49cb89270a9e4f249fd89330a5a2554761939d147e0eec82f53fba6a2539449c53c9a6a224e42a79075273b148c495539788ba11129cace17087241629c3c69b2865387e83590610862387a9a8c53100f2016c02b807d26a2121426c93818da214329a8c531262b01e403e8504a61f1b54242914aa5f701e403e94c70a1944f631d805b00aa44f297bcdb91e0a060473f52ed8c625a72764c5ab147d3b0e31f86d32a95373e02d805500ae3b0c76484311b9d49f61fb84010885494e8938a732cf94946a748bf30a2946ee2e79550a3630d6c8845177808e509a8b4c3f70602131c01983d2a297015c02d84d892d325ac4b48036a2730af41919392a1bb299c2948a70988f1a3c86e4c2198422f246238bb30a5214ac5d48a41171e3ed489c9313173944e6242908705d628fc4a28943108220e48a9907f222644641b08afb22960954b474fb586ba2ac2623c525188d39968f38a3e988f30845e48c47171e14b49764c478a2a2e745208523188e2d1455093cd02420d7c7324c478a2a25144a194e917e63ed430f81fb212e311c9a64fb58a2a05d428891391f6a2ba289cc6910c0617fc22e825308864d44a334fb592f6375622e8c5baa2e4d7c2224c4788ba545c9af945a984330841b78a40984330849d38c4718b629c4630d3870e39316e2938a66988f50945274c39a74e2ea2610d6690daa30845d48c390a4e47ac5d94c398d1a59a2610c71f0c8a2e3a5fcc4af09663b525e3c05b28992b8e5718bc6966b08c489c4ae398420d245718c60958f06dc9974a83890a0bac563434995060dbc9328c5b267a2cd410693a70e3a1c7c61c868d0c8a14645fc816f06922cc256acad50ebd30b63178274981f0d541278367176b)) (q (ReplayFast.packedGroup 6 0x332e6608d229967025c8c44c6f99fa26c256ac5670ad2198c8d2470786aa1c1a253c47d094d115e691869115aa31bc6598cb9009a02cc34586050ace15ac3428c67007647640c480d7030e533c6718cd919c2102c6788cd51ea2337c2238cdd2882335c37c843119ce055c36e845698df2b5469185670ad6336c8a094cf081633c46658c6f288233ac6828d1d030e31ea682c68b0d0a33541c286f719ff37845718cf99a8a59246994c6f9a4602cc8a08cf1199633e42058605088e31bc691840b299e34140c08c7318e233fc63b4d059a46102ca678c9d1946327c67fc431156d33e667894cf0d161a442674c6f98de060464d4cf18ace25ea665cd232282102c66280b3198610c46654ab7895e14e455b4ccb9986348c2058605088e3314a678cc70d161a4467884cf199612bc55b4cf18a72332a675c6050c02199266dcd2315aa1a44659c4190a2d32c6850881a97eb1a4428c4ad597ea1a4428880b31a4618142b4840b0892438c56a8c93992634bc2188d2895ab348ca67856921c61a4434584cf17ba217c2058ad5156d32be35186152cc92b566998d430a7234ea55bcd230816533c28d8ab690bf32bc42f4ab795aa0d7455b4caf995e12bc2588cb0995f349c25a8cb297bb056c96d4ad58c0a159c300856917ba2f7c30a86a30e0e21048d385730b5216ac2d6866523da2b525faccaf0166348c34586050d2215a46728c8f17ea112466f90e308663374a678ce113ee133c257855f17b5334602b811110a12fd62058ce3081e2fd2660c3fb18e932ee6478ce317eb066c6334bef82d2077a2d8c0f303bd115e2b3856917ea2fbc2d585b108ad32be6918cad821631d40478126995706a40ef4c93886610e46924c818d161a4463fc05700b61352622c40119312f160b284010a152dde2b3856918891e4602a8790966715a42b58a72965f13b4a5b84f095c3181430485690ada34d494481ad03560a6410f48518ada15ac0218850920b159c2b68bd2850b0a14a01458d836a48ba14ec29d0b1a0a62111c23d2be104a62d486f4824b088c6868125061215a42b6812917890b3632990fd221104a6092836104460b346a286050c12159c2b48129052a0acc3b085e484eb1a2c34286f50dee05949a84125824a09d41bb8d208ec31a2c2b385690d0a588437a458d8ad215b411c821a84eb09d43b0836b0b191d86304860504ea241413a858d024a09d457083790c12181413a91e3024a088c349868506be4d7c17e92a70ec204941a58567148a29ec50782c10c2a1a8c1278cd102fe584a570c2cd04461a2c30285670c0215b43428bd30dea199cae84905852e04a41668d448b1b0b342c647618f22330414687608f2301142b6856b0146042c01b45af8c22185462b458d8c0a182414a81291a3d0b36111868b0c021a142d491ad0dea34c213ac2750ace2cbc30a86a3024a0d2c54a82cd1656148457f831f85820b4e1279612859b09d454a8567165e185435188f511f204941a5856d15fe0b0412796130a365494511420382fe05e497341298ad215b411e821a824b09d41698cf31a1e088c34886930d0a04a4657812505f64a9c0db8518824b0494576836b146504a609282231a121a4c2b385690ada1a14027830f029233e410d821f051a09fc8618221047a320468282f91a32036c48c8b7b2d2216bc90b4125844634242b4856d05920c7c0948cf90436087c146827f2186023411e8c811a0a2ddc68c8203024a32fa101c567013246242d5836b14f504a61118d090592159c2b6830f195e1634094808d02b2080c166458d8592088c68485670ad215b42b5810902220b3466d82031a3202442c68d11210e0f5a094c139036e06c466c812927d51d8665d8cab061e32f2169c56904ea2ccc11186930d0a0b4c6848d0f06d61e4417d959f254e1d823c8c56915c2159c629856d040a46e45bf42d38ad20d5c51f427584ea15a42b6826b043e0b4c6814761995e0c3c67c42758f220b042b4856704ea0d2cb3387a122ae454c42291e723ca314a13ac68b0d0a088c64986f50dee101412882c10ad215b4135821f0ace09d4b148393071605a41b981b303aa24141068c5318921a8c3b049058c0a241463f8cff008e45dc1218cfb089a024c21c897484eb1a14111879104a21a4c14f964105f232b4317919504e932b62b3856918a62b849be8b7e992715a4649826b238200646564c938ad215b41358bc5843e340a3b0c6150ec1241611186930d0a33e417c91948f2315a42b6826b043e340c3458685044616a437a826b0ad2470400c8d1285a728fc1068afe8447088c6a28d15044618142b386010ad2451c16987910cce34c462e8331041a24146498cea8f230b4c8a3831d0ad20a7c6788bc518ba2f24364862f06c61e425e2c245178a05ac19d829f0c02088c18e86050ace199415b8075080245ac4f088c72d5a5b02678c245219e2f140b582230c0a1a4c2b386010ad21a1419895971a62199415b840122d65a6c4f042d3a28e433c5e2816b0446181434986010d0a33c412282d30662565c6988665235a0adc20088f901250b4e122829f178a05ac18e8567067645c462b8bc917020d441698ae4a2e318045e282230c0a19948d682b700ea100447c90b699e3451c30090cf044618142b3856d0cce34c419b833104062e045e48351192633c28a3d4f50662) (q (ReplayFast.packedGroup 6 0x123c3528bb90a462ef416a8cfb117500e6451803904b50e5e4ac89d484b70b5467d8942807325e45dc86250c32123c35282d50db6011402180390092358473a8ca704c6097c12d8e6b2212395c4208381070a454c405880d1cc238fc3c78397045a054c06f857107d6556c3d787a90f8e1cbcb5885c2914b123c3528bb9114a0c7c4914979808a011c72349598d5e2422497c10724c5243636290a49213011c024861f0b1123fe24782bb104611f449748b58242244a3c7c6250ca50c7e1b28355063d123e24782d5177201244c38d87132a18944558bb9125216861ae95d8891f123c8f2835d1155124e0bd81791ac1123e5dc883920fe123c249915d1251124e4bf852b0a5225644bc8879090a421c17589291a72263a247c83920fe2ee4362848f0e220d94494448f85aa2ee431086250c6218ac4ca8959131e3b942e784650cda0a04224431b91763b9445a42d59772345416a94d912510b5616a835d1a310b565dc8d150d720b542b194d90d364794420883f1072469c83f848f06364a7c411847b1286124c49192ed0a5647ac9e4449380860124ab7431b9a2a0c7416a8bb90d7234642b1831b0c321a6c021804905760c0c13b960b249e244c318956f11fd123e68a82d51772479441f87f50d7234642b1831b29b215bc34d921f0dc6540424788230576124c13b86b51222582448444938102020c19d8107147e5824497448f808a012424984911ce90c6e847835906460af4ab942d59a322ee468a869b0d72020402480831a4a20fc3fa8d1f06760c6c4c3890d06460d6416a86e286372ee468a94d91a3e349441c907f107e1fd43c7848f1772345434d8047009234842c385850d061a1c2ff861b063623ec692883f0fea2ee468a869b0d72168419186e28b4334641ac80830102347c19d8d25107e2ee468a869b0d72012416ac78706460af49c982d50936342a18dc6b9131e240c4ca85a106460af4aea82090dc60c6c26d812f0962134c4bc4d219a4a20fc3fa8d150d362ee435c85a90dc20c8c47d8d1f9a2a011c0248d230c3e4d32247cd190c322ee468a869b0d72011402385651a3e213c426884b22a61fd4392908f0dfe1c041a58355127a348440f86e10dbe0c7417b8903060a123a68fcd1f1a4b345434d8d190c320d743804d1f9772345468c86b9107e347c6908d23930e006449e4d218aca011c02485a90b6616142c3861b020e265448983592271347e41f87f51082454c5dc8d1522261a6c35c86e10612207a68cc8a31772536468a4d178c4a18449d64d15917e266c3528bb91a2a1b148bc89489a2b0d544a44a839506421a689c52b25d934462d989d08b771a6c16882cf0b75343e2b1918a9a0b18443824bb9977242f46824bbb8c222eea684c523211534164618d0513462ee448d808100fe011400f80470092020c042944d13c2187ca784d0593462ee40228047066246a417b89510d2a0d2c46192df049e20e44f2907b210533ee30e8074977348145dc4cf59aae38cc0bd8e2a99e3054c72e4ced8a4e416a675c0cb29465332673c6d52621336e78495cf1d052eee2938bba99af0eec8784ccd8c2a18644584cc786da50da5dcc9a3177227d2169c61905a5331627b855a99870f5426c4cc1a96e50ca65ec611222d32d6440852d10e932b61ca80730f764c741de4ca581de568264fc0f107ea11049f983d4993b00ec026931e937f110466b89bf24890bbe979810705dd326e2278556992b14ac91e4c79884a0e9465a4c759d16110a635cc6b09b131ce21283a50c02108a638c16103bd1f169a5917c80db01b403787c498d71104634c5690ad6520256ac40315a91f163e2813096f30e541de47c58ea21ee41de4457844208cc1178456884b348ca678d230ace15aca20842488af159c2b6820119d91096212822116f2159c2b6820108ad0a16077828488af345467a442596f2348c21284570f8a31a420c8163198e31ca634c7c51a46109464f8419198231ca3e2c7c518d2348c212840b08ae151420c8cc118e131a622b87c50a8a2de4691842508164f8c20c8163198a05ec63847c5884a348c2058d2d16f231ac3e2845718d231d463d817b18f2326ca898cc298f3102c63c81632636333a63ccc9d085e328a63ac4191a4531a62128d231982106463d47c598f2115c0aa831d1a46102c63a808f08324f9463480730f8a1154638817b031a3312634c03d007e00ec6348c6298f3345466d4c6b99e2348a5bccd23084a2de4635841918f131ae691842516f21a2c34286f908ae102c20c8c7318e231ac36e854519cd2de65bc84571a4606340bd8ca5195a33325bcc4571a462de40c6817b192a32b465e4b7996f2115c34586850df2348c2128cc119d6327c63a808f198f4c6c0bd8cc699d71b74673c5250ebd331664e931b19892de622b8d23084a102c5bc93e31983063422b4b7988ae348c212840b18ea023c98d817b16f110966918cc108493386239966e9993092489d4c6998d24fa463544258c021094691869118ea145c0459080997f32fc0bf817d1a2d32fe6648197197d337e1f6845522ea13b266dc05300a233ea55bc10527a1115e22b8ab69997092486d4ab79a46332c66d94cf0d161814348856712f6133c2218d2b1a6634ec6a1842f156d336e645935f19b53376b248d4499b718042124cd78882438a5bbcb770ebd) (ReplayFast.packedGroup 6 0x47848d9836102ee1e24b094075810600e400f8021042e041c16a808512a21b3419886f500fe250c7728f4d00e901fe16a8951009215bc04180850c9a17a48af836f10dd012601081070092242449e40498042041c024890911610126175804904a200841aa807f23520aec0408629054204a440b90910e4a1da41a387050312099a094c02123521a3c19881070252194a040c35500920d8c8e195e322ae21143808219130d01fe1aa80490072007c04182170692205c03f83632386455c42287010d3608644ec407f8042041c16a808100fe020c042864d0c520a8432988930b5227844ec951f12050d2684891c2809300840838039008e0124471934d0b0e17fc30d889911fe0d5401c82c105aa23d40418085069220e44f2834106c21c6c8af85ec869300e498188d685d7008402380490c1a4d346664219808e012401081070b0e16a49a6861b0cee1a6cb338ae30f42172c8a991e713c500863de83970072011402380210692457c17584290fd208644728611092a23bc35d8e890b763e3a214c0470092161ca71858484330bac00f808300721ef41a4915f0432219c21442eb8f7a0d248af82eb003e012404180850bd217b438d85ff29e1219e82482731f851fa63de834922be00841758903092a279c2d589d8892b0d2495c87bc88530d2400d807f007212540688e09003e020c01c87bd0692457c10c801b00fe12540688397008a011c6f38ddf1b8e09b416882cf1be238041c08df886931ef41b7886f004218441a48429072d0d263de836f069110de353886c869300e4433402180420bac3f4834913aa1ef42d48937116a4ae4571402180720bac47487bd0fd216a449b89e3041a1b241a489d50c2a007c00d801d092a00844b4839706c2250c128843721191fa6175834913aa185400f801b003a125401089690f7a020c04287e924ca0f542f489e310f253944da4879872e1a9c0228043008e20941dd87ff1b6a39e47c2872505a247a23f4c2eb0692275424a807f010a11e43f4486d86a258721a4c2eb0f7a25641a447e98092010c17584210a360e5cb3d81f311751ef624a839705d60b5403f808513de25cc35387e9139a11e422882d50c2200e447a862900860124210851b2c0e210440587bd0ca91fa616a89a30a46149416a82eb13de21b4420880b10f21fa44fa808100fe011c0248083010a25644f090510ae23e2a43cc2d50c2200e447a862900860124328852529f11fa616a85a90b6e1fa44ef486d85aa0bac4f78397105f1a9c8d8449585aa0bac24a89ef072e20bc46182d50c2200e447a8629211e538442089df1016194c2d487e8905f0b5401c88f50f7b0a8446144959282007400d81772c29123e308842986c653721cbc39705aa246cb34886c872f0bac489803911960b5448d801f0106021436986cd0432244448a85ed23e50c6e16a803911ea16a42d6951f11c90bae1af82d5072e0bac48d86cd12fd0bae175848f23dd0bae15e80830072007c10b8ee50092361c023864d05d6226418d88b1041a20bc7b585711f490bae0418039003e085c0248d870086011c21482eb11c6083449e8d891ed6097c4914429808e473a1cbc04705aa00e4040801d003e020c43c89f5122a22fc1ac8429042e0cec15e839713b207cc74b813d2cd604e21cbc03911de011402380490c360e5c2c2899b13ce16a4364820d0f7a3e9424a8e4a90f3020404188790676227c16a891b06ba020c01c801f042e020400e8ff51f560c2418790191d7a0dbc09c4879810602044c7833b0c7242141ad8323008a39640908878931f0b5446182d506b200e447a808100fe007c0238083010a085c19d83231eea3e6c0f9820d13c20e5c4f4497fa36621b24bccfcd1b2a098c7b949378072007c04182172a3d248e1288c2c8693250c1a480191329240e45a8d1091ff00e4128824f113123ee1068b30916b16dc2d689e2915718ec2328442914b06047754893808e0124ab485870c1a53b2406c25121611fa602380492a810b5640682d51126229415087e8914b224c4068039121a233a449c80d05aa00e444988d7119e0d94afb4893901a0b5431283692992228ca6c848f117d203634c86a50d4624244c347e985aa18443128043009244641b4884f2bca202c28d94f90ca91ebe1b485c38d4a57da24ec3670b850b5616a849d11551e3e31b91ba8b8709445da449d85aa170c24e467186aa19c22e1c1070072235c48489870d46477c494449d85aa00e4481908f107241fc88c88d688531a6c3538914872f186c21442d585aa0e5c57194d912850e5e01c82d511d24464425872518a20e5a247c045008e0d2c24e917e85ab00e416a8cfb11de53644674429808e012444942d599f6446442587250d4a0b5430c92b726da146c214954c85d701246c38ee513a10b5645f94d91145096e89a87272c0d00e62478523091e00e404080450086012429284212b2236fc2aa8dce8073170c16a91a90d2a0aec0838909091e1a945dc825b2c0e20e483f883f0c2200e43629129226a24f449b886f0ac657fc295851911fe12544528caf05d616ac3f445c3891e1a945dc825b2c0e20e483f80392252048447d425b8072123c16a825b19f622d212dc04705aa0cc402282f70696123c3528bb90d8a096c8bc88a284b7123c3528bb9121a096a01cc48f0d4a2ee401c890d0072)))) (q (q (ReplayFast.packedGroup 6 0x13fc33789b50b5217f441289568f4b18542bb87a5107e1a8c95b88a89033136c2ad47fba17a18542bb87f1116658c43fd85ab13da58c483f94e513662064a95910112cd2066b1894e50a4a20dc40c896708ba55549af84209033149421586e48ff758c430a85770f4a20643f8803f008242b4677851b0ff60d7445c47fb869642f431186510ca6113c14f87fb06ae253a3fdc7fd20fe444c40f836104120e3c1c582930aae077419b8055108d1db630a85770ff61db44a388bc931b20bc5714947807600fc4a3835d04d1251e1278946916722cc30c835d0076329c38088430eae20fc3e6803d195606940b7898d2cb25512677c61523ca468c2bb4ccd86721bea655c523131915de01f80410d4615da653c6a5131909d610e821f012200d41ea401b803609d2652c01b22dd314600d8cee8237006c08d4c4780364672616c01b26a12f1e00d8bc697e7006c9284bc3803657f25d8c01b1761160600d85808cdf006c3374bbd80365a325dcc01b2ce52ed600d956296f3006cb124b1b80362fca557c01b2ac12a3e00d94fc93eb006c84c49ef803642ea4f4c01b2319279e00d917a93c7006ca4944678036119a4f0c01b1aa5277e00d93b49297006c4a549d9803647da4eac01b2411274600d9222908f006c42349cd8036460a408c01b1021209e00d8826936b006c8b549a38036440a2f3c01b0bcd266e00d90d0932b006c8654037803600da049c01b0125263e083837906fa534484f82f70d1e0b0c37a85d917a5250e1068942930f08941188f9c92ff0f7c65649739b56097c7be496986d2403a4acc6a321ed254630a869d258249e24a4d55d036e421a4a1cb31220a58f249ec4f70aad24de17782fc92531a44346868726ed246e245848507b5245600d840122b10c1e34f83069227181c91c49118da25a02021c3ed008510a60b48428863f186418f4437857e10da484c695188d1eb601f87ac84231a741084903814e4bfa47fc6a32bfd21b628f886c91eb056c65547078c321c1a477c69f255523a634d920e86330d8c18c48b58d5a22d2451c529114523961ef8b7880430fdc01048e38502329246bc4872bf5233e3128bc29197035cb4442f9820e0be217fc10705fd0bee08382fa8d6b041c35a48c3809e3b5245fc16302ca1bea45dc61d163522d615f961891631ab497242f180820bc21e1c2290785228e28e926a913f15b4b3c48998036101412391829127051408184b500224f82021c539008521e6a688e7090df0d5c8ff486d8d5a4bba433c05b00ae121436884d48fd305540a986e28f7b12cc70c479b80b6015c3c4c48529391da676284311d951b968f593b929ca49148b283f507ee1084a2f8558819b11749068445019a4cea355c8372add111e89b845f0c7615ac2b48425287e0e94223935f2add185e00d91370bfa091c22f863b23f6110ca4580ef07f2432c34286910d16313c27e880f09a518360b28c990c1a1b44282460d82ca4cb217ec10705f917be2f794b70ebe137453445ef94ae29542718a5e8b7718742b9cee50ad2472c9d78279277912a62e991c88943006c85b449581a6033c23c80a5151d124600d8aae8853449428543d19b3a370c36e8dbc80231cfc3dc80b900220ef21ccc08b011217b21cbc01b0d1a1bcca42824924e50d2634d86a722550c6e01e803b1aa90bbe0b282ee85d7187c6ea42d984e209bc7d742d59bde37941368e0484ef184c12682a104c9099e60c861726ea08661a6824f057e07cc3558617108220fc41c876b0f0e279413482d903020d1a0f3ce6b031a36aa094c0f12651032600d868f0d2a452cafd8036815329d41b28a3a810b00fc9714083829604c2040c257019202a203fc4a90cea128203ac01b012645b412386f48093006c07e8d5322da1bd2023c6432a124f3ca8140458c361764a59404382a212c4597919b103500e600d805723410086263830100660f5a00fc10706f60bdc17d823f03ce080200dc2d5008a006c16089508037008402282bb04ee041cacb838106ea020c01c801f042e006c024856f0086011c042915f0bd60b044678949114628fc2d6820d1b1e3dbc12f8f96808b01d41ab80750092479441c89e500fe20fc3fa8045063a020c01c801f042e1a8c8e186bf06361b8203fc01b0072470c477407580ea01fc93c804880ff006c4a486bf0072233c16a8951008a0c74041801f042e012435186150ac6210441f91a722a61fd441194e7147e547c2d485730dca124449440458042006c02486a305aa00e413b868f008a25444678949114601d41e88943236621ba03ac523125101160108047008a0bdc1a5804911fe01d401082770d1e011c02282f70696020c01c801f042e006c02486a30ade0b54042836106c623d447791b711d217bca8f91e52216239203ac399068100761cc91c2803701d401080490d46185416a8039008a011c19891a905ee0aec1a588ff0036007447a401b80420cc48d4868f00361934024856f020e020c04286f524ca17a200dc07505aa00e403f88f511d223fc00d407f810600e400f8021042e041c16a833123521a3c37a807f1dca49944f7407f809215bc04180850bd2011c010804506620bdc1a591a9057601d412880490d46185416a801b003b0d8c3cd96128037011c010804506620bdc1a591a90d2a1a3c15d807500921a8c30a801d0036) (ReplayFast.packedGroup 6 0x20164028bb706c62caa402c36506d22bd23fdc80506c61fea402ca130ffb0d9451147fb86d229123fccfad061e3afa3f8cf451cde06346d647ef8fd2294c53a852714d51fa64c0852b0a5229223f3c02f006a0962163c033006a0b1a3e7c1bf2c7203423e5c091011a14123d1c2bd1691185e1b18a94888f185c22396168edb2ab43b687a315b91e960e881d518591e8e55f86a50f070d5c25b4781858608023bbc1dd03b61ddc61684ff0aaa19ba3bbc1dd03b6277c6168475276d03560f6860a81a70354069802d0112085a3b6c76d15b64ae41b78a088edb2ab400c8abe8a97152c41d87048c3751ec89445f98d9a52322cbc5ab25a912b635e88010fea4b342c784ad0dbd15de100832d0f0913ce19186bf0dc512f6121824905f9129e1b18436894b0afc68743ff87fe0e7c1da400f84ba036c1158271054e003c3bb446785f20b0c10b433f829613c48cd8082862b039c37186df0fd245ca175c5670d5e1a5a16bc165287109a636785cb049b1abc37a40c1818207540e241fd8b2e430a0ebc1d503a2024a061c2a12a1501ae000806b116502de43686ad016d01ae1a5806b1142030c46086cd2cd2218a061c0c30f45074e308910f127d030e01d803d0bea094438288971072210c85e907f0eae2304889833f034901ae0208425007e01ac12585f9049e093449a88cd217a253c3608503215a14ac49d89210c3e4a02035c619007600fc0358704816f11f4a9a406ba9be09a2034c1d303ae024a033c825220a4402032c0f505710006175857711660004032806703b25a7c4ee88610d5e01ac2ef8069137a13dc36886f70abe0ce44f740698d5e01ac2d4969f00d22684b4f81d9016e25c422e855e816f1a94020803d104a1ffc3e584a70a36156a034c5a9008200f426d8069134225c4352847d104a572c252406bad3e159436491af137a268405b82c1129d019e033806b112102de23e86a5008200f439b87830f9202dc90384a480d722cc0208425109242f436688850d5e1bcc37a84db09fe13dc198928b07b201ac43e803d0186255c46a83bb041a3932061c6c70aca010401e86a508fa12943e4873701860af447e40c3807a0eec73d406780ca22140338890816f00fc01e831d0662246435382d680d321842ef85a90c46010401e84db09ee211c23389a1137a1a9423e84a50d8e1f3c8a9858f076e479c47980c3295d019e2ee86af11660104212884900ce0f6436688490d5e16a43088069016e21f41dd8872816f010421282ef007e010401e8e410afa39ca035c10d29fd01a695c83610d9a42f495786f7063a0df42ad851b00d601a4435406b807a232446686a7057a0d449734069857a4552033c6cd109201aa032c0650d9a5a7c03380690bb22222035c4f72afa203cb4240678d9a019c034d13113a5019eb4f88890c3618e49d5406593ba218403489ec80030bac4598577000201940338041084a00f429291eb12ae1a3443981d90ab60bbc2918e8480d31abc2ec96270bb626d42808ccc80cf187c2928ae929ca20dc22e852518b501964af86c10aca010401e806509b613dc4c289ab0d4a11f425287c90e6e0b0449d4065910a261435281d90ab6157c49d851b08ca0d9465e89d280030bac2bb88b30082109401e842b0002019429689ab110a13dc36892c50eda55744a490e3026a504c49d83651cd90196033862b0d8201ac42689850d821a94032806880d71c5c1b2893a80d318ac360803f007a1e1c400858f0b521bec18e83311152242a033c3b7077626ac27b876c80cb010401e84db09ee26ac23e90f125761292000c8b305d607f41dd862b0d82440442791530b1e16a442687d70a5a56bc3d286af0aee00ec01e842d0002019403388570c3e48c497c90a31b6e39ec20788bf20b2193c7ef89d511a9019e3eb847d062a5482032c53100ca019c03580690b8e239c3db87ef0eb21f8425e83171112073c0ec836b1e8d000617588b3077618ac3609101109e454c2c785a9085615dc000806500d601a401d864d1b0e186c8d685c7106e20146db873b27ce02dc70a44bf8fce1e0218ac315097d12f6033806b097e12f423e84f2885b0da44a141fd8f4a216c31586c1085a140427f87f11366176402287fb0cde241c0fe88268fe31e94216897709b6010401e87f1109a1f34291807e885b1e9431586c10ff20cc437d85a90bb226cc30887f1109e454c405858f0ca210b4a99892d049e22b23fcc7a50c561b0448387fb0ff226ca3fdc6a70bb2186c45691ad0c320d6496388da8ff31e9448387f110961c9441747f1a25224b23d2c4f710ce13dc36892c50d5e1bdc37985dd06720cdc04989d10082109401d803d0abe03dc6b0810d24350bae17594e5136d0bae020803d13321a94175896d0f4a27cc880884d0f9a21723d2d1eb0d1a59a444642eb8aee275c22e861f095614948e9883705d51db6368939e8aef1db4020803d0c2a1a8c2bb87f90fa21fec3d287f109b634f425247f18c2a1a8c2bb87f90fa214943f887fd008200f442a846b0ac20764a72887d10bb148c25348558ade22e442a8877290a47aa42ac8b310aa536c42e48b988de15840ee81db13be00a41da922c91530af416b487786720cdc4e889ef0ac11e963d286150aee1fc429287fd1166235443b94db132521de23794e512ee22a42b0906510ed22a623788570a02)) (q (ReplayFast.packedGroup 6 0x3a243278e7e9c57041c17486f49c5341a47f4864f20ed1ac63588fec9c4b19342b485672c2233e2711c0ef00e9385672b864f1d11369613490c291b7236c7ad48d59c123caa16cc86111aa381216ac2d905aa36947e74e099cae05e47754e05a1923caa700cdf7103937f60c8819702fe38aa6fcc2e1249537de93a9354999b00ac6664def88420ff46f74df1836e5002524ca471492422c51a4417a99e105a6f7c421005e4a0a6f6c57f084534b60c78ef6999b33340df4935a18624d417e4c6598ca34b26d4c601083d1e063c082fa9ab7356c7a047818f020bda14ec609053936961398f949b2f278c17d4d938d3648da688c04f1a21357e0488d5e9b0b0b0c17e4d818116021c2844d69880a17b46afc08d0a11323672d818d1b2d29de6c9818d1ca52826afa84228b7316d42dc8a7693e705ac19d481d903a27cc5048d691c5131966af8da9031a39a24b0cc3f0c2225843824c63a3b2319c6468c6302f23192671cce319b2062c65c42d985b20b526bec15321c935d67218f15031a36126adcf250c9e3ce26aacd5b1aea35f46aa819f1c71356e6c08193031e065c6ad4d819b4a06440ca8d569afb0674a8a8d7c9aeb35d4a8a8e329a5b3d0471e81991b012b766968adc9bcf057c9b14de587ee0f626efc0ff2835376ea1581c48fe7183c34e87f32735375e312968e9b433aac7f783171f351e9e731901d204e3adc8128dfd1b420f943d34a3186a227fa1a6ca3114860d345064dd582be50aa6bdc611274235e635391089ab300f4020803b1ab107fe0ff93231af534c66988d789a23014c6884add95ba388c0a48e3095d3088410e8ae89b9b0f5c5cd4d0b9a16051c0a98ea70c9e3aba698c0e51a6135e669880e901c235e253ccdcd14f216cc53b47f99baa1fe47fb4dd59baa3ab41848ea09bab0c2c18b8f9c9b9f0c2c18b8f1a9b9b16dc9384d0b828e054c75640eb8ad6471204ec0eb013a342c98c406d896a0414036404d809e01326e5c1eb006d35ce0278d729a5303946944dc786123a3a68fcd1f1a5136d607380d91bed34b60a68d2c8f5b0f843d64da7845608c47894d1f81d2347a6c7c1ff006a078ca2b4d899b123f5c1ef8fdc9b130fac1f28fd49af715b434b4d7380a6014474f404d80a201346e54d5380b208e404947218d1a1c8244bc53d0a8a3f9242ac855112d33be11a8cee99e3253c6784d4f8c86275261fcc3f0ebd2b760a7814d028a3a4256dcadd15b5341e683869691e701544794d4980b2024a6a3cd4720da0f9482c4d4787de0f848314d3981ae038c6f64d35847e091417b4d319a62037c0738d929a6335cc0718f269a4b34946eb80d71ae534be6978d3101c603746a34d319af2035c6ed4d2f81be039c06c8d4e83f307e417e4d2d82a6051c7124d2b80aa03ac0494d29a6164c1c6f64c3f8b6630fa693c23f048a0bf2692c0df01b23522691c4050a150b36308869b0599348616182c513c62a3c1d146438c86552a68fc0db1bb5346602d83f30125345612f876c9a2301346e64d0f81b603846a34d0ba91a034267dc15d285533d6020832b0f261e5c3d494a90e6533be1f893ee999b057c09e4cbd8d5e428a655d1ad056615fa653c15f0a151ec602087b0994b05a4a1c4c5b8862501c3a188e4981f06dc9534be99af6061c76e42e5820e0b9434b4ae995d22fa411982251f3d2fa65748f9104523f12574c227046a08c47cb4add845208d478d4adb9e3e089c7994abf8162187ca054ab7846a5562556cbc7080a4932536c281145b08e410b481d93e6064c40e4a098306061c6aa49f39db633d2449c439112524864908f0c86332fa45c48319160927be1f0842f11251e9e21c87a693db387c219842f1c2925e64bc897384c225ca452c8a51b29277e3c78a3e93bb25b451f49d78d36138cb5049d3826a241a2fbc5f70e6d274634786890dea17742ef8092937b0cc41c649b3874600da4d5cf63033e360a4d0cf63030a38fa4ccc4f70abd264e1aa824f0c32456c1a045818d5e16024c2c16701f61242338c24f0ce126064f2907f05820d9487a4977820e56624b8c619181d25b6952911892cf015465247a781ae224a1dfc3950f4e1eac99883be92bf07940ff4957820a0fb455b94b7067d253e0a8815502ae38c23e2c4b30f8a52d24a4c57d1ea9251e0b485048f170afc090878b12c5250e018802b04b124ee26e893f0a524252410c50113aa592a407cacb299630ea3eac5650d8e137423e83bb10421f5487846178c2e203a49ac1eb043524b65168a3b140e4df453642c79d160b1c1eb49219e0a14f47704827904e3a52485c5451e09203e4078ab4920f07440b648f381de024a473ce3f1c5e05ec6b048db9e0a23560bc8e7e91933cd48038545200523062be9388917b03b4077839091734eec0e381c101da024a459c059047a024a456ce8702f23d9a454c6250d8a195487d90f8840f081c9c483370df522862ff805500b6113244bd34920d522460c38dc0911b0cc49c182f705de4aa2444c365168922166d38e67031a3cfa131c26310ef15c43b64873832635c2435c08b01220ae2433c4b1067d218e9df82611fd521867758f050c9e3c3a42ec08b11ea146242dc36517d9099e5b08ac504ce2e8241dc6d11075215e70b88cb1b71215629e853b20cd20eeabf86f2904f14f4766480f86d22a2230bc3650c2d) (q (ReplayFast.packedGroup 6 0x45c403429d8c0a0a727a0c1610b61120631d84809e7f1a341774c5180aa3142024c4010091080e3538202801300fc0044cc182ca437a34fc69f19813ce635392e6976b041c5da4f339c8a097c6ae4f279b82097c7c64d299a5240f2792c4fd2d093c8e7ab93fd1e9d3c7e38286a52b713c6e35785df0de9121ea86897b090e136278ac0fb08f1240e0dc83908e83114421988051c150a9e3af89032bc102ee06d80bb0e820a9a789d0091da60c3c7df4f11836e0e42787cfd31d520c2c7e34ebf8b3209d2753c0f12be93a8630284489d3f0fdc1ea4e9789920712721c81b0e9a1d4439c873f2b060a844654e29a0aa390c7ec4e0fa6ca07a4a2b4e0d962e57645784de79c1e0f947064dcb9fc610bc7ef4da7a0123b4c18590449ae341ac99a8fea9ad33b54805830b208d34b656b82a116552d0e6d38f11045a3c8a4b4c96916860d8c5e54b4392d22ce2591c56b0ad218145a14ad19eca3ca43278f5894ef3f2c818864f20492926a538d548f5b1054b21479380b6503c1e68dca8c1f4dcc32a45ff8c1e184c3b645b996460a84568429b805a02c20f0c0f1245d00a6ae38f631b7e05ec78540018c9a00a43c98029000205940f08d8128890786014800102ca52ec32692651ad238e40f08e05284209ee0bd886083c300a400081650c9a49946b494bb19f2135c2a894d129820bba014d20b0c0a1b34177800080430cc41c94001a4ca00040149425251a00840dd8a908053000494681e1000200a4000815f00ae2f7409e8031013b00ac2f3402986de480c9468dd52b6d00062ff8a7703c20274a5381e10bfe1074326809d04f64ae41bb86db0f5a4fc49328413267e3794688841901ea00a4524853100020dec56e82b90442091c65e829b0b72379c46d4a4983c217fc20e864d013a09ec07a89ed8f960ae214dcf691c7a34b4717427ba40609ec9ee409d8536027453b475d9c3e1d7214dc1e1013a00a414d90810052268204ec84903c21b3404e92651bca482c30292b906c200a43d685ff0a36104c4f68d711c0a38c40c78e1f149135c63758d31a64a201a4f6d2b924ca21240f086cd013a00a42ff851b1bca0d843d682d90de20e4c1a589ed149128960578a0993c60d7a4f6c9ed11b517fe0f087ad0a2a027c214d47902ed00a6014837f25721eb4214837f0e3a1a3475f402983c2517c326802924ca35a4a1187ad085215445044029a41617fc32681e1109235c407981690f5a077c2a884ff083e00a405896bb005e177ca86402982d2078407987ad03be19344248d712416154495c86cd06fa17fc20f92650db600046f2920527e2344427f85311c621bd46a38a251a721abc69883b5044200a270fc9ed272a387a3d6c1e10f5a0dbc99e942527ce07126f3c9ed2a0a039c06e8ddc9b17362c74f8e3e9b17064474b4d75a572135a3d6d69f0f5935c620085552689357e06e89ee9a73351c70b90591d9a41ac7f180db112534c64f69505191b03740748df285370a6c07b855c941338c4714818510c1078650481e114ef149426b4a0983c23a3c0b494231d4e14224c3c02f07691eb60ec84d68f2748146af8d8105711d7652893871499038e07080e31fc515f60708d3888e3079c7a144279d4238121cfc4931ae238ba0f0c4710662482c238810703c21b3442492650c9a0bdc37a8243080a17a42be842683c31b34905860508e22124326842706620e7c17e869523d6499442490bd25720d846f2847105921b349058605020e379c1a5864d1412109c198836f06ee0e7c17e82c3043e07dcafa96050a361a5428c816f0eba0b140bb80950dea0ff43e585e90ade2b740f08e688ebb34c456e8a491cd21eb42288a3b2b36295a1cfc977073e09320f0c6db14ee35d4646898706561e4c39c875d27ee07846c547ad9dee1eb46c8c18d1b220c3c6ce47ad9c8e393c3d68e7a9def359c0c68e2688e3212423892b906f61934905842707fa17fc85e86cd1dee1bb420594e92a32093435794970b053bde238864d241642f499d85251a4b1f2c0fb82b888e31934424920b084e0ff4504835f072605ac28292b906de34942388525267534961fe816b0a0a0cdca0f941b02ee4ee2126d50d264e0932213c5ff084e108c2a78ee49a1f343c6924ee583ee57d2504c5ff1dca07dc6528a089dcb15442aa933a9dbb064c0c78d609db70d7c1c94ec587d60f948254ebf8aa2144275bcf0b1d0a06046df4a7794ee3c9a568c76d0b562b42757c0d50d2d3ab67668fb9061e400a755c95f0c153a9e1fe84209d4b370c7b48e89831a3a22750ce39031a38c274fc1971cd53a5e0ce8f429aa3036406f8d5096472c942d58b229d1f545caba4e8b831a365273cd4a7072139ce7ad8e6d9b72063473f4e699e6a397674a830f1e4100a601488469c87193c82649a19cba2684742817f1c5d38560bc818f1df128960a2814f1d6127f64fe835514490b66702886105b205e470a4d0f81ca343a6fec9a11bfa390a72ec9a102f2064478549a193423b82473c8e71cba4742733c181030636aa72ec8e702f235c60c68d709cb7051c0a98eb09cb33b5c754864f1d9934a63279048884f17fc2134d1f9a52347a729cfb11f420c2c7524e4d9d823a941848eb09c970db415c4e43a05e05f47854e4181ea01d271ec17d02f239a271ccd951b86193c6dc4e3380fa01e42854e319cae) (ReplayFast.packedGroup 6 0x12f41af40d5a13a09b41388de8802739fc42b8cb11d99001684b8013000a05a4a6190870da21bac66086f1080a0d2c25583790e3a083c9b8932501aa16c4a9b802d2d0a2424a2182931e1e0f3c729826d0c2e288cb1b8a1281ab1b4424293250f364dc41bc871d0c9a12ac0d481d502ea136445989d1012625ec14980d51ad23ab4729874121020d2c9ab84491e1e0f3c1368617161658dc577441d86163f4a06ac41101aa4cca1e7ce711c163b047218dae81ff39c46d781811df902164528e568027004c8438f8b010902f66909608810b421c002801329861934202808d0bda1b5c0af95270c3e02142428a8309b2583c2ca84230af655e2042c013000a1014843864d298602342f6952702be1b5c876817302ea2a3c44f835e8027021400980050de23c448434013a12e004c00280850dd613f4202864d0f12071407f841d08321b44b35836b21da4dc43cd80bd0b12130404985e9079e2892260c0890bae192cb2140ffa10e1e2484b80130826106404f80050dd61b4446b844500b6130450486968027001404290871206508425580ff0025240e378890281ff425c07f80050de2421ca1080850dd63bdc20584110da20e441b590ed02e605d49b880d51d7e25fa06ac43f01aa0322243c18d1b3903fe00286f1010a421ca1084ab090e001420284fd0de2421ca10878901fe22cc77b897f9b223984488c30f1c9d1e2600290870de2240c04244879e5638fc6c18e950722390c0dc8ddc84f73d3c62d8f56817b090c6fc4085800a1bac3688405212e193404280bd08221e242f484872a6e52642ca827a890f02f484b8413090d1e2684b86d1000a1bac05e84110c9a4ccc8439537293210fc13dd32f0f1102f600286eb09fa1b44202827b017a421a243c6d11982239a13dc0050dd63c9400286d10dd609ec698908684f71b4400286eb1982175c042840504f6239ca9b8487005e4d5c224839e84f71b4400286eb1982239c0519536817b54dc04f80bc810b1b4400286eb010a177c20284fd2d7602bca9b9086810b00143758f25000a1bac20285cb010a09ec36888e72a6e00bc1cfc3d521d909ee3688cc0817b54dc0518dde810b00142ef84fd010a11844ca8788810b00142ef90870dd613f4368840517724c9407f80bd02ed004e7958e3f1b063a547218ddc800b004c84b827b0802326420984ab289214340af840b12220e7c4bf80850c9a100420994491a1e583c20588d70822143403c842b193212ac35a8005090a2f0c262843f1d5d25fe95f835e873f004c13d8911212e1004205850d02be05aca248c99082612ac481839e810b021474a439f873e02146b14911a12e09ec3268401002614340af808d2c1e512464c84130ec7102c20892d70ec64afc2c295470d0643b421f8eaa8ec729e4752427b802609ec3b194170986420428c47638ec609ec64884270f5306a4843476384f6004c648941717de109a397d05920c6193c7ef427b84f6004c3974743a6be42040e3472fa82e15f6840908684f7004c39790971c723964255827b28920fdc1fe9087284206ac718857d1c3e206c69c87430ea2193c39f94311be509ee13d8e388e5f38e4a0b8bef04f709eca10842680271b4400983830dea0f06083835e87570e0c37a420f89fa03b40ef811f8356421a009c4fd0da213ec84b84ab0026131c1078e2b1c0a104c20583ab1a1e3d2418d8e3f1ed23cac7b38f571e9e377411984390782047c79143ab9c0a259c110864d1d4e10ac18d8d831c7e3cac7ab8f4f1e46038408f83aa8783014c39780730f521eec1e043ab80a625fa002c743000a36547ef8fd9075637ca3a1cdc320c641541d58e20800b35647628233077e00140a68d611cea37241d5c8e5012e1d0c05c400585ea1cc4002872d0e7a1ecc05c88e51c21083e84b820f0826004c3688e2b07560e7a39ccdb1031a39d21e0c39526620f021dfce7b031a36da1d5c3ab12220b6c1af43ab958e0e42107c013098e425c3688e2b09fa13ec2558d471c62053401e8d71084e1064714820f1fc6372c7f68fdf01ce14f41df952c841f35c4072820f20da418c29e842f18a9083e6a382330c9e41640298cad26be387a009d0970da238ac25580131c0a3a54209840b010b0c6c0278d831c7e3da47958f4f028a206c11980e12425004e042909708261b447158f73002602b67458e56802710442058cbd0da238ac255841300263a246e1401381ca051c0278413081635641198f8f1ac239d41f587350e5e1cb43b187390f521d2c098800d0026005405693f707560a8472385ab1eaa083c7274f8f828e013c40d818d0ea2514c6d84f739c563bda042c6d11c5638c401e8e59028e013c255881b0ea21d2c7c78fe31fda039c1f7872d010a08a411a8f731f323f1c17393ce9f1f396425590970da238ac718881b0ea200f40a380e5084e39640278f9120da106420e8cbd20aa5144118822b201a3e3c17393b09f2308cc39983eb083238a2715ce2b25e509ee13d8e049467467c22245978bfe1c144208839234e202c2cb89812cba28fc2d58a3c8b2f2a0453d8a330b2e283a7c6c2a115693e2ea0b90809f0b03cc5f74f758ebe029c52b4f6f8d3643fa00fc377003d046e0d9811a99e3053467847a385821e8a3fec3630ff901ae36d806a8187184c06146e58a4a1b927b5c6112ced3d460a293589e9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1014200866c86cf18743e9401386be0cc400986930d0a1b448439421063f0bf448286f480270c7c00984fd09f60d9c1e0888313690f061b3831f000a29c21b3c31f002613f427d8005078230345d98523181a1e6c1bb92b913aa31345938ad3210e0d9c0b7959a90b7015402d84448b134d5c3324341acce0d0412789fa863f0c7c0098377274d0c7e18f801309fa13ec2c4885b136a0acc493886512e221a242dc589063e004c27e84fb056e0ad444a485985860964b2d4589863e004c27e84fb07830e141bb946d13690c7e009831f09fa13ec00288590b120f0242cc88b13a916261a5800500260c7c1c283770f3614743528859262620e483f85890b4b29041b38a1e8b1313ec42d91130b121bb4936936a863f004c27e84fb000a0c7c1e0cc23173a265c4ea8b1312e22b0218fc0130f3613f436884fb000a0d2c1c2837713aa0f0437695b5098e14743528859262620e483f885b0c2e0c7c8a2936b0b4a23cc0e18e1f02de2e3c8548b06863f0c7c610485ba08e3d1c29e903c90b32f2459b8ae504a2186416094f687830ddc1c283c128da13f436884fb0b2e162451948578a424a72413c6a716b1203630a8f388ffb18748eb47d3a6ae19aa3a0c33301250e7e1e584808027004cb3591fd0da213ec84393a724ca546c563839e8caf09c465945b18a464b7c4ac876c8027004c2d884fd0da213ec30e91cb0e820d7c08383310dea178c2ec86572b9211cc4b38c2d11660a4c4c1899113160d8429087d28caf1b442d880130e820d7c08383310dea16a430e91cb09fa13ec1a586570cd618843fe880d1c1a2a2a3feca3f12da2bc23a0c5b10c3a13f436884fb06961a941af810706621bd42f185d90a461d0431e95c908e6259c61688b305260a5c49383610496215c41347418a4616c4368835f020e0cc437a85d90b521a9430e91cb002613f427d834b0cae19ac3108741100a1ff442b82d32c1a209a42bc2bb26e1209e16987892c251ff651f8aab15ea4b4c96f47418a461a942fe84db262620e4421907f0e524ecc1b08617072207242a4852b121a249c3d28a348caf178c2398657185a506c0138259291d004e1a584fd0b621b4462c835f020e0cc437a85d90b9e16a430e8013134a307c60c8c2d12b211cc42095c922a6479c58b40138b6213f43688c5906be041c19886f50bc613ec009874108e622523a0c34b09fa16c41af8c590e82004c30e95c914461a941b187fd141d1d06368810706621d0437a40138da2041c19886f50bb21d04009879b1859004e30e847303aa57241c883612732566c56b801315291ff616082d280271a9400992010f1318543b647418c3a173c2d48955156a28fc61692df08e62104ae4915323ce2bfa35ac2bd116116c62d880050696136c1af8741039251f435a875d1582303430c937b0ec7260441c46b58d6a2e723a0c33107220d843a0875d158229744b896568ebb1a9425b4741973a2ecc989883920fe30843f646b597664c4c4218729184215222d8c005184631641a58bc927322b94127924324290a762ec949f1859004e28e959a800b0014009864d07020e141bb8761053a159c2b4864d19d257446998c3f0a7a350a14ec64d0ec2100434586910a1a057c2d88c6b0539121e2438e60837b4d7c0de45ed90b62e222cbc0551c450f3e29a8e6c80eb0c2c7304013800a004c03a83cf0b2e0e041bb88bd210e529405182ad0c9209f4221861f098a2f1ca9b84fd0d69165e0098075212e555428d8449088a1884262800507020a7c32685970b610f3e009800506ee0e141c080750c9a28cca369127117a0f3c2d8c86b2c0614321e7c4fb0da213f41e74013800a0ddc03a8013274e17b427d80050e8200141c0838506ee421ca5381b5284216c22f6c005002617b43a0d143210d17b6002807507020e141bb8013274e22f402a9087294e06d4a10958713aa13f42d8c2a71ce614d42a1cf351e8e0c2c74a45358a7a3a1c0c68dc0855f51c41578f5b0a6e41aa157c5350a863d9a009c075002613ec1fe840507ee01f40028377070a193426d9087294e108428d848510a6108c30f886b0d6a4e443ae8e9702ea28249b84013800a0ddc1c2838100ea0d2c25593a70b62071484390972842529c28d82af04d6004c2f684fd0f3627522f6cf7508a2294c5238a510c221894352946b0d72209c29e924f06163cd2157c005070a0ddc9d381c5069617b45298a15055e34122f6c00506ee4e9c03a864d1c3e1314b0188cf07020a7c286859786960d7c08386f50b5218442cb45b1800a0ddc1c0829f00ae130c264815f098e2754843850d231e425c28d9087274e233c02b834b02ea0d7c08386f50d2e16a44f195b30bfe165e32988170e4a34122c4c6d109fa0122260c6112912341203ac4c1000a421c2008377070a01d4046816509fa425ca53864d0dda2a0c2f6876301fa15ee0e280cb057101d684b84010a1a193400284010a3613041bb838101fa354c376911123fa0e14227834b0da243b402d8441233e2f1c03a8f1b020e165a260c00502be100407e850d02be015c26483cf878201d21d5c6250c462a02107c7fd06d2284a002d097000a1a2c1078cf908020f3c2098cdd0ace15a4342851b0696136c6a28c7b098225841d58ce88983063465443cf9c563262107c64d000a2164202966f1386024c34990872842) (ReplayFast.packedGroup 6 0xb6459986f481831cbca368beb01821bac37384050de20e3414382b30cc6173c32f8659136a057c1d495b516460d7c42c8c74850f030439786f117d6091c20286e70dd61d841a7808702be0a1c2bd86ec850f1cbc0af8165010e091c2bd872f038239e40e2838d0696091cada90b5050e0a040b784050c16187c95a94770a365a1c6e482bb12120d1c20bcba31c1a2eda1a7c0c10e5e2fac20286e70dd6165c132cddb03850306132913704ca2fac39780c102be56fcb0140c184ca2fac397946d018207040e1813d27aa03bc06580c7022621ac04980b11a4e0d7c40e40c184ca2fac3978dd52b7e03044f6426597d61cbc1a7826502d637b407784170566554cac344178e5e2fac1a7826502d6377c3978beb069e09941988ded0dd21bbc077968301462a7c397946d129629da1a7d46d080203f437682b3069e26d2132c72f04ca07040af8d2284cb1cbc1c6834b1c222fac6ea81c501de56d48408281055a0acc14390b507520a7ca36817306be041c37a868f0d6e1b3c21088f302ca0bf40f885111baa146c20b954704c910861af81070dea1b3c6f286b70d1e0d2c7088dd507fa26cc0f781fb03e2099428d842084cb35a46e485ff1bae341442088390ed6202c83f86531a6e1c4456b8e2304ca1a941278b9697d71cbc5f583311bff0d7c1c74ded838633ec0e24ddf8382348e09e81150a312fae397839097733754ac34a779bda05bcaa394670a365a1c15d85ff068e2e8c5db8baf172e2e2431286c30a5a1aa49d643479a0a20e44f28343068e093c56b472f8e5e135a470c94b0a311cbe39786f102d207541be8387066e2f1c95c8a77078219b43c784a112ce117c4704a7782d207543978337178e0cc41c383830dde1bc4374894720ca276c2008a9f1b9229dc7128e3116c64d8c72c8b4d896a408a599c6cf12bb30ac6268b2717d610b49b5472f8e5e135a42dd02514ee40846ef8dfe8e5f1cbc0d68947080a384a397cdcb0e5d1d9e3028b3308991cbe0b481d50e5e448c3b3885b1a4610142f18bb890b718ec42d927d0cdd1d9e26b872f03aa2d340d58bdd1c321e9402d89a9139e257449c83650a5a1d9a70cc1690cda32ac1c282b515562f1c3c7821d100a35d67f78eb3061e3e8a5a6c72f03aa05a49dd8c2d1c251cbe6ba89c509ae1cbc708885b03aa14640d587cb17791cbe26b8e1917ba1cbc0b4931b169a32c454f90151fe60c2c75d4cb1820e0bec652c68f0de92d364a383f720ca329470c816926364c540b7872f039205cc0ba8aab1c2226cc01a8d9720322b5c658921510861d5c0d08b6302422d342968b729c5314b45c4849d16092d8e5b18bfe9c4712dc5d18e0d8a5a2e2204ed363027a15b404e4ded989a30ac5f58bb3181a5aac880472f870a38640d58bdd0e5e251c3e58ca507ee06ac5ee945f26ae55446f68e0c8e5f4cdc1fb8e1f17b62fac72c8d71096a1cba470c05905262382710cc4d185614b45f54e1989ae384e28c8e118d0e1a3437a4c1398263f22706c21d100a37e67608ffb061e3ec26f3c57f226534de69b8c489bbf10c45f54dcb8802251a6b7cd6f22cd37266268c2b181a2ca45d94d299a523f4a4e2c405128d23864e289a9139e257421688e09b632f342738be29ac73d7c6b18f089b3f354406b8ddc9b330fe49fa88b29aaf00f401d8d569b232f5c2718bcc9b1b023c04384789a2b2e7c2718b9492c32584510485590aa3452485c90b1dc1215642a8d649a2b21547af4c1398263de468a8d9e83cb0794a6949fd9dc214ec786435986b227f26a6c0e101b635326c4cfcb1bfe09bc7d44d6f8c06181c3344d659ece14e47ad4d6382f636f2518c63b05660adc917844886b30d645184d5da15e0bea69cc355140d22f662c852311792d8e0908b629a631fa453a4aab86ba0d5c5554ad795ae0d945554d218baa1b3c1e3924c99df06547a14cdd82aa3b42660c97b008e20da54fca9f06b2465a54fcb4106aa2a7a658cb97157a093ca398b9716b232c435382bf0e5532c65cb835116b11eb607b87ac88d341bc76984b320bd118e231846921b5257e9e7895f29991186230845b094126ae4d58193032e36fa635cd8b1ec6063c7424c55a23a2b8a2d2c5a5150930fe6cc8d65061e36325e1cff11f4e0c3c75c4b5b85422c5a586cbad160f301c00c8c3c83eb29540fa8a689517055c67748a59b1209bc4524a7994f2139c26e8b1e94f32c542718b0c944b1a9435186a716b507b691a825903da0be2504c0b1081e00b495e49fba5521a3c84f49d187f60fd41d147898c321e224c9c35d152d0a5e14b83728dc31a6c96c469d8d3a1b82241c483180e262e27184dd18491d064c5945a8a8315044e84473a1221c944c94335866a1d02236c47308da024a4e8cf6320de14ec83a49c384661cca4c5d3971ebe14fc7ad4541931615024c8c4dd1c3115067b3854120e10a762f0829c931714cc29b8f5e93071d7c05395e1117b51cc45e8b9692ff2a1c522801914c107e619681f8817b041c24280bc92db536400c8c2292c3285c00c8a12921b2ddcae849099d0e37040c68f6683f30b0c0fc49059e1a37040c08e8692073134a6c8bb2919f233c71d8d7f03023b7a467c8cf1c5a05ec6ae48cf831a05e46b748bd893a2c3a24ac0f1092922966f383eb07be384a44fc63d2aed220e30c824f0e551f4e0b295808783)) (q (ReplayFast.packedGroup 6 0x1b0c57a8b970d4a148c5558703107241fc402958c87530ea4617835706320b0436595e11822316423e908b11fe2014621863d056650ba1d4c01b07520d8435885b90be20a9c1b585768d630d5c00d82a725661ac21d4c31900360ea439782a710264acc1534813856618f419886fb072217842f1927b03a206bc0d588b88e5f0d5c35845f5a3ca1c0430c876c8be3190c1ab872f0bea17c487594728e5f453c92782bf0c562dba1d4c35700361b1440283a9130615de1ab92b30aee2c9431595d9151915de1ab849d2d6651ca1d4c2c1262e453c3538aea8633006c18c83a9176e0d5c3978c4906d615dc62642cd8b660b322bbc57716551cbe1b58c4d0c222edc1ab8361165653745b9801d18861cbc3af875b8d36586c88443a986320d841d48bb317461894361871110961c943ad96070d4a2e5a3e7c9030ebd0ea61ab831906d60ea23d3c6110d36189488493ad108220fc8a987f50b66204c25786de86330c64153476181660a4a3adc523172d1cbe08386cf24cd197e35395a486332aac18c865f185e2edc62486cb0582159460886b58d4a11f4961465f8632197c5d9936b0c565764569465f8632197c35a85a90ec21a945cb83190cbe1d84312872e8d6b0c6432f86b5020e189430886c50eb62e5c51f86a50ec24eb42d58e23175e4be4b3e475b8c4a12dc397c6a52bb22af235ac643221220fc3588ba3172e2d0451f82bd2a411ac632184b68cbf0ea45db8c4d165631242bbcd2d12450ea636283a9176615dc59345e9ac9e17a44ca94648c871a94413431986321cbc1988a9f0c8631345d98b710d4e12da321c331153e0c743218b731af220fc3c386b51821190e19880470c4a1b143088331153e0cdc19c86cf0c86006c3ad8761249e4eb43d385a91c461a1c92680cb1a42257c8a8872306be2b5c6f693ff13aa197c4b986b08f4f49643b0472f9556006c39787a7189a2ecc62086a3096d1e9e18c801b0e5e1f3c3d38c2f176e304462c8c4308fa1b2c16088fe8f9f1a943518c088f4f189436286110d9e190c8848761275a21042d48e23101649349bc8435079a2c6c28c47618c4a1b143089109275a388c420880b21dd1d6e35386a316d90c6655583190753201445e83a88e5f1b3c357938488371eb49aa841b0c3a107a00dc01b09ad124e24991d48e2f0dacadf47099e8e40640bf8191032a3bf47388daf281a39e2375c6cb28c51b9e2ec82008d334fac66c467b9cd63d0c0bc8ef88cbf309c6048b29175d16e636186c118510a6687382988af74454795457785824c5a210c68f26c5105e1ab86110e110d9e0a381ce868b36ac677902e80375a7c00d42c399ca328c0c68c76850f3d4c73b818d1b6508a64568f0c81831a4447040a59b1631ac817401b8e5e03041b58287014a0dec1bb82b7262a08a4161881d05ae059497981270036361c44680310aed0b0e9af8ccd235508a65559421056e42046f8828502de0ddc1bd83611aaa221428d91fb0b76379420b827f0452007c5128344845335cc6aa8add1aae193436d856f0bb2361c632840b1a5e1e9c1f79305045208d47cd40a5850e1cbc1e082c3262a07dc28284a102be059421081bf18c6146470885fd0bb21f3c1ff80a50cba0d9a210c5fd2c3d0b0e397828707824c540fb84a107260d2c060836b06c215ec16181f72102508498a817529d22fcc4f182fd03f654349f642c3820e50843e5931502de146c287817302ea252c2fe861d0b76379432f82c326025a1c33389f50d6e18842dc883920fe108433b8345176e105c38b465f82de2c6cad9820105fa0aec21088390b7316c44ac8c088af70a1c39783c1262a07dc2508eda868b0d1442585b9240215ec58c963d165516e630a94732116309a2bdcb052d4a2f9a210d07f13ca0d0c5d18bb72c7a2e22143c0c106d63494143434781ea5aea143c0c106d60d843978287080a1bc41c981f70a0a057c0b28347037e4d7c47343a99a0a20e483f94d5185e2edc8458c10868f0d2c0b783192102545c30882d90e0a19dc33d883920fe43e45959201176d0a1e060836b06c21cbc14383a9068e00849794347868e42bc84f4347953e20746fe851b1b920d1c2098d5b02f238f4728864f1cc50ea614380c106ea384a143d421018206e4143872f07520e4c0b5833703ee14145e39644875303041b5816f1be20d84397834b06ea38440fb87cb22a237241a381070dea42043678427043a3a3c7528e690822102c0568cbd0b710d1e6e483470c2219dc33d95890f450d1e45e8dc90c220b66382883920fe27941a18bb729aa2eca143cee5050e05ac7098ee5050e05940b5815f010e03041b583610e5e05bc0dc839306960b6408386f521021b3c213895c85b30d1c36786f50d320b646b88319981a148c6e442d99c42105c3088e051c6206445b192011c522caa143c0c10e5e0a1c37486ef06ea0cc418c92f3103a0b64b0f89c901390c66060828706ea0cc454f833719f606e43bc81f7178e216c7108e591c622d345b1428781820dac39782870632587c1c9835f020e1bd4367895d069f2184702817b1c710c6614380c106d61b6c39781b91a3e0e4c1a5835f0592041c37a86cf15d237944ae8e051a16073c3ac87950656387c18c434795ba347c5748de512ba34447188e05007a073c6a3875a850f03041b5872f158e4f541c9835f020e) (q (ReplayFast.packedGroup 6 0x28fc2b286c3170a197c352852308fa170cb039487107e2ceca90833106060c4c188964b1d623e8415693d512690dc600e801b06e2165c1ab81d90cfa15dc2968c1b06ca0eec2169657206d19f66f283db07b2246c4e8855e8b2f2f541b295ee86e307641ab86c3057a0dac38442bd86ca17ea00ec01b003a0af45d68b07057a2eb41ab89c11876301c2918417107227948e18b2106d60dc42cb42bd857a2ea421ac3570eba300a15ec6110c4a0af433e8bab12661a6c5ca85230b86581c1b0836910822bcc40584348cfb0af41ab875d0ced10d68f58aaf0d1a10d233bd4d918090af636786250c220af45ca89330d4a148c2e1960706c20da44208af3101610d455742bd86ca1b1415e401d803a006a321c5250dca4ee482f9075096a10e476981b51c3910de308862521f2493c425867713950af61ab898110720b04a6287050a3643e442590912a5d007621b82bd06d600745e48aff0d96190c083867d17961a6c5d0852308fa137cb038841107e1dac3e687f5093e20c49cd83a50b522efc2c381f1156a0d7413b467d820e15a43678331256609a437a8ba1177e16a4291847d2cf623fc0f882bb126d190e5a4835b1af220fc3c38643179657b45d046438f461b2c5d086430a4611f447f8bbe803b10dc15e867d06c257bc1ab836b003a3154612875b162d00761988269162e007460c467d857a10dc1b5867d0d6200645b08c230dc3123c58b46b197062ce42478ae28cfb0b04365835706d60d843218a250d62442441c89e50cfa1ad44104437857a0dac1b084372596209c1b58361086e4b2c361871110961c943708b9d25be2ac2370c6c306c20dac21b92cb0e22212c39281d90c22170c5c2852d10b219d4a3595b10dc121662b486cf06624acc13482ef17323a1c8f2819d24f1209e36183610e22212c3928827168a56f45ce482786c2170c4178b3c886f1b0c1608357086e0d5cb2a85fb86ae184487c849d0693212c39288d8857b0af41a486cb104e17ec5e48bcb0d362e8429184df2c0e20fc3e687f511de20c49cd83a50b524afc5df45fb904e17ec62a869b00320d5c1608611158a093c42c45fb86ae0b043658ae30c22309435286b50bf62166a9d872a904f1b2c0ec81bd0cea209c5c7852d220221343eb87f50a4a2e7429192ad20865402413c69b0c221894350852d220251ac425835d0e4a581c2918aa68d431a6c3658b850a46137cb03883f0f9a1fd4477883127360e942d492bf171519d65718b910c2244044258725173e0d0e35296be837b5364160835706ca260457194d5298a20e4425870521220d0c0b7818502fe062471a8d7727aa06f21a4c2bd06921e8c33a8b4917922f2c1ad86a70646442441f878711622e8233ac2bd06921e8c33a8c550d3600641ab81d90c224424420883f10161fd44068b610d42209c2d491eb0dca1a1c3469246901b00645ec467586ae1b2c5718b83105e20e44f28c250d6a17eca9d908286930d2433a910110961c9442c869b10b62a84406485b905e581c2918b3c90b326345a346758692204c33a434986ae0d2425b48278c4e309460c86bd0b6e1494aaf480d8d860d2433a91010c6214b442593ad0e4a18443818523173919d659d8b85171e2e44308852308fa048426f8f1e8b2f190c36781d90ad2165c329c5250ab5165e0ec87a30b2e1bbc2fac35f0719165e97984ff0a0207642fa859707220c7419b943d1a56259c213855d18ae4f1c5c0851b101917d69b181c4857b0af423e86750d9e07643298107137a0cc49599241069609a41c885010bea353c41c907f13ca20845d091011709208625b91c3162d194e23e86430ca60d6c1ab8b3c8ca711f433c86750ca62e645d08b850c2a18c429693ac8ca711f433a84b704cd0af60ec82bd0d9e041c4de8331256649041a5826907221bd428092c91a9e0a7c2d486530cbe1ebc2fa88411072202c83f953d22022f223d7c6a50d462e6232fcb85171e2e4c3d78aee8ca71b2c160865f10421ac43138653102e424439291c32b4e2c5a410c2c106ca127438484371625197e41086a50d462f4215ec6cb0c860af432f881586ba0d6c1ab8a968cbf1b2c32f88270f462e8440a8bbe904f289436586310a5a44049d690471a82212c30a861111125a4c5cc465f944a1b2c16084b70d62442432f883f25a22dea358cc230d62315a32fc6110cbe0d7c68d42bd944a204c4108b8516762e2c29182bd11fd208616084b717e22f6440ac52311fd204e1ad872f86ae2cea384c36513021c2441c8d048d63158c35a46438d9e1abc92a85cb2a0609a492082411b1d0dc60838331256649044104319aade20dc240401b863252f400d4305aa860c14256401b8632006c3af80a7172e30345ff83570d364424420915310161d7c35e80a728e63034b368c0b0c4616ccb23858f0ca22f3c1db844f1735006e1b8831900364aba2fcc8150ca10dc618c8a9f06e217e45cb437186e22d642fcc0a72d3e1d7a1b8c6430e5e0dc42fc915f0ebe029c6068c0b22121ac441f472f8e5e30ac5938c0d06c63422397c643221220fc1b7969f22be1d7c0538c0b0d631fd42d986a08d5b1a3c37b45f18d5a048464b88228b7340b475e84b1206515de2918b28886f148c85943a98a4610da18cc31907522edc5d18577172e148c55592cf107241fc880958f171115de1d48bb71746) (ReplayFast.packedGroup 6 0x11c61d86370b0230c410c8ace808f20bc41f87871082202c3b582bf180e258c56782c703e61a845904045a32a00740238521016e0f1c022861d04ce2b142ec8619235a129c58b4045857e1a9c29084dd08fa21b43c587cd0fa207c441f85f3008a25643638c52878f1b3c31b954b0b02099c1e385b0816f14845d0886d0f9a20fc9518ab4808f117c00e9195008e149c2908461057e02dca378bbb1082123c3df915310160dac21b40b78a624dac61185650d8e02da023c45f003a011c3538521177621b457287cd107e4ada023c46104ce011c247c52118462c5c30884a688c32f245dd8ba088bf02745c982bf232a007422f8bfb08c22fdc2b286c7016e2f62230c9750a421b3c31b858117e22ae410cc21912b1117e04e8b93003a117ca374437983e308c1dd862d166218442288209086e130421e829f0ec110de58b8635184610dcb2f445f907e1f344368bd8813b250404e431989c64e1a04ec09d0d6218ec30e845f23f6563c639831929de182c06392350b9255c4b458582861b5364554409d86be0274230830d0d020074298903309ae40b496e8533157614e4312902f098240a414f82a1082629e44b9836b279e564a186c01d0a62120c186446188c20074294835f091e40cc252c3571325123e1af801d0a520d6c8194461813a00744c5830c886f308c5ad8ac4861b14c426b919506be40b213bc1992055030e27184f2813b027430e845f227a200c24094ef018e159c35785db2a6217642c794111c1d027604e830d0d02030c54e8b672c6e2cfa061c35f0d020074290929d108220e43b5915310162794061967d224e0edc02d83f5089e118413b880f175109de1b586490c4a130414f9593071208240eb95ad0aee2b24b1b8a3e81871a9c1cb84b715522bcca7080c304ee19d45d2430d803a0274294835f20662a841ad861106190f1e924886c872f2b2c58e897117510c3649f884b0e4a14840e9937b13250b1ea708277018619d4618409d803a0d7c8ca82c7013a2eb45b58acf18760afc127852128de1a9c30c883f05a61cac3c3816f0a3211ec2468c07025622c418685f0858f117c21b4253936a0e2a04ec2532cfa0074298835f224e330409286490f5a46543d1809d279a0b1c929803529d21044a78826708fa129441f85b0858f449cb3e805b08c20f342eb969916350276b3e805b06d6032c28c94f3038e1a1c34681d10139094e8ca835f003a14c41638175279a094c24785af0bbe0f1c1cb8393235611c21e3c531066e0ce423081d70dc1094e2988641078e1b3caa58253210212842388397835a251c0eb934307150b1e00e8531232a0d7c09285190a2a1a1c34695390d92123c2d782c70bbe0ce423083970dc314148fa45df8d5e177a2ebc6cf0c82552c1e385110bae3552163c2c70bbf177491842c786be0b1c2ef881d26be104c22245df928e075c2ef86f88d931a3432083c72a96094c2508e010baf1a34343894703ae175c37c46b5895e12d475c43978d0e07544a38396891f25544f8891f091e23e22d7c53118b21ad42d7847d17421b845b045af8b5e1b2235ac7a3094a20fc35a46c997922e042538b368d6b16bc38244a5894a2d84a908b7e894b1f344368ba11832307c36384a48d67022c05846b1a6be47ea355c69b2c0d1a860238c308cfb2a8c33e8b828d030d6c1ae8a9c8cfb1a6c95b467583e2553a2f9c8430d4e48ec2f986808cbf525c37d46478b6e1fca321cf431b5605ec77c45d59b7e40bc0cc8e848b2f50fc22243c78c820f1c2ea95508b1f2c6c2f345778426175ca8344ad8d361b7a21bc48129de47ec9c7935f0d55007600d963b003910d6352869b173d05c631185b32a92163c10483b719d5007600e8171003510b6a6c8be2882f4bb439392e0857b20345fe420392ea53644b741718c3a14940b841bd8a36326a00ec01b003a5a7c0ec908506de59a403386470d1a36045dc851880cf0764329401d8036007403381bd186e159461d8bad180e1b241608d3d057906f6033801d003606f45d48933147e18442b286c1172a1a942919607222e210441f915323d62abc23d848d005a208c1889487103e441c59f85a913ea2e920dec1bd086a1b041ab83652a7610da0dec3570eba3002033c01b003a019c1018c5d0d8e15945e481bd1845080e1018ba10a46190c5c94203840610b41ab8417095a210441f91532c8e30941609520895b0d5cad391090d363092216c3570c22317c34d8701107e1f343fa8c1f0d7a148c26f883111de54749cd85a9074a048462992bf16fd105e3088dd717ee2ff434d85b30e0220fc16084ac857b1a942919297082d080e10182bc86e3408480f84b11d69080e1b886c70aca076433e81bd06ae0eec0ec8f570c220b041018b310ffe1c94682851b02fe06542ae8f0129f636da101c20d162e0dac81c8309062e3ffc763833119f62d841018f0086e3307c2918642857b2fdc363856517b206f616086b480cf0dc400e81bd147e019c5c78c2115c644041dd884d0fae1acc5ce4067947e0af403385b30ce90af651f86c317221e9c3508812837b06f4a6c8ae2837b006c36181d9057a0dac0de4371803a0dc451f801b0aee2e3c2168afb147e2e3c1dd8c2103b20dac33e8b9d206e1a9423e87db25220c0c1988ffc8aef006c00e8371147e15dc29683bb03b219f483045778c22)))) (q (q (ReplayFast.packedGroup 6 0x20543844315808a421c18a81b70be90c5610c804509021cbc3ae876108e20ddc0e285f11212421cb3582a7062a00143634315862a21523bac76106be11c23b0cedd1b06066471f475d808a0864a5390868eb73d0c819853d20511cbe619812d279a429cb0147279aa2367c6c147099fea0c2c75e4701a05236e40c38f048df3411c820853920791b961fa88548dc3063474146c982fa38ba363cae312da3082353c1ad210d193e29c864f20e51a867428f0b030640ba341c5db1fc51a067c68afe8cfb215420985408cf3104c4d046759cae192e79581911fd109ee770827b1bb9180e36b8c9e887f10fc32545c9861e3ef2240c603095212040d485f48b13016c0ea81d1132a075c1fa866c8903180c2c4848100b60fdc2e482b5139a17d2240c6030b920acc15b848111564e72240c5c909520acc301867503561204ada46758c0607142c485c9070a12a4a5393c303a2011424284d9102a1b448198e031d7a39ac6d590230a1a035c1ee88928b93180c1c88045071617242c4877503a20f04286465781aa3f4c7cc82731be51626022860309a212a49e689070cae075402d861d04320ad468c899508da517c2c442198c06086232bc05b07220accada83c5136919560c68dba8c6b505c42a46038c06205425494a706ee06b431a8470886f1e6c21b4635a79a12a2301c4a9035a3b6a2f9c4f71c0d17c60098e068bbf39a488d853d1d59176e7ef8df31fb2316c775421f843e085a2ebc603237917260ec86d10026521426a86fb00b61e922dac63b284e19aa254d0870089087e254821e8b63143c26945af9b420c2c1848e9c8b571d3c04145998462195a2cac6d10255160e61992f32796489c26841338266397a1adc26d06b516061848ea288c308c4230457789a2134c36b83d48a9730cc40e42d9a5920b62281cc33279a06fa279c03713b24e8a278c6830d0e134a272c43326110c5607881b5062913860538c0c894f13148e34315862a1342252c0f10629123e94a89f2873336642cc839888c30894724445f9a9637140c68dd8887733c44a7843a88a7087c10e802d011203421e3cf3b078e3bca21ec451057b0af45c9431588820c5221dcf2f029e054c71b431987da11548ba8318886f13f427d8092885b371c748440798da33621e3c17b1b450d6e1388de28643165432541339e6206346cd412b825a04ac979813286330fb4278431587ea11e2183d02b09663aea163cf931bd50afe7308ef1030236720f9c1211df106960ad93628243399c73540c382d6141204ec6c719ad01fe29384512c99011e26e8d90808b0074022804700fe148404e40b78b66581c87e8f6a813b59b45b2836f0a6252f495c8b6716d21a7c5ab407f808e011400e807f2cda5a7c04e85270a4252f45508ae316fa4b8435e84e3077620fc3eb90f116b9027629385211776275c5af407f813a00742908047008a59b45a7836f297a4ae45a8831916a5011e022809d008e01fc00e80b706de030ca5e8857107e1fd457186a725ba13ca061d15f01860d6c31384511af616cc5d582bf0b6a14842608233105e210c3ab883913ca20fc3c386a723864a8423d82bf136e26e46028519024222d44b1816f034a24c4190825f0efd030e61a8a3f0032300205bd69f008901fe00e85212d3e2f8c1b794bd22be2f845ef8db1270d011e00e8045008e215c41f87cd10da210c39487f510820d6c353836f297a4ae405b915f1016148429386270c2211447b596a10caa59342a584e109ca08cc0e68c1d053e454c3df83bb166201fc21e805104121cf4059826f0e620a4c476407fa2a61efc1dd8b31087610f42039404808f011404e801d06de4ae442b883f0f9a21b43fa86a701862f5a022c045013a011c5a58b6b0c62007429585210d022a743628502808f011404e801d00fe011c290910110961c9431886c30a4e129428193131535011e04e801d008a01fc0f98b830a4219f4293869b0a42138cb508b810c3a1af448c891d108220fc42191530fea1ca47b886e30a8e152402383ef046a114c0e58aed0e6a1f1c5b088fb060e17020f9c01d00fe07cc5c085270a4216ec551919516fe4bd436383bb107e1f5c53e8b6080ff14845aa88fd12021b0c294807f16a20b1c5a9869b09c6497c2a38549062a20b492e882a858f14842dd8a9924fe2d3a03fc52100fd099e1ab81d283e72eec5b0407f8e5e074a023c5470dbe113c2d496a6808b0274022804700fe007442b883920fe07cc2168b8680ff00745d682bf04ce187461e8857107e1fd43c387cd06b61a9c29085310906301c0908963094601fc0f88679074a12b42d485710b0a30c2133cbe50a6230ec22884d70906301c83381211b1a04b4741421986be0e2a023c045013a0074353835b008e215c41f88390fea41fc88080c3096e2e4205bc0c315c5011e00e804510ae20fc3e6886d0fea1a9c0618c24808b011c022809d003a215c41c907f016e07ce2958c16816f0d6c35384b7170d011e04e801d008a0d6c42b883f0f9a21b441c907f22021a9c25b8b84808b027400e80450a422f945d69195008e30dc05b8c3b175a0afc35389c1232a301c090835f159e186495b82d31e7220fc1b0831d0f0e0e2c1c68963056a075c0f985df186102de31682bf08a235ec2d485ab18621abc603882f107e1e1c4b181f128a9011e29089c10d9e) (ReplayFast.packedGroup 6 0xbea203c0390c0a159c30085690cd6179467f42d386aa0b4a199c4250ace34746a28c7b04c633da168cd1d19520b4467b431f85fa0d7a009c4f700250b0e00987ca83ff07fc21283a50ace1e8a120c331153d07fe34586910ace1a1412082e703fd07ce21283a50c0215b412092bc80731fcc01c82c302d207cc8f880450d260c7c198909f0d161a1420386f50f4a00949a941f3863e0b0c3f9868b0d26159c2b68685066607cc19b8387008a1bd45e982f883e71804302866b03e60cc4203c31f00721a2c34985670ad21a1440686f483e70ccc16187f3008a3d040f94333863e00e416181690fe61a4c19980f9080d0cce34987f300720b0c18f856b084a0e94300856d03e60bec17f86f106664af20f9c31f0c0a180433582c300721fcc21283a50d16159c2b4856d0d0a0114102928917de584471280ed0dea0df490e871b03e515ae0b480f3080f077c84f8044863f00e416187f30026372c01c87f300260b0c3458685063e271437a431f8c0a0b0c345860100721fcc1c2866b0e32004c2b4856b15f215b437893d719f233f49b542c380720b0c18f857d2842101a2bec6f3063e104c2c1857d294e0c7c0104583997e338a2bec03925e60b0a18fc0390586059437984010fe6004c28242c38586160c37994fb0d310b0e2be87c505861bcc302920b024a00e43f98013063e006c06085290a5601543b3895a863f181490581250ad215ac01c87f300262be4200868b0d261a143f4844d00aa03c41af8335063d1f1620986f38fa21a2c34286f30dea0cc43e247d18fa20114379868b0d0a498a3e8c0390fe61a2c34885690ad61f4400984fb0b061a6466884d907aa4d7c75047d180721fcc302920b10260492379c6f30d221f4428c46f380721bc430286930ace18042b486f30072181490581250fe61f6c2c182c300262c8c3f447db807218149058125080a1fcc34586910d0a204c009914b09fa1a64720809f0fb5204e591880f8fd2350a406c2f9048658423e2d2f300711bce02284bd05fa5844b20866a8b4b090c17c4039ad4600e419889da80731a2c34286f700721694045807701f6311c8f645a58fe61a2c34286f725520114afc449b84020bf201cc691007214421d3c5290a56256a01cc5670d161a1437985690dee0e9c4c4922104922b542fe8ce100710e9e6398bf50fe61a2c34885690ad6104c66889f709a6006c1d3943f23d90e9e348868b19a2134c4fb8425074a18142b38ca10886217c98c8c2713522ffc5ed83a710a2324c0808c851912320c63e87c5190d048e24d81228afb15f42d291408073520c634803910be1a1434586f7094231e44be47f38d2247aa3edc6050c0219acb3780b08d331a649f58cb90306323a203cc6d080e319c0c38cb88fa31a2c34294212a261bda3e7c111100d1e1e012878684330d7410c467b8cf629423dfc25f00111eb6a5b8d148f4f03cca2247a393d659c43b6477d8c0a18043be86668f1701f403d8c4e8f0f01e4093477f8c0a180433383910efb5ae43354779a642361410b47758afe227a1cbc39718751d8676890410616401a3aecefd1e8e05ec6d74739a07a1514820472fa5d23d4205bc69b016d1bbe32c96b68d930ad423645f59c9a0c2c2fa467b946a53645294643a642361491f4421820e10822f5c46d0bad175657184e314cd096691a8d8504b116c63cb877d0551011e0238db08b4b10941d294fb1b5116566b38e8d0302389a2c3c6bf0d8a2a1a2c1d3d918ce33640cc8c8e8afb269c65d434593560d12270c4e11e59152e4858f0889c30c3c78e44818cf612043648e3e89532b8c96e84e0891f517c0ce42cf859e00221e3d41717dd0d6e335866d0c6e17aa1a7c00500010cde07c8c7085b30f1c5f4819302fa35b2163c5d50c8508664ff8a0f29b228320f9c0450b4a2a84609412b92c20da44bf40eb95c62a14a6c8a40808b0114075812b03aa086419b9097210e06a421b85b0825b0d6c163412b843203ac0b3833b048208ec124812b01220e1c1be8383008a59ac40a89792032185cac996350526160c0d581f28257011407580f30af903ae022812d0b2a04ac27b8013014a04b410c80450b2a04ac27b801309f61bbc368816b0f3603ac720831481d704ac096804509ee16540098315008a04ac09684f700260e3c1b082190dde13ec37884850da203ac843817302ea1e6c4d19371283a52fc2c382bb0942146cb35816f01ee19b440a8f4320520b6429e9032825b0114a728219091e04ae254812b04321de43ba412b808a12a409588e7186658e4096412b895201141a786d102550d3e25488e70952152c022966b043230cc90d816303821344015833b06f60dac1248129069e19b442a87ce8a9708640e181bf06ea152a254c045043212a484094a72c66425c2d881b71bfd16c636885b08e1307340e5956c8d8f1ce47a7412b808a04ac47346a18a72400a2fac3171f4117562ea962b1dc117560be8872890f3cd4778817b1b39067e2fa94a7090d065e79a8ff5032e40220cec5d50d8e067c0ce8d608c07180c350818b033a38ba363cdab033639aa301cef91cd606148174487890e3cd22facf811e6916be20983148a0716bc6ba44819c2a060c77042198432539402243158ec211c2096cc33025a140c979812b271a180c2684219862a12a40d493d304320e141bf875d2ca6)) (q (ReplayFast.packedGroup 6 0xc7e28e8a5885a70c7c4ac82d30ed909fe9c5888904fd177e53f801914b50b4e35282d2891334e4449427fa3fa0db443586ed2c0621cc1bd837706de0dfc14f9265225a09fc244889f06b2041c3bf85df1a71227e3ad889289133dd428684888edf4994285889f10aa29c450d8a070ede29ba449ca1b124629ba31fc645112611222aec20d1f81012636685250ca6157428885010d0e0122244d1fd0daa18fc31c848910a9227e571875f00022152449c36f06da0a14b0a883c91134994430836f0daa47f44449086911b19148b04889890a0dfc32984f5158e207466144899b1a1222369cbb10d9a1b4a3f3c4f700011b4e08392af0f021bd40b28c2c8b4f1b4c31c951f0b4e17441e987e70ddd21ce439837706de0db42c5827f142608342b68faa88cf08e4233488590aa21b6436875e90e7499451f486d814e215a430c36f10e20d5c1b7836d053e21a47618923110d1cbe397881a8de71b443798e0690b7015c8cc4857972e0a9e1538c0d10ae304431285a11579215e52b82a7181a215c5ac885b2cd6217e00092ae90b70a9c606875f003655acb368b0f18160d5c8c242a7854e304452b8859acd6006a153c70b054e216442d885716b2041c36886f50dee178c2ec801305de1e0242dc85706622d6242cc01b14ad215e164804514ad2146368878a859b188c166483b8d361ae4ac545598a4a1562418c3690d8a5652417d2770c1520aea6289812299094e27d801309fa094a233d32108cd10c608386d106624aa437a84fd1859004606e8431002120a625984b11ff9209e34d93a890431124222864115f11f661ae8a0c813b1f6404e481f841a3ef2303c607144d122624483f52902464cabe46b58cbe0e4a2b4c56915c50dc6051949a860f0dc435a8306903b546c2c148138222463c914913e8cbb1b4408386f705b61e2a01cc0390cb91bbe01c86ee884300e421044a78072129a0d2c0390349203e01c8df6883700e420d42e580720b92406c0392d2d1fce01c95c48fd300e49b147db807225da3e8c039157d1f1601c90e08f4700e44464495807212523c9c0391e7d183601c860c85df00e41774791807220a23c5c03926e11dfe01c96848efb00e4b4347678072526238dc039291d1c6601c94b08de700e4a5c46ad8072524234cc039281509f601c827c85bb00e416e42df80720b7a34bc03928951a4e01c90de8d2300e49de468b80724d82342c03926cd19c601c93548cd700e4980466980724caa086c0390219182e01c860a8ccf00e434b46098c225972303ca2b145e23ec508460595de2c2400c8b008c0328d45288019148d17ce1b085c287630ec446b45f18d361a946124141828204fc0158087019d16b61ab835d1565165ea6c8a388b0700bc01a85e68adb0d741ab89fe860b1a6cb03883f0fea188c2d9830511d1159e35d85668ad714c400e456992da2e722b3c6232bad13c605181768907536451b4457a2524c3451f4443811a4c6a212c23d1269101e1b28a428667146422494270916181c19943378d121ab2199d0d30b2d0c7e4ac8a58843f28b410f42d18be617c214bc52923f1090e2988482815702ac6cf4125811e0492060c4fb0181088e0208cac840b07645bc41ff949237f20f9c68f0f2504960488aac8237186433840c189e220ea01cc6910a2200e43458691018201f408d81250aa2452c99b411b8182046c0f941258182320401c878b00b6016402b8569024907ce01c878b00b6016402b868b0d22159c2b4914b1c66217c4dd89a9135e26c42d68d0119a5046e01c80c10f16016c02c80570d161a442b4914b0236153c092c85f18dd046e06086910d16452c03c807d007214242af40c183e6046c29280c104460494102811b0a4a00e412184130d3207fa121c6050c021c6a111c1f3070a07cc1c08125040a149401c81ff9bc21d9c3af4125840a07cc08d85250072181456a96b507f2110c09289f70183030419b41258d161a4426786050e32049400d880e83e7046c0f9816103fd081608d852500721a2c34884d719320fdc64884d883ff160c08d41f383e6046c29280390c0a180433382d119d231146a18d451a7614ec5bb41f3807215a42b385e50efe030401c86050ad2159c2f286010cd6088c34587190c12046c34885190f220a5a08dc1f303fe1bcc08d9641070a0cca0ffc6f30236159c2b694d308260e140f986050c02199410241f38de6046c29280392d6a0304892411b83fe046c0f986050c02199c102411b83fe18041218567007215a42f286f30a4a1814335877d2be24a2408d838a848707fc20982430c0218143348cf91a8634741ab8c208487104c2b541ff8de61494203824300721094020868b0c0a1a4434986010d0a1c6433381ff024a350c6838ca91a8a31ec68683eb08ae2ddc0708181029e14ac2948ccf15c2340c02887310e661cf43a894311036322c6288cb6848700e42b385690bca15ac3be95f104860c7a203c525070603cc209840701822fba379c6f327f51d9e6a18ce90a7634ea38dc66505a11bce3798691294e1462379c5250de6104c9fd46f38c0a180433582d1807224346a18d330a7a33a2102cd45007210941d286930ace15a44f582ff05a22dd20f9c6930ace15b40f98204863f1a4c18f4699a7d20cca2c1c6910afb4c6c28c456b807218142b386010ad219ac2f241f383e6) (q (ReplayFast.packedGroup 6 0x10422180851e1d110e02095cd030901062218e570b4e3f9c0208eeb002a06b40db8f2b1d523fac0ca806d808601b2221c04108863baa2d3c5ab0082169c77545ab811a024400a850d00823bac79594211cae16ac009818f1f9916ae79580411dd63fac0ca9421002a006c29e806d9fc6104c0564041830a005403685ab1e5602147548149020a16fc00d84ab02621d543f180411fce255c5978fe307d2038a020c5ab1e56021400a85bf003601b40b785e3008116fe2d58f2b010a01b40b780410b7e3fac2ed8fe70bc713142f183791f9a060c1778e568bc74d7c0e345bf80da16fc7f38feb0bb714cc29c8fe908263f8a2dfc0150f9516ae03685ab082606522d5c5ab1fc614f47f545ab82de0054843801a80db36540c290c11e560214754830b1fa6061c0364477810a3aa40a48131096a3faa071c40f1fb10106020847700823fa400a947c80db0de47e640419fbe014c0c282210082365401d806d1e56021475481490b563f8c07183e10e5a169c39d8eeb280e16fa2d5c18500da3cac0428ea9029201046ca803b1fbe102c7ec85a71dd604142d580d70b7f37cc0d9841c8b570f7c0298221002a1ccc3a893f902623f9c25587ca8b4f0614111c085063a06b4787406d80823654046817b1dd64c6c05640419fbe061420984191fc63f640368f2b02a6039c111804080db3f7c1ca8185010a3aa40a485a7008232340d58feb00da3baa2d3cfdf044710bc7f5404180a60f9c02082210e5a1ecc178808d01220054a1a950504462cb20c2c1851f8d16166ca8f2b015a15ec0c9940d1f9913b66488e56830b0cb4022408589ca13b47f180fb002a23d47758e57030a02142098fe8877b395c1ee840107f60fd47f38fd91fbe05441ca8439095e0ef43da87450246158616480448a03004c28644ed89ca395c27683831f8e053c1bc8fd303163bac01e815b00ae005428081df035e3fac17a8df3191a10cc984873d156e3fb42b0823d06123e622b0c0932276265420285db1fbe12bc7f3450189ca062c079808489ff060c77544ed89ca395c0c58eeb03063f32272c10926a5116626484c305bd005629284770a4a005475484e508b206a4289445988b23f9c00a8ea909da4cbc77544ed89ca1494af944e5802a3aa42928fe917ba3bac27281851cad139600a93d51d51116622c8e5709ca005475481d9254d139629288188913100c45944598a4a3fa40c28eeb08b200540c58ea888b31494325418b822206a49424015802a149423b4189803a546c410942c802b14c400a8fe303123bac082818b0aa23fac7f384b107da4f4422c8e572cfe060420c8d9488b3062c2a88fe71fd612c40c48eeb020a020c3a8873f0a6200547f1816109123654071845901da13946f9445987da052c02784b101061d2c9a787510f860cfc110941908b23f7c2df89951fd912260b087a683170624097818a831306240cdd4d11cad06260c494d11cae00547f185310aa23fac7f384b1033637cc40d87510f8652b20cdcfeb29a2395c7f1935f124a365421580e307da12c408184550b561f020c4cfe90336517c6ca40158a6215542a98feb1fce3fa40a584b103123f6424b83e927a2005448741898aa63fa40c48e57081e066c6ca41898aa63fa4a688eeb0312103c6ca44779e5606567f481c90cea05fc0ca8eeb1b2a042c4038fe91fd614dc84b801c88eb4a9c9af80ac88cb4d7c6f9418b9fd23bac0c583ff9f9a0d661c183791e1d0d361248994868f1da46e8433989ae2152191cdc11b0614ec6de431f8c5216cc2fc95da83bb07740ed8092853b198c2b0406989ee1b4403491af0d0e31fc37d829d0cda11d423b84a0853b13dc03486fb048a1b448d7868718fe0ce429289e9063d01a629284f700d217842f185cf127a156c4f386fc80d311942ab402f88de00bc2f185e1053a0c8c27b899910b601a2191c56b053b149430e846f068e474c191856101e600bc0ed829c868f0c8c01785d908de18748e9852507fe145c7a6866a86831b3402491b68647149445d402f805e1ddcb138525117601e403d807d068d00beb13846f0a4a22ec2b0850109fe00bc03d8346805f589c23785250ac213fc45d861d083e03d4423823f29660ed401791aa863f1bec1c3856085a74f6c597427f893213b2131d0c303c6439caa8424b880a11fc049404990e60dbc1b6827f0092258412585ef09ae098ca4b82d324ca42fa131c36f0092092c7ba827f09ae17bc1b6896110e60dec1bb837f23ea232418f846704c60b4a18fc34d00320c8c514426386de21cc0248361053e0db44b0827f03ea1b2c12885a9063e177c131863f0b4d0c7e317820d0ee5098e1b78049049609fc1b6837f06c2580c43582630edd0b4ea8f881f0bbd098e1b7827f06da580c09f886b05a6012412584d70bde2584439837b06ee03f4a4b84131c96354c61f840b082208fca8f8bc30b0a177c1068f6d1f76098c7d942d386de01241258f7504fe135c1bf85408497012413f837f0496149416981652c5d0b4e1bf83770a4a07fa125c37f0ca50126430837f009209fc439886106f60ddc1b7836d06fe0d8416987cb03ee392c31c824a85a71b3435a86f70df64abc35785a906b247d4496424b8d9a0b0414f82b7056a2ec4369835906821e848ab876b22a6211416988350b761c6c303848904960c7c8da851d1405) (ReplayFast.packedGroup 6 0x77c021801d008a0cc495880130775010e0368057074e0e0c02182d1050d010e03b807900da077c1d3838306f211d41c2844300b2015402b8297008637e406a896929b223e21d3c07900ee01b40ef844300b201541d38417070e0df4149804301aa23e447894d911a5105e22183a7052e0d5c2bd429792aa249c4a6885b052e24ca1d3c07900ee01b40ef804500b6016402b878f06620eec1d381ad08ea105c1ae8502882f110c02c88c7115e22dc44e85290ab90e9e03c807700da077c022833100b61e3c22193bb06d6105c37d85a9074e0d5c4aa89dd11a50e9e20b807900ee01b40ef93bb06d60dfc02283310776110c02d805900aa015c18389c111be44f41d38d88882f01e403b806d03be011419883bb00fa251a1ddc6d122961e1c34a82fa850f01e403b806d03be0114013807b00fa1e1c4a383370df61b9c17e406da27a01b429085230c4e215a036c62929ca18bc314853100da116400e88751102105c02d878f110e0eec3c382868c5f18a429884590c5e007465a462fa9ca18a603684590f0e176c48483a7874e17b2313c07900fa149484b846f005e5442311c05b00aa387a20bc88f082e0d7443244598886188c313913d12ea11642219097138225541ab8627139e1484a3683612116269222cc9cf0f0e26942ed89c1262a149c22c84dd08263d7432a8e808c1f01ec30746278a62110c311801d00d227e44d2801912a9188e221807900f601dc307c07d1129181e291887a8887110c891863910c22372221c07900ee110ca5e81de88874bec42d94c71d86016c02a80570c0e06fc22180e3110e223c2718ced152221d2303c025004652f40bb45f986ae0c5a2f6c01b01c5178e3c388e68bb701e402d805700fa1e6c28684d08b7f189430745b5828e3372221c05500ae110a2d5c05b00ae169e8388bf920c1161684a870e8af7016402b8ebd1f560c3c7fa446980b6015c234426f84de005227fc2a1118d13b603c807700f601f444a836b11f111de34d960710861ca423b89b1016e256a23bc4e300fe4e1c4b2447580b20154ae044658f7a415a22cc9cf095601e402d805500fa14144c889a4888706fc440441d883a267c271897c883b52dc26e89ba87ff189cb2f4117822e05da1acc61f19790c5eb0d8702851f041c4f186668513015402d8a9084e70d5cb0d937a836716a4a9f41718c4616cc0b8880122c5066e7648574832b59d431d87912399061e39c8f4681031a640404185802619720a5c5c310ad038e0a58a75240a286c51d8a0706ba038c8e1414b9476281c1a994cb01c7455c42292df10ad02b616282fa810b042422c813c80db01e403e807b00ee5aea020d417002607da00ac06d1e5602141ff806d1e56005402080ad1cae31c47a08d95030e535c77540ad815a3f3407181991b29038e0368f2b015a3f34079908109fd02b60368f2b010a0d62036c0e31dd601b47f38041002a0654a108e57015a063c209935f1f9a3fac7f18df3086614f452585b5088a29c4002818881c701b47f381c9002a05bc2bd80e31c1104be3e9801305ad038e56f802b0d661832059d35d261101b60e480411fd601b425584b11d5204ec46a87cf015901b600a8feb0a76010453184db01663aa403686f310d901b60ca801500da395a059c1950082005423a92a71be602b420980e31fc5010605980431e56445402180b3025e3aa42c280411f8d02ce0598464825f13b40598df3036a3bac02181791e5502ce0218f2b002a06540978ea91fd602cc7f3853b003612ac0718fe30826324405640e38a7605541f68b2f0fbe4d1a059c0e31dd604bc7548feb036e3f4c0218f2b032a02cc00a8c91015a104c7f1853d0866006c9d38a330bd904be022810700863cac0ca80e31dd6036400a812f1f8e16142098fe302963f9ca108e57031e3f3416d8feb13de14f43be8fdf098a006a0a5c0431e5606540978fc70b0a104c7f1814701b200542a283ed003612ac169412f81c63bac020c31d025e01140218f2b032a01041878f0f1f32052c056877905120a3c338414b9fd6010c795801528423f9c29d801b0de61d7ca5b8856821b0b8c33340e38086038c0b780b3037d038e648816f11aa010e7f580851d52010400a80431fce05a40718df300aa03b44b381b3178e024c7f18fd31fbe0ff425a8fd928521eec3aa830b10363f1c72b831726a634fc7cc80310d2e04349eb86d709ad038e0218fe7010a3aa400a80e3095612d47ef83f7128d038e059814b00863f9c071840107fa0fdc34140e38082075c0a580850166071c7548eeb020a016c7ef843901c61d4423b837d1f8d038e39f87b92862501c4728d9501c63f8a0a5c19b035637cc0a58fe3191a010c7f380851d5201044f78fdf00b60fdc0eb414b835a3f4c0218fe702d20214754804101f610046a483171f31010e0428ea90962052c020801500863bac08280830eaa1f8c0e883bd1fc603ec139818507061072139cfc7002a021475480431dd60ef47f180fb0962074408280830eaa1f8c0a58041030a09cc20ec5331f9a3fa420981871b290ef6258853912ad09ce0428ea906f21072111c1e32885010e1118fc702ce5344021418589b6006c597885b07ba024a021c1ad1fa606ac6f980851d5212c426d8041002a395c08180431fc603ec1de80931a92216c7cc829304e6237a020c185063a))))) (q (q (q (ReplayFast.packedGroup 6 0x99eb35800100cd04160828866841f123401b41cda0663a1c0cc8dc0839736ec13b8e808337066c1338af503662bcc2938529073d066e107826715ea14840cd869b03662bcc27186bd0a8e113c50983b1107e20e43eb87f520fe1b8c7b881cb15ee16dc57d94bd15fe1c3c38992cb06164a4c62541cb91a2099c57a85210336083c0d98af309c6151c34d8549076220fc3fa8f7107de072c0e688cd0d7a1b8c11a87350f8e20e483f8a130ade0d2457f894115de5a84a5e8afa86930d248a285c08763099c1d88af4841f099c57a852103361a6c3f58725041d11de2909268873f11dc57f4267942614c400e81b38956066c1cf8afb0c22539457a8af10a3a4db434f883f10721fd483f826715fe1ae468981b323010e7e1cf94e515e90e7e1cf938b15fd11de577894114250e7e1cf884b0e4a0ec6578819b0d361474107439f890a066c35c8d1315de14645419097147e146c509817502e601144a88af715e2139c06a85a915121864413419b88ee2bd4578851d0d4a066c41c820fa56e2a220cdcafd07622bfc250810703362bec2488af30da2284c83f90870f1605d4064820f0d8a0e7c965871083372bc457e83b115fe170c2488af308ee2bd457e83b103362bfa250c0451425124657e83b115fe11dc57a852106922bec250849115e1128683e8a8886930d2449f44918a521b0c41f88390fae41fc53e9145076e277a23bc5311426007457e84770a4a331223bc1d914250ec6b4f8a1284cf59ac509419b95e21b1450986a52d7a147441f883904b6121483f852b008a421c57781751506115c57e86d103360ec4011419b95e21a941078afb0d8a1c2c50986d115ee099c27b801309fa2014b5e851d1082096c8d3852b008a1a4c577833105ee2a0c0f8819a84cf284c9588044841f1c2c10783610da201a44028267237e11da133c253002613ec27e86f100964f041334477890a2bc436892a9273e134c4bd8ad91866325457744758c822c42236caa729b22b0a234c52103a511969a092f8851f0adc136402380460a3a125c0230495077601181dc84a7008c1294431804610c2231c0231039116601185828897008c2f5444380461b22216c0231309107601184f2882f008c2c741d78046075a1ddc02308c502f601180bc866b008c19a43a7804611b21cbc0231b2d0d1e01187a485ab008c66442d180462452153c02311310a260118490850f008c665426d804630b2133c0230cdd08160118bbc8407008c5da41a180460812099c0231635035601189f48193008c4f140938046278203ec02313b101ee01189d480f3008c423407780462732036c0231021016e01189b480b3008c2f340578046436a01bc023006d015601180928097008c25040438ff2012c29e80428097012c6e784e0809710b474940438fe204cc1858580804f225c7f0402380b2009c021805500b6008c222801d10e9010e021804b00da3b0c02a805b00461114013852108ee015cb4f89ba80af015402d8023088a14840138ec308ee015c293807680af009c000805500b6008c222805700ef5a7c4b740578046016c02a805708a211941a3406d8086009c02580010a62008c03c807703be2152025c04300aa016c0118445004e01644ad89750a42074c1ae88a68087015402d8023088a010c02540598046188a025ce1f12d5009e011805500b6111442d930f0f36249c70f82028047012c013802310d2539406a40238096181c06480270046016402a852529ca0b5414f807900f601dc03e804b112a2204361806d0c22009c22785bf08ba32d206ac07900f601dc03e804b0192225444086c300da1844011844f00b6016402a829321560a7c65a85be8193009c0118c6080db010c445804b804a009e021807700fa11e4144802713e22514021888b00b659f4133402780ee01f402184790512113c02d8057004e249c4aa893909a21484499893b1255009e1ab80270a4614841534027808601dc03e84790512009c308806d008a0b24011844f00b60164025805500ae3414420884310161ca43ab828702de1134a3685db0c4207242f680d5098219440d081a30a9a032401e80e1083a2a2c47c89c1066220a41368e9a850f008c9dd406d80ee01f4021847900b659f2013c04300ee01f423c82890046113c03c805900aa01ec44a88710c0e18443128357093a13043c688688047113c021807700fa009c0368479050e008a14bc5af01490a1e144805b2cfa05bc1b085db01ab010c06a89f1128a099e47596b3132d03562f680c912aa23e44d28c590c221a9490040c9819225f4495852104cd032628f893b12665acc46f40258a620092036c53100460096a72801c80470094013802302ed009e03681c906c2113c021807900ee016c0128023004e015403e80d503be3c541be804506de0daca5188a106fe0de422690d3002a188428a851b08160a1c14b885b01922b7c17d4297808617b49d98715109e14a487489b111be0e5c40488ae850f010c27684ff13e10356036805b00ae14c42aa855309a20074440860708d101b603b80230162178a021c043005e035414b828700b6010c02a844b196a01b444088750b56508c70f429780ee01e406a84430c1d0a1e021806d01aa016c02a805709a2112c2aa8e1f10e9035602181d900d9010e2218043139e03543af94d91271035603c807700da) (ReplayFast.packedGroup 6 0xca688085a6a6043c28c400d8e5a1d2c04140039e8640cc00185310a7a14ec814902d08021832001c00d01c6000c42b80a70ebe006c36882ee801b000c0b280111d7a3d0c819800d0956049ca1082ef02023be4262917d02fe408c3a8902f058e1ee42a784192052406c2179434801b000c819816500223af47a1812728420bbc0198101001a408c25a82f9058e45f481784130ea2106481487b92852406a006c3f7081a2be2001c653002216e48168ebd1e8640cc0a380e300361344001800d2052102c209901b1b560fa406f82d2801b004475e902d0b72051c07383ed05a5000e7a1902d00223af40a3804f068a021420783f32052039c1f68b2f0fba1f8439d874b0106000c0068733281208842808e0302c634aa042d02f205a406c24b88568023004404280c10172036409d86530035036605c80c1010a004414b855f0bd903060088f43206614ec816853d20521004042853101b5005e0738017205102e604280111baa1522042c0111e8640cc07a8085205a14ec0609023099a132c05c80d9014e5614619875f0212041c16f86f681b340cc0088f43010a40b429d80f510ad02e681980111e860214816853b01ea12ac05c80d902aa039c66f80a7063103060088f43010a40b40aa90330a7603d425580b907c62cbc3ee87b311ca406c06080d9a052103c2058344818312ac05c8085205a0f8c0088f4302aa03d4819853b165e1f843e180e708a902162639023098613240af80f500223d0c819812d01b2030429e8537205240bc200850d01da048404283df0816406a042c6db00a6057c0088f43010a40d437880931fea005411885611af902160af8011026e3fd40428296826f16a418e86f5020e0112090c0df0a1636aa076c4c3265e1462060c0110a92030481480111e8603b481794210826079a060c0f501c603d442b80a70ebe02e426390230992130c09680111e86039c0908221086e113ca758549018206dc5f6901906ca2e22096c03d007e0b94735412187c2014ca8240f5817200447a18531024240a42af80e7098e408c02983e1025a39ac01e814d2a0a0044090855f09ea057c110805501ea0044090855f265e152207ac011025a152418a81b701ea0e3a096c1210022157c26482ee82430044329854f205e03b6008815f1e860be414b40d982be00447a18153029a3fd40428e6a802f117400b40b98022324414b8011017210ac81990290abe10bc25940b98172036400d80b900223d0c819853d0a7640a4816840101b7057c28240d9992200447a1903301c614f414b9028817300447a1903301720364816853b01c5036605c842b2066131c811842f087240a47018401092902e60088f43206602e429d902d098613cc70181b50a3102e60088c9110ae029c3af80b909e6380c0da848081731b44735842b205a561424c902f017225ec871872324cd02e68199023085e102c814401781ca037c06c8fcd1b56380c9f3841504f9004627280170f5202e48149033002240b429c80e3017240a481980db1c0610cc00880ed0aad036e735935f01b5044e7338ef881db00448168e6b02a202e481490330a72005c2558e0301ba03b46d584192b0a337a076ce6b0302157206dce670ab902e600b80ed1df2044c05c813726a602cc73540b981b602e2089c0ed0a26005a079c441204503b606d80fb11e9036e2ae85532be6005e00b92ea8173056c8f8401797ba3be4008902d20664f5473586030ad6005c81480b38826399a04cc40b2b09005e29c801a802300440ec92a7250a00442a881110c0500460ad80f30022005c09b91f0802f004420089e703163be407984c70956056c8198139035e06c4701901909e6005c9a98e6a802f380c07d84012046047404c801501b6005c1f290350496011204cc2451aa63fd41848faa802f00f470180990442014c05c80b30e7a005c398814f1fea0924122823b206a04b41e18faa8023062c77c80f3098e408c255903320520f8421780ed035e04dc7018c5b0022406c3f2852f205e4d4c20c812081db40cc07984c7204640a421783e100a6130c26484ab02b646449538033022639ac01e80ed06fe005407482eb203623943dd837d1fea08d40a7807285d70ff4a8682eb0a1903b68199023205210bc80c93a70ade03b4222456f94a60d9451a40f382b603cc09e40ed81da2fba079cbdd1df203cc084812089e740cc2158439096745a481140f3822a3e1407981090226011417d885d09e508d67fa8227046208d411685011f563f3481a8f7d0966406a2aec18b1df114067fa822d0a023df2172cf7d05ca30ca2a4cc910901151e18590188a1703649af8e028a1314dc29e902f082640a2280cff5044e08d47d5894920690be60bf931b1df10b1616282f889ff15e45e944b3896613fc1c38ff489670a9c81680f9047e0584084810b22ee024c75e8ef9274a408c81482810966316c70144ff863a00ac0198397279d13f6196878505f113ce0b583350a1513b608881b5245113863269332894312442aa81690a0101de11f8076892310042aa8946891b00e4a2c440d8d9e1b5c28443d5a70214121d8c4ab0bd90e7e25587df165d07a61ce9495081a510c0f4860a869308e403b40b3887202ca13bc2812949030643691fd2cd6421ca6384850daa4994231881309b203041ea42538da2041c19882530ded)) (q (ReplayFast.packedGroup 6 0xc15b82b5009601a403a81050c3a044c306812f02ca513c4ce944526ad044e03c803f00060ad402581050b76041c08791371c221bd434782fd02261a44205835903c9044e34782fd1bca187408386650226428c0fd95b3083204cc4734113840200d4016950d23564d5a087c2b30cc617642f086ef1226261c12c410580060adc15a804b00d200fc00d86fb0cc62152080c3650c3503e6843833281ef000c2c440818ece020207ac03508e903ce11b826281db054409140e9836a2e32073c08b0249037e1c580030719037607b8a0881b71d242f44075807e012c00182b7056a01a406080dd0f4601d437d85d903ca1bba03ac16505ae01d203cc0db056e0ad403c8003009601a401f80df02ca0b5c03a92f281bf036c00181fe81bb1e042ec8cb081b703740018e8f06ee000c15b804b1cf2036c32c8e110a2d037603c804b02ca0a3c70894210a2d01e6001804b0df6198c3a082b7056a01a401f85ec80d301e4292829d0df5012e1988381018100fe15a82b70da210dc06e804b0bc2518401f83f5099d00fe36882b7056a10dc06e82b30096588c85f85e128c20dec1c091bf0862081c03484ab0006037c01f854b030e47d48ca833d06d206ca01fc6db100a09048088f3720263de47d1901702aa039c01f822f00a2517206fc0452456134a06ec00301ba0e3415b843106bd037615b82b5086e1bec13682b31c0e04d41b940b391223c32056c3570365029e6d28f5481332aac67985ad29b214ac1ae8aa4800702cc08380f9000605841c2838706fe049c6488685058a01c411f81fd1aa648c404c40759b0e0262038c5f51bf1000e0388385070e0dfc00180ad00ea17d40c581831dce0c24778407580ea01c407c81d11aa608e41c28003070e01140cc846705f60bdc053893505061a3c7aa81250b9a1f441e885ac815b0e14001837f01ba0e14001837f0159029e1c2838719620a9c4fd40758ada029a038c07101be0e1c1848e6080e3393c03a8071070a0e1c07c815b1aa608e40ef804508ce0bec49a868f0d2a10841e48125099d037e1bf8e7080eb0dfc7388e27070e01d206ed4a72ca1036e93a841a80e30e1403880c081af3fec82086dd2091030640a800c815b3bf40c18e7080e303040ed81d9070a03e41c3837f015a035c98d807105f61a3c38e80da81af035c1bf8387070a076405680c103b614c407c80dd0db601c409382c5047e077403c83dd0ff63b0477e9047020a410206ec0ad01b7119c0958df881b3041c3428d5c81af0dfca87871c815b4a9c05692848183076c03d80b3055a0e1c1c28099018211ac30f83b3083d030605982ad070e0e140ed809906fe01ec0ec85512406029c10c80b98bba1bea059c815014f0e1400640998f02049c01894d30589020e1ae876c80ef0d5c7da407193f632c423f807880df16dc31286150d7249e4657967b1ede209c420883f10720fa412e880b0fea41fc304869d0e2203a40ab82cb06d20022014d35f005101b6140883c807b00b453640299d6e51a401440178da2004c37b4011880a22ca006c00d000604847a14003801a00f470180d71b560374814806f002e40b40088ebd000639ac0818145206616e404187550fc601b4209902e80db14cc13f403da6be00346d580e11f9a004475e83871fea0dfc2a3400d802e40b4038800d014e40a2006c00d1c0601c42988017205a004475e80031cd6040c0a290330b7214ec29980831e8640bc3a8875501f6026420987e30e5e36ac03684ef0592327419480452bf23fd2006c0710a62005c81690330a7240a4059800d07ba0f8c0798494801b005c8168071206614e481480b301e214ec7a180110b723af40018e6b0206051401e804f017210ac22090230182239480d80770019030600b80110b7240b475e80031cd6040c3dd8755010502e60018e6b124a4c6408940b3802e40b403890330a7240a4078853b1e8600442dc8ebd000639ac0818145007a013c041874d0ea21d14036873300ee406c2b0935a80ef0fec110850102ce0152038c01100e2005c2dc4071802e40b40088ebd000639ac081806d27a201b400b902d00223af40018e6b02061264817833f0a4a52da036c017205a000c1f683e907e20f8c814901b206a408c14b842d1fea004475e830f03d23eaa00bc0170172408a00bc06d00ee000c8198297205202cc0388f43002e14c40088ebd1cd6040c0a2842f096a04c43a887c308a902e60018077090211c4a5380b3002a0894119822b1f5640d41118f7c816701b403b8f43002e14c40088ebd000639ac0a2803d009e0a5c81480b30e621d641b340b387ce406c03b800308e21064052407780da1544001848f0c0501b605980111d7a000c735806d07fa0fdc8118077103612d48194077a03640a40088ebd0ea21ee4a14903280db02cc81480111d7a000c7358103028a02e40b489470a1a12ac36d81310ea61d443cc806d1fea01dc1878fab06920054118832a80db004475e80031cd6051401e804f00da1bc400a903501d20fbc4e140778592004475e80031cd6051401e804f1fea476c03b801501d208c4399945107de406c4609034817302cc8148f4301ce004475e80031cd6040c0a28471206614242f684ab230d02ce05c8ef9000639ac059860281731004001829702d203ec02a81df035a011469a832d0715029e29c90328007) (q (ReplayFast.packedGroup 6 0x6242ab4187a9ca061a0ffc525111907ee00c8c2083df100c07d805483db4e7c1e58485210e07ae0ba802283d30b9c94581ee83cb38ec1768f16821b041c08641b1a07606c40f292a71d960c2c66a900083cb3d64781817d204906c67ac8f0302f239f20d2c10705b6199a013c0271e51068e33e88e681031904406967d01020f3420b414986d24dba08fc00509ad043e04b801c80af48144a091fd0c8a58542318057089229cc54840e78a5229a2056cae30ad2315428f909b2a51025e04b80ad0d4e037a056c11f06fa0c740a48097001a59ac0d0800303a207540228107065a05fc0d180ad03ba0a4c2bf8cf30b5a53640d293d721ce1b5c1e480e70f8a043a0d2c209042a078c51f8979211248cc3b640ad808a00340568657042e4c8401881eb0349068e022832d023e0df404b800d00060754a1d802d03460a4c32b80ac834706c410b41498d4e025c06f83310089025e92b908703ca06ac1bc804503aa06840ec81850e860b241c184ab0006074400a82f5034609ac14981dd012e05246b38dd31d6200ec07085991196001439e84d11da252ac1cc8ed682930c2c6fd8d9d11961cf43a7881b29a2398204bc2f51c163fec6d78ec11a9a025c46582310076052439e91890f2a1cc4002832b09d241020d1d087000600540b78379008a06840ec818507064e9c1a581c900e2068c43c9321023a0bf43bc81e78d1e1a54ad541a3a64225a430b92e110861d5c0d1825f1eee0c2c74c41dd8526077465541e583b201140c2886c83c314a42958b0283bb12246f341b1853649d414c407d80fa133a0d2c12705fd068602281a9020e1464843868d0349061e00086528307015414385a482ff0cbc196805482cf194c42a801a82b709b433641558c921fca0a7c4630045053641f884d24b5051e3e487cd20fe20fc92d41458c9a363209dc5710b8d04de2b0872e825f0e0c060412987060032045c0a30851016e80386a12015015e917921903c2022c6e6404b8c3a108a021c5df147d007e021801f00961e4c288404b8096007c0018e8e8097529c00f85148087007c02580030ab61504436401f803e015c00188e700b6011402b8175025204bc2988042825f016c0ba82b30096015c022812907020964348801d034221b2094c003003e015c18a405b856604a4097866100b504be15980030096050c09494a50a4a038c02b801f062a24241bb879d0702067c17a851b146234bc42a8e73079e136c18d8d831bba38fc2199431029e29445298a010e7a1c3430c8ab7104d04a600f80570006239a00fc0030096104ca53801f0a4a421c19c80e2803f106415b927526be529c02b8003008a070c083801f0dde56ea02dc65b00b61a4202bc0570006012c094852501c604bc09b813b082617bc6b141438092448a09dc00310a904de02b908682631e4c28c41298a4a015c0258129025f421c26b412980ae000c0948413025d04a602b8003025204bea91800306ee0b1a094c2b70096000c9af927503861bbc42a837706f61d7c555959c80af000ca10804b05660adc098858d050a529405195b52246011431d81070a1e015c06f82e30cce04dc42a812f292e04a413c9600826f1494025886c80af000c29282b5056e015c1dd885518960f142f641318a4a012c43695130006508442a86610cb6042c09887f3038a0564221413180062154330865b0ece0acc1bb812f03da01143f9405b92861fca021c381056609641bb912300960ad4001886d0086016c097404384b246ac3bc811110da05cc348804280b70ddc8d582b3056e000c0bb805b0d5a561a02dc04b09ae12140af84c900b60ebc011412f8d222152096c04b072100fe8438185007d049686e8a848247149419180e282430d9416086c51055019e27b8066807f59ac368817502e6121401192a9125e0cc401a8adf09f611fc06f82f703ae06dc1b5802109b2107412c803f09fe0c84305410f80fa135206ec33101ba037ca63826b06e6037419880df00960e4c4c783471c250376198810f1c2247ac198804b021e1bec1e0818501ba22fc28240dd80960cc4090810f020e1bec0c286f50d9e01a416486db05fa048c6c3826b26422ba41e0866d0bfa18741ec81250f960372092c5fd078219b413583d50f96050c0af82011ae600b4a4d8d0f1ab2049445287350f320cac137845e824b3e8419587970e663b147e1412380960cc4087866d1c22102c28841218662012c087866d0df60f04250410f830a0d2ca6381210b9e043a090c34b0bb204840918a3d0f121a8c4184123869617643c4849c8243173c0c2834b298e043c0c2801d00960cc41a3839106c217641a586c526fe20e429087890e09043e2ec85a902421ffc8f3810f1502314c12883630582007430a86a30b7904868488725238629145df801d0a422562089c48b0745043e2d485cf1cc904165028a032bde27fa025c341009601e61af80c080eb215407140698d123292025c10700f2012c159861d020a01a432d949708161bd46c3860b0d1e079417e4069856a012c0828075007e000c15b8069088e0acc2dd821d0226012c082810e82270dcc70886fb251a146484080431a6202a43f8404386e6010a082c04b00ea00fc00182b7056a01a41598113020a513c32f411385ae1beca4285d90bc21464a8d83b4820b187415b891308461bbc45f944480eb) (ReplayFast.packedGroup 6 0x182a040c00306ee02040e28381003e238c03840938646098c484408180f6035c1c083770006024ca5381b5003e37542a08855008a0b2408380810db61bec19b86f719220bf40fe840b08760c8c484819f0d8e02ac1318f5f2ba63c841f4822719e902066ea8541008a0b2442a81b5294e0c8c17a803b015609949ea808f2c063634484841104c602b40408d6a81d741cc29d9078815b3cd47af8a8b1ed1024e06b83770006070c056815f10aa024c32d86610e32035c00188550cc644da049c0931b1902b603d813d27aa00ac00180ac81af01ec2f640938196580a048c135038101ee242851900f6121428880930006024406b9087021612141bb942109a257a442a8c9f038a007c21f84110fe5035e04883770006035c0e080e281af08143af809301220e041bb800301c607140778805054a508412380d681270ddc0019087294e024c402879c815b46ac473409381220814001809306be0a940f38d2680f70244a5382050702000c159815500f605b4002886d15c625b4125407b8122000c10282b302aa0ac415694a700f621b40b28005178e0b44075967d079e02b20b2c6e509a1055610280910216049c08582b300060594436854110aa3634208871702a9092e159838100062424610800510aa05b426883f500f5024e07e86348123121428c801f1922425ca53820510da0e041bb800301d20d7c17a824b10aa0c8c20580ab0122022c141409190aa03f409a82030126024402a86ed1a4e1a3c0f6409190aa02441ee83f5126a10ec19189090d8e081c13183952ba62b6c3d8424b890a4cbc74b815f0a1a214c0f54205830a0d7a0bbd66b0286580c13241698022025c08c8013078d03ce071851d14c1004608c84d7049608141368177008a07540d080f30022067408c801b000605a40d592b905261f2c2488bc71ad2078632b81e11c3e2c2a102c17703aa0464102824b82ee04640228519128e1a34202892e840b06ac3e5820483bf06b41bc8d5c81e706740b48379049632c2008c19d02d200440ef80f3046e2f1a0efc06905f905de978811983b215442aa93b923d604640bb88071bdd06760ef855103b20e0c1368603033a201c08c91ea83bf01e40b482cd03be0cc4a0b42cd812e04bc26b42cb838e4f9c211412f866204ba12bc3551105065630e819508de559c98c82b729ca474c9228e1e819b033415b4255a10e499440941bd84aa095c0de42c58532026a161c521051d0ade51a82b701c6291c352851d0c020b0c52990bd298e1b3450a8a4f062e5af41a88841144e454c49785a923ce499452642c3948e1a943c18a34856f0b0c52782b71072279483f8a350c0244a45298c610fce42f49578361142a423451342c3805e180215bca4725be280215ac2c325290a9e7ae8f61092e3d2a09fc65329ca4ae41b090bd24ca2124957837906fa04fc37d881526820c1c5158a5514320ea451c42a5803e0ae209dc3eb027508d62b18234828f1474352814709450a76339929a84cf0dbc6304225816e28fa0fac225158619340fa82250c220d0c41c907f1526099c3af82731565099e133911915cd089632681f5044a0a741508b390c4a16840cd429d853a0a8c11289690c9a0054b01838100060a9479e875c854b39e498d879c85470ddc00a429d8b5a0032112c22505460a74630875f0c2609ca112c2a3053a31843268225128207d2112c75f17220a8430983ff102e1c942d682248547066c14e8c610ebe184c326824f06aa07d44a08b0926f620e44f2908302de421c58a8bbb050d0a76326836f03e90a6e3908518850f2eac1ab829b163e586c143429b94d22eac00e852106d60d5c901812118790a660248c60851f0d5c0904287ab4e30120fac0e715c5010e2f78283008607d43008d9301cd0a0e0958ae284ff138c07385d484df16cc30895db063e08348a988e9106614fc256425b8d4a14ac28e825a82635084098426d8f2605842be420f8662037a0ffc2e9025d05ae202816b00a906f6107802283130dbc1b689608137026c0de818915c506f6a7281ff0136297452a80010c2249949028a5b142e0c7c0de830483ff07fca7281f483ff026c932812b008650540ff8600813718e446e40738fea454c30c824f0e561aec2d982cd28fe159caa186df05460a941cd809b07c6055c204807284c714ec370409d813a2cc212ec68f0dd20bea122d041208e14ec7a342418b620caa11cc15f0fd108d623e86a90dd508be0bf80de81eb1b3c07a422b8a4e1f52112c5210e09088e15484bf0b8908661b294cb21261fb210bd07f250e1cda10acbe3179a00645c34207877e3d5a100c391037213c2095ca4100322972080d0c7010e4202045c97f0116039c29184828117039c34d86110dfe20e483f95d50b3620fc3fa87d70f9a040433d808b1506115a045c58701ce165c29485ed090604aca8e84df08fa540408e830b09760edc855935f0a4a022c75b4101abaa4404295859729ca038a073c1890ebe14840738101150e447c425872520fa2832073c0e7150e04060c4875f0a4218443ec8d05107227945068a43049e09cc8418a2102de543c85c40e783121d7c073908702de04043ec800c82030d2c0808a4283130624543862514862834203811a8313297c3088343107e1a949328a7f0aca5394534847d0dd6290a066c45d29ca149428a808b019a)))) (q (q (ReplayFast.packedGroup 6 0x14c4843834b00c22b8ca5b8ba720e250848a4406580c60d5c5d4406380c21a9403184b71751018e0308053262620e483f805d0a3a14c43628121223230840d991450e1e4dac318867f171d00ae015804900410186029851d0d4a2b940308c3b17920d54127870710722794abd406197922b9435280530a3a1c1c41f87cd24c220e44f288410ed6093c1aa847d0c3214c462a82c1046a4a848418c5726d60604ad4950280bb290402e80530a3a0a3c542405f90921b3412a848519ce499426c84631d3d0176029851d0d4a481450f85f914810146028839280a7148c029805d14820d5c02f94e514cd017e594908b150a0d84630405d804a014e56986190a461a9407185ed10b23134843816f159a2eca01bc69523d6010c02480df008a1a54347801f00920cc416e871d006d014606f804986ee01841bb800300a20b1c00f836b008a014c1bb801f00921e8c01b405180060ddc028865328421494052405180a2007c024837706c2000c02f805d001a0a7c031834502021442031d2a7284201d42278413024644bc0c98e951ece12c40928a6b0c2222a202ec05f00ba0ddc006837b00060dac022801b036e119c031834529f60aba031c01b000650840b384130646064c72e405f803e0ddc001942100be03f4031836b008a06dc97e84fd0571018e1bb80618ada003202fd42100ea0114958888480bb0ddc006837b00063cd40cf819702fa064c7788d9d050a303c20994211cb6232480185591b6a401c0e785ed07da0e7c3ac4053847e0192028c00300860c54a538480807b192415c4037806e0d5c0064037801a0d7455a800d006e01dc2918435053e189487f85a9001a0d740838ab300de51543b64037974200341ae846c8067037c02183908057061410740278bae18dc38d400b8b760f62003c07b00a2001c0698051051a09ac01b807b000e01b498c88c300a64a9c0a0800b206e3fe47e88dad1cde132c2668199004e40547bf87db279d002e00388c3254e01ec98c800b250a04e40439211119d002e00388c3254e0144146826b006e002c26d807b00da4c6401980310056044408a80cf2b460224078821b0ab206c48af86d7015215140558023279d00de00584db00a201ec0039319118613b491480d3006200ac14693d7019e568c8af80f10ab206c401b80a90a8a359201bcdad1df605ec7a2402780ba017c031825f059d001e003800b918601ec005916920e1002e0299060800f230c0138c3300a200f406284db1186009c08493d5006e002c003826b036a017402f80630592018403e80091dc605f47bd407d80c2230c01393d500a200f406284db021200dc140935f10c50186461802727aa0b2403084cd09960432030c051007a031426d88c3004e04249ea8037001609ac02e805f00c6014c7c1800904be020201bd0c303c61b5c547807c804f136c02888c3035e06ec01e8281017e031403d8053004e39dc0228107011e430c0f1859d0d162a3c01b808d07421f6c030408f8592002c01e826b00ba017c0318e4500124d7c799408da1b2230c11d815d1336579c1fa8033022a15641ed859d00460cec0ad88551ae2271a013c8c3036a001c02881af007a02fc0c88291004e00a2030c2810711009e40788ce8017014446181af037600f41408007017e06d403d805d00be018c0298fdb1dd245a40058061099613341c48027021a30ca030d3d5004f05e472a400b9fca05744cd83f50ab2009c0e787590fbe0ec45974007918606bc03d80531ea645a47ae8051007a0a0479480bf04d6002c003805d00c60184046823b02ba266c1a68d1907ea3d947a5855915a20aa43bd87470f56023c36d94b70eca0eb4164857101da0792047c05d00c20aa43bd87b700c6042c06885c4811b230c0d7807b00a63d4c8b48f5d00a200f41408f2904d606ec0da805d00c6018479880ef011e023404890cd21b2162c7b286dd0446230c0d78f3101de02340298f5300a2023c0dd81b50122433401e828b21ae43640ac8281052209ac56886690c3e3d5405540ef918606bc03d80531ea645a47ae8051007a0a0479480bf05220a2c135805d00c60184077848907ea3d9402a86dd042608dc4df83d91e2e3d2c255860b0ae2042c32684a5082214c4153891682170174030810a81df3ca413580ef042608f411b90e31eca2b4478b8f4b0dba042e15484bf027503be79489951a323d945688f4b0dba0aa43bd87b70b8a04ec068c58b21863c5a01ec03d00f64f9c46181af036a014422980d122d20114467820327a903460298eff02f636ca01ec07b00a2042c077803d01a1042e461807b00a206bc0298f5303763d149f38d7f1e5209d4990915f1e2e097c44d8369118901460288fc081034d7c6d9407b80f6020446193d501ae06d40d780cb0536042c7378efb02f23d12085c8f706d20d8c4a940ab80ba017c0318d7f1e521fdc3df8f168103230c0dd80d700f7230c0749086802f1a241c88337002e0042021c377000601ec9d38143240a509402195b502ee580c07795528087457ca1292b9274e010a03dc01f010201ec05580d79252448428c40ab8102035c03d838106ee000c14f834b0a8635a4092853d0a6e02ac28c847b021629ac5228a611a0a130436582c10d4a17dc41c410b8c4a1302055c7ef024a14f429b8da700e209e413b829f0696130431084490822) (ReplayFast.packedGroup 6 0x1e204dc2310481022e8209047207a3bf41de8ec0810300bc040805700f21464083868d0d0a022c81e841301fd022e045801b208e14e4820408b805e025c02b408180ae00bc0e38029a0ca00a203fc14d10be01e2039c969296e0524121406d81c203946c140679d2a3b5429d8ed080af070401740498aee0f4a00ec02f06d6012401e8057003a00946968014803b0d84033801d0295019e1b5836103ea20ec0128aaa80af00bc1b58049007a0d84031801503ea015c2cd884b0e4a02da02bccf300ad019615083530335018e198802f06d6012401e8361020e005401f806300a200340e8801103aa01b467986fb066e27ec9c194d50b52060c0f8884f0172469c2ba808280c70d2c0318065054258dc0cd40658d8a17ec2348aa880c70d2c02bc6810c221484682883913ca015c1398a9480af093c879401d80ce007201ec36f005f018c01e802f18c20194a7280570ab20de4039885f018101ce01e82c5005d019602b803d005e0a643f3809a80c7113c02b8611005e00f4630836d00c604640ed8379001a499409f835701ce28fc18f819a80c7015c01e8187005d017e1db8bf92672169a02bc16d007900be01e802f011605b2017c03d005e184402b8079258a0cc4134805f14c229145358a810d4a0d0c23e85650dd620fa02fc03d005e015c03c833104d20eac02f8523146e1684501405f807a017c01786110e0a018c41c8981146d018e01e802f0c220d0c41c907f107e0cc49628063276628e451f952106060c4c06b8eb080c718443b1834280af00f4a72803d005e184402b8a6114f629ac35283430ac611f441f86eb1489015e01e805f005e189402b83650236041202fc03d005e0d2c40a8357041e17cc51b4057807a00bc29887af14721b0c68b852d019900f603c805f00ae291402f8057007a038c2908357141e1864127907d04e620e451189e521e60d8403e8057007a007c02f80cf013a100c031810d02ba25fa031c0a50929015e932803d010244b401e80e300ae0adc90280810e3e0d8403186bf003e00540328a3910fa21fc5328a19058218b403e80ed041a20bc2d493412bba16446f491551f6e1ffc05a8325064e0ee423982aa80cb1a6c1b08081003e03b42d48f71106620b48a98825147e11cc5054063829a290c1438a7f144223ec3ff9091041500f6079803d01ce01fc35f806301c601cc0b58065016f1484355406581ce20fc3fa84ad0b664814032407381ce1a6c3088a3910fa21fc53282c10a420d5c9bd80b7108220fc41c8073140901fe0798063007a039c071861122be0db408482b70a421aac421872900fe28e41398a1882131e7c03140f380c600f4071859f01ce03cc15b920500ca425c28d80b681e7039ca1b8cc70d7e0194137818880cb184450e8273147d018e045803d81c6041c02f803d10be29ac3658a450582298407986a52d7a137423e8063107e23fc950849f14f62a041d285cb2a8d00f601e806500be2912032c05f007a29840838851057600f402f86a5210e05bc12b8a0e80bf017c16180e280bf15b436280e3146e1a9428e9313107e20e43eb907f00be4514389870f147e18c415b8a831472141c23e831300c9017e51b805f003e038c989883920fe20fc3fa86c500f214a42958a39056e2a0c51f911306c2054c52191810b52042202fc0e3262620e483f9119033621048a9851d0d4a1b1403c870b03a6022cb05825b14721b441b082b71506421c51f805f079606f432486c10c560edc2c98209052a010c006405f890a577c9cf403d8c9a017a00cc64d0079002e0058018805f00bc00c416d832a0062013c027003105ae326827e82cb35bc00c415d8ae600620adc35b0031012e0258018825b04b400c415983ba00620aac15b0031054e1298018829b531c00c4147891a006206ec0dd0031050e40180188043008400c401f803e006201cc0390031050622580188277175c00c4139843e006207bc0f7003104ae32684a4824b193478a41238d62006208ad1230031036e32680da82230e9c00c410d8eea0062085c3c1003104263fe801882030d1c00c40fd97820062077d5eb003103b6b31801881a752f400c40d18b460062067d5c900310316326910c81571ab400c40a9a3f60062052c5fd003102768d680188123174c00c408f8ba20062046c5cf0031022631e8018810318e400c407d8c3a006203dc64d08f101de32685e480eb199400c406f8cda0062036c37d00221bda015c1850055008600f802080c309240b5405d82a62cd2029c04f0e11006602e8ae30032014c2b482670255014e00c8a5d00ba215c02984a909ae300c571856912822f541b7915f183601141088ced020e119460a405d80ba014c00c80772d3e300c5ce8c230ad6215c29482191581014e02994e50032215c61182c31739017600c8a5c80a759ac02f9399253200645ce86d521722c4c1b18251212e146c437401980a6018402e836f25722b8c00c8c3880a701b4030805d06de4ae457180190956014c29884d709ba25043528b8f22be40fc51f822b06220272036c06100ba0dbc95c81fb15c5018e3e487cd0e6e20fc14e406180a61474352806100c611f426e852911461b0c0a3814d0fae12e4032818f262620e483f83130e2501960a68217104620e414e406380c62a8402e8065012e018c1a5802b00c60d5c610806500a6)) (q (ReplayFast.packedGroup 6 0x6a4022801710da01840048003012e005437c80491d9a385c835906700c639fc007830b03fe016a007c2c9001a037c00782ed1f0d012600a845100920fe40704061805e00140d680908013005c436802f000a06ac0d480430012387c268804980be01d2021c02f000a06b402281d5045d002600b886d005e00140d681a90706016c0049165009253a400181d700a608f400cc0011d59002600b886d005e00140d59427035a06a40228107002e112400186410012122c1e5839d0db203140d2807700a6016a004c005005e025c1eb40058012005c4368061000a012c00088da800b0024017801710da01e4030840b08260b1c47382f3000a0ba41918d63090e27f40ab817b1ece3d3c78c822d003204ac7ab84af004e0bc403680430029009e2739087050d006600e81c2801300bc03c801710da00240dc8019004e215407883710066116c0bf401980124cf406580bf004e03a400b886d00c22154209812b082201ec268805f081609f4201828700ca005403680d71ece41c483c905320c216d4a5b823305e1002603f8061002e21b401388550012102c0b98079181e4f54101806903da235c34784cd026659f422694a300660cb40f4838f2782006203fc07f00f1002603c800900ff00740e24009804e005c030886d10aa104c0498ddd0e4e06dc1228f5f1c7e054403c886d00aa0b2420586c707d2010c019801505ce09c478c95650011018e2588287296e04da013d421004e005c08f8314804f018400b8413004d01860308017212e135a030c54110da005e030802f008a005c346807f00360cc40318169255101fe2428017802e1462031c0630065004e3478013047101d62228064802f005c00e8078802f00bc022833100c24ae40218075007e005c1c8801b05fa05a40d481d503a206ac05386fb22ee0a4c6b484bd03de11140f0407580c201e402194d1281a00741c84069828a049a030c06100a20cc403c4061805e036409780de800b00145e24055852e2152029c06f1cb20c2c694404b82622152023c86d008300bc03c80411cd20f3c0ba8259007101060df802e805701e414f807f003a0444022802b0956274c27c92571e26102c734886d1ab208c43638ef7122206340818dc307d6014a01bc4c9098e044c02a403580a2042c912400b889e007c68f8d110162025415184610136462490b83e11be90006000844f005e0114013800b2562059a005c44f000200bc013804500820fdc01b8035073a002c01f83f70186014201ad41100a9002e1fb8045030a030c15a81730a1e04c40238035001601a41ac849a8017011418083f7020e19ac17093c500960714005912701ea036c0a1400b803a002a025c1b9006500de1fb8131004e011484384590a3207dc061942d1c22018407c80c7006d0106098844f000200bc01380450082097402584190226120402ac50f03d5012e0988001062a0106098844f000200bc013804500820ad4025841907fa0cd402a815f00c201d428c407f884e01ba03ac045030a006c29a80330372081c4848ddd1d2a357c71f40618d2a1a34245824d05f9012e017844f0002009c022818500360ad40208131020e044c023868d0a1e248419886f5080a01540af81bf26be124a01bc027008a0cc401b40478082011428c817500461ba401bc0b1006600740254027808a041c436885509ae04c4a0b8485210e05d4013922500c20ff442992310046032435b8037023e0e04085403790aa136c17f875b03e216b404190810c8e012a013c86d10aa135c8438175090a04c40228027006e0e5c1d18419062900de26b9087090a505c94a8131008a047c03e80372b0204d426c868f0dae0bf4a23807500de02241524037a102012a013c86d10aa135c8438175008a121494a8107098a0fdc253802300a200dc3ed811f278a01f40ad4001805e0744000931b01090006001844f008e000403f802f00de0294013934103a2075403e80cf02aa011400d81c90db2027c07180d70181027e03e81d503a20684022837d05aa012c1658113013e143c01140e3834200440ef904700e640fc767830b2009035e293852b1619030615e82150a52030205ac0b50a3101965c382c317c9011e03f802f003611440088001089e035c03280d901be04bc023843d2cc2085206cc01d00890196227800100fe00bc00d845101ae0114008801d089e449c0ea81d10342000c00080df001a005403280d9035611141a680e18c9e35c206cc6170101035e02281d50342006c008837907061d0c066912701ae1464040948500e61d8206bd12729a205d40d58259088a1124a1390d3106e4d5a066c38306f2068400d8011019a011c3b040cd87060de40d080450022521495986fb0a325344212807081830af402382150d8a11dc451869b17ad028e2d68cf319b6138c273809d8cee1eb203fc097005d000600086d50145000605c844f013a030428c807f10da1144017821500024cf40b392650c0a2f744928003035a017c13a865681831a34051d669005d0276060933f019a02e40008b9b12821464a8d80a300f2045c04e8107218a1b341eb886d224a2152066c9410daa421c24280a3013903063468834812305a4048405f80be169c76384b120b90096012802e8123067406f408f8122023c02a40b981a600ba05bceed1db214ec77740b58d1a036403c409d829e) (q (ReplayFast.packedGroup 6 0x2403c8003003e0b24a10800f0db6003419880dd036e0dac0dc8add04b2343c01c892f0d9e2ba4151809b1bf632cc6ce400f8012002c200802f004a01e4000800f002600140128001001250840058401000e53ec017817500f2004400182b509ae48942058033017a0dac0dc82a3126a3674020802a802700140098015031a3a52009c013002b00140128001001250840058401000e53ec017817500f2000c15a84d7244a102c05e893500660dac0dc82a31cc2011c0154013804a146c005844f005e002426d8011000e0d2c0c6854d0fd61c9426b84ab262604da007c15f194e560401b400b80160004002802f00f200440128003003e012c0378033055e06dc1b586430031002e0048079004a000c00f8331065e530c037400980f20014008802f000e000c00f810705920004004800b06ea0dac0dc90d50a82215499084130072051c68782a306460bd401d80ad0126003c075840b0a76413c7c4802910ed002e00980790006002c196832f0221002e002800a8027001442a8010801300040028011000e01e400480e90006000401781b9001a05cc00f854110aa080428780f1065e06940bf828907ea004a008c02f004a001c03c886d030a006a004c005005e001c000801129f600241ba81b7009a39a40338093002a003a004c003003e00bca5080090006007c32b4009800a00940018079001a001c000834b02de066c290800925c220e44f28017135a185a00ac53b0b92401a008c00510a9001e0028001000e544c0284007804a000c0028079004221b400f803500a9001601780010316000c00f8079035a07540e881ab00fa00141c1815902e64d4c038877903f204e2002c00129a2000c03c80970022001400081ad022a06ac0e881d503b2062c00f801d05ee001c2818003264208dc0888014800f0004a2f81ab000602a400d85ad0132001c0e5401d8002517c0d580030152076403c8097002200140d68115025202640e640058662001200bc00102de4a3a00ac00301120594047927a8027000c26880d10db1003e03c82f30002503400182a300961504191907120163c9c205803b00ba0fa4829400d866204b2005c025006500060178045001e000c01f83310002004400240018002239c017800f001a000c00b800b00022682005c51b001a003c001801f082601bc046806b008a0cc4000801d025a0dac321803f01ba041c164935f0db6005420c80ab2682009c3478695066e004c1d1802315ba02bc00588da804f000c0078045007e007c209806f01fa0cc4000800d003a4d7c17e8bd3005a00c40588087027a06fa00ec003002f0e0c0b48004801f003c006800107060de400b802f057e03fc0d0830b0b29005e00e800f804a003c00b935f0006007c000802f024606fc436806f034608a446d853d080a329c0af91692b0212ac13d400f802e000433c400d804a00bc03c80010006003c04b80110036009c4fd80b901460032013c00f003b00bc03c8001034207543a1837d03bd005e00088e6802b00bc022801503a2000c00f8001027603bc0f790af09790056001801f005e011400a832f065a050200ac02f008a0004473802f26be02840e1836b04b1003e2408001804a00bc00180450262000417482ed001e0e1c097832d01a60df40d081d5012e03dc00a800d00be1d0c13085ad061a33ca007c04500020cc4436804b008a0004001832d02c60442000c00f016a0002007c1310002000c002810f012e07540d080d3003e0de4040876100e60584022810700060224007808f0db21a12007c00301d9001e1ab87ac8003003c9af80010a2a146c08e800700a20d2c97088430eae069c0988d63007604c400080450db621b4003805105e6003c00184e909d6007c5a18033002a01b4ab281bb0556013c0334007808a000436d886d001e04c400b817b032602dc00382d90a763bd2003c17b00060bcc003853b1ac5001e01d801f000e3c1c7718ee909d2097c02e401780021b6c098832310d9000600180d3008a1454098851b210e324428c801b0002015c346836b25520a1c00486cb002e2e7c5e584dd0c6614a42c240178bf20b0c2f8400983360024436400f992206fa004c2c31671001608086fa800700940028009001e0e0c1bc920524ca5094001814509c247c410e81a100e1000e0178017001e00141c18009069e21b402d8379240a499400181a100a65774038400f801e00f4004400f8012005c007920303e9003e0068009003a005c004886d0a420d5c007802f22be59ac51f8305170d003e004915f001d00764a0802e801f005c436852106ae0892004c005001e517c00b800929a200740068043039a116c04c401d800a003c00e802f29a2005ca3e8003002a0744a2f800902e605d400d9423035606b40d480fb008a0d2c1c18071091203542ff8f5505fa1a54064851113a2102c09281d7022610ac11081f30ee209ac01380290486074c362828702e2048451f40299b7a097c7c44027957602ec70d401d805e025c002400f802e21b4004802f008a041c0028515210e146420994230d1a1a144828cdb048614a414380270139002600b8005005e00240d08045003a07543a181c710da025c008808b0092003c014800101ae0334380400f818e003a024ced501660c2c006838300b5003e28a8059000200c49a992f6801300bc00281ab035a) (ReplayFast.packedGroup 1 0x3017200140008009001653ec00381311d1d001e0038001001653ec002802f02ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35161 : (runProg 6 (evenMask 217) (s35161,get4 s35161 0) p35161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h62 h64 h78 h86 h91 h93 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s35161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R Z7720 u111 111),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R (R Z4910 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5756 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6999,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4088 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R Z5050 u15 15),Z1161,Z1161⟩,⟨(R u57 Z2093 57),Z6062,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7164 u111 111),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z387,Z4271,Z387,Z387⟩,⟨Z1340,(R Z5258 u106 106),Z1340,Z1340⟩,⟨Z2287,Z6442,Z2287,Z2287⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7382 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4563 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1643 96),Z5414,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2607,Z6791,Z2607,Z2607⟩,⟨Z3551,(R (R Z7538 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R Z7751 u111 111),(R u65 Z23 65)⟩,⟨Z970,(R Z4934 u15 15),Z970,Z970⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5783 u106 106),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2806,(R (R Z7036 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4133 u86 86) u93 93),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R Z5084 u86 86),Z1186,Z1186⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨(R u57 Z2950 57),Z7221,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4377 u93 93),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u27 Z1397 27),Z5284,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6598 u64 64) u128 128),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7422 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4585 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u65 Z1700 65),(R (R Z5550 u93 93) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6842,Z2661,Z2661⟩,⟨Z3594,(R (R Z7587 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R (R Z7790 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4975 u15 15) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z5839,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7088,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z316,(R Z4185 u86 86),Z316,Z316⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5153 u86 86) u106 106),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2217,Z6258,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R (R Z7264 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4404 u93 93),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1469 u61 61),(R Z5333 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2467,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2467,Z2467⟩,⟨Z3388,Z7451,Z3388,Z3388⟩⟩,⟨⟨(R Z754 u111 111),Z4620,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1789,(R Z5577 u93 93),Z1789,Z1789⟩,⟨Z2689,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2689,Z2689⟩,⟨Z3691,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3970,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z146 4)⟩,⟨Z1090,(R (R Z5020 u15 15) u106 106),Z1090,Z1090⟩,⟨(R u102 Z2060 102),Z5870,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2901,(R (R Z7127 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),Z4228,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,(R Z5186 u86 86),Z1319,Z1319⟩,⟨Z2247,Z6330,Z2247,Z2247⟩,⟨(R Z3074 u64 64),(R (R Z7306 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4530,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R Z5381 u106 106),Z1553,Z1553⟩,⟨(R Z2506 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3495,(R Z7483 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z5721,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,(R (R Z6958 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3729,(R Z7675 u111 111),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R (R Z7729 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z917,(R (R Z4915 u15 15) u86 86),Z917,Z917⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5768 u106 106),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u117 Z2748 117),Z7007,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4105 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1166,(R (R Z5059 u86 86) u93 93),Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z6090 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1346 27),Z5265,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2292 u106 106),Z6494,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7391 u64 64) u128 128),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4567 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1653 96),(R Z5535 u93 93),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2611,Z6808,Z2611,Z2611⟩,⟨Z3568,(R (R Z7560 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R (R Z7758 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z4942 u15 15) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1976 102),Z5797,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2810 53),Z7053,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z225 u101 101),(R (R Z4149 u86 86) u106 106),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R Z1207 u32 32),(R (R Z5106 u86 86) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2162,(R (R Z6166 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4382 u93 93) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1409,Z5295,Z1409,Z1409⟩,⟨Z2407,(R Z6642 u111 111),Z2407,Z2407⟩,⟨Z3337,(R Z7431 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z732,Z4596,Z732,Z732⟩,⟨(R Z1734 u38 38),(R Z5555 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,Z6846,Z2666,Z2666⟩,⟨Z3633,(R Z7594 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R (R Z7796 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5003 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2027 u101 101) u111 111),Z5846,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u117 Z2848 117),Z7096,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,Z4189,Z323,Z323⟩,⟨Z1288,(R Z5160 u86 86),Z1288,Z1288⟩,⟨Z2225,Z6278,Z2225,Z2225⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7279,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4410 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),(R Z5339 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2477 u64 64),Z6719,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3417,Z7461,Z3417,Z3417⟩⟩,⟨⟨Z758,Z4660,Z758,Z758⟩,⟨Z1799,(R Z5583 u93 93),Z1799,Z1799⟩,⟨Z2693,(R (R Z6900 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3707,Z7643,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4056 u15 15),(R (R Z7839 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1101,(R Z5026 u15 15),Z1101,Z1101⟩,⟨Z2066,Z5974,Z2066,Z2066⟩,⟨Z2908,Z7135,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),Z4238,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R Z5198 u106 106),Z1326,Z1326⟩,⟨Z2259,(R (R Z6346 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3088,(R Z7340 u111 111),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z590 68),Z4538,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1571 27),Z5387,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6764,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3528,(R (R Z7488 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z5733,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R (R Z6970 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3758,(R (R Z7684 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,Z7735,(R u1 Z14 1)⟩,⟨Z944,(R Z4921 u15 15),Z944,Z944⟩,⟨(R u102 Z1964 102),(R Z5773 u106 106),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7015 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4117 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,(R Z5068 u86 86),Z1174,Z1174⟩,⟨Z2138,Z6114,Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z7191,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1352 27),(R Z5271 u106 106),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z6542,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7399,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4572 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5539 u93 93),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2635,(R (R Z6817 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3577,Z7567,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7766 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4949 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z5806,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z7071,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4166 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R (R Z5111 u86 86) u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2196,Z6206,Z2196,Z2196⟩,⟨(R u121 Z2976 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4387 u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1433 96),Z5303,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨Z3353,(R Z7441 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z737,Z4604,Z737,Z737⟩,⟨(R u102 Z1744 102),(R Z5567 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2670,(R (R Z6862 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3641,(R (R Z7604 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R (R Z7814 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5009 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2038,Z5854,Z2038,Z2038⟩,⟨(R Z2880 u64 64),Z7108,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R Z4199 u93 93),Z330,Z330⟩,⟨Z1305,(R Z5173 u86 86),Z1305,Z1305⟩,⟨(R Z2237 u111 111),Z6294,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3028 121),(R (R Z7286 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4418 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u62 Z1507 62),Z5369,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2493,(R (R Z6730 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3427,Z7468,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z790 96),Z4674,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1808,(R Z5711 u106 106),Z1808,Z1808⟩,⟨Z2698,(R Z6914 u111 111),Z2698,Z2698⟩,⟨Z3713,(R Z7657 u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4068 u15 15) u93 93),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z157 4)⟩,⟨Z1137,(R Z5038 u15 15),Z1137,Z1137⟩,⟨(R u102 Z2071 102),Z6006,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2914 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4244,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5225 u93 93) u106 106),Z1330,Z1330⟩,⟨Z2267,Z6362,Z2267,Z2267⟩,⟨Z3098,(R (R Z7352 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z607 14),Z4549,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1599,Z5399,Z1599,Z1599⟩,⟨Z2576,(R (R Z6778 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3538,(R (R Z7500 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z864,Z4720,Z864,Z864⟩,⟨(R u4 Z1838 4),Z5742,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6980,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3775,Z7692,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R (R Z7740 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z966,(R Z4928 u15 15),Z966,Z966⟩,⟨(R u102 Z1968 102),(R Z5778 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7028 u111 111),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4122 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R Z5077 u86 86),Z1179,Z1179⟩,⟨Z2149,Z6130,Z2149,Z2149⟩,⟨Z2946,(R (R Z7214 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z431 65),Z4309,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1363 27),Z5278,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),Z6562,(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7410 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4577 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1668 1),(R (R Z5545 u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,Z6834,Z2649,Z2649⟩,⟨Z3586,(R (R Z7577 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R (R Z7781 u64 64) u128 128),Z35⟩,⟨(R u68 Z1002 68),(R (R Z4970 u15 15) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z5811,Z1995,Z1995⟩,⟨(R u117 Z2834 117),Z7078,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4173 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1231 u86 86),(R Z5147 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2212,Z6234,Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z7252,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4396 u93 93),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1439 96),Z5311,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2459,(R (R Z6685 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3373,Z7447,Z3373,Z3373⟩⟩,⟨⟨Z745,Z4611,Z745,Z745⟩,⟨Z1771,(R Z5572 u93 93),Z1771,Z1771⟩,⟨Z2678,(R (R Z6873 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3647,(R (R Z7622 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3935 u106 106),(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5015 u15 15) u106 106),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2056 u38 38),Z5861,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2892,Z7118,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),(R Z4216 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z5179 u86 86),Z1313,Z1313⟩,⟨(R Z2241 u111 111),Z6310,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3050 u91 91),Z7296,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4514 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u62 Z1518 62),(R Z5375 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2502 u111 111),Z6740,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3471,(R Z7476 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u96 Z794 96),Z4682,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1816,(R Z5716 u106 106),Z1816,Z1816⟩,⟨Z2703,Z6935,Z2703,Z2703⟩,⟨Z3721,(R (R Z7666 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4082 u15 15) u106 106),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1156,(R Z5044 u15 15),Z1156,Z1156⟩,⟨Z2081,Z6022,Z2081,Z2081⟩,⟨(R u57 Z2921 57),Z7156,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4252,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5230 u93 93),Z1336,Z1336⟩,⟨Z2275,Z6410,Z2275,Z2275⟩,⟨Z3102,(R (R Z7361 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u14 Z653 14),(R Z4554 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1635 96),Z5405,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2599,Z6787,Z2599,Z2599⟩,⟨Z3546,Z7522,Z3546,Z3546⟩⟩,⟨⟨Z892,Z4728,Z892,Z892⟩,⟨(R u68 Z1854 68),Z5747,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6990,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3782,(R Z7702 u111 111),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R (R Z7722 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z914,(R (R (R Z4911 u15 15) u86 86) u106 106),Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5757 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4096 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,(R Z5051 u15 15),Z1162,Z1162⟩,⟨(R Z2105 u45 45),Z6074,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2930 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4274 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1342 27),Z5259,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R Z2289 u106 106),(R (R Z6446 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7385 u111 111),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4564 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1644 96),Z5416,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2608,(R (R Z6792 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3563,(R Z7549 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R (R Z7753 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4936 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5785 u106 106),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2807 53),Z7038,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4134 u86 86) u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,(R Z5087 u86 86),Z1195,Z1195⟩,⟨Z2159,(R Z6158 u111 111),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7224 u111 111),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z464,(R Z4378 u93 93),Z464,Z464⟩,⟨(R u27 Z1398 27),Z5292,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6626 u64 64) u128 128),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3317,Z7423,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z676 14),(R Z4586 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1706 u101 101),(R Z5552 u93 93),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2662,Z6843,Z2662,Z2662⟩,⟨Z3596,Z7588,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R Z7791 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4976 u15 15) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2024 u101 101) u111 111),Z5842,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u117 Z2845 117),Z7089,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,(R Z4186 u86 86),Z317,Z317⟩,⟨(R u121 Z1270 121),(R (R Z5154 u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z7274,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4406 u93 93),Z546,Z546⟩,⟨(R Z1470 u61 61),(R Z5335 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2469,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2469,Z2469⟩,⟨Z3390,(R (R Z7452 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z755 u111 111),Z4651,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1790,(R Z5578 u93 93),Z1790,Z1790⟩,⟨Z2690,(R (R Z6883 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3692,(R (R Z7632 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4049 u15 15) u86 86),(R (R Z7832 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1093,(R Z5022 u15 15),Z1093,Z1093⟩,⟨Z2062,Z5958,Z2062,Z2062⟩,⟨Z2904,Z7131,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),Z4230,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z5187 u86 86),Z1320,Z1320⟩,⟨Z2248,Z6334,Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R Z7317 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4531,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R (R Z7485 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5722,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,Z6961,Z2710,Z2710⟩,⟨Z3732,(R (R Z7677 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z11 1)⟩,⟨(R u27 Z932 27),(R (R Z4916 u15 15) u86 86),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u102 Z1961 102),(R Z5769 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R Z7008 u64 64) u128 128),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4108 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1167,(R (R Z5063 u86 86) u106 106),Z1167,Z1167⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2936 121),Z7173,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4289,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1347 27),Z5267,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2293,Z6501,Z2293,Z2293⟩,⟨Z3211,(R (R Z7394 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z662 14),(R Z4568 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5536 u93 93),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2613,Z6812,Z2613,Z2613⟩,⟨Z3569,(R (R Z7563 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7760 u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4943 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7058,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4150 u86 86) u106 106),Z228,Z228⟩,⟨(R Z1208 u32 32),(R (R Z5108 u86 86) u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,Z6170,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7238,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4384 u93 93) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z5297,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2409,(R (R Z6650 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3341,(R (R Z7433 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z733,Z4597,Z733,Z733⟩,⟨(R Z1735 u38 38),(R Z5556 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,(R (R Z6847 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3635,(R (R Z7596 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7802 u64 64) u128 128),Z88⟩,⟨Z1023,(R Z5005 u15 15),Z1023,Z1023⟩,⟨(R Z2028 u111 111),Z5847,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2857,Z7097,Z2857,Z2857⟩⟩,⟨⟨Z327,Z4190,Z327,Z327⟩,⟨Z1299,(R Z5161 u86 86),Z1299,Z1299⟩,⟨Z2230,(R Z6282 u111 111),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7280 u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4411 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z5364,Z1500,Z1500⟩,⟨(R Z2478 u64 64),Z6720,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3422,(R Z7465 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z771 14),Z4663,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1802,(R Z5585 u93 93),Z1802,Z1802⟩,⟨Z2694,Z6904,Z2694,Z2694⟩,⟨Z3708,(R Z7649 u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4057 u15 15),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z151 4)⟩,⟨Z1129,(R Z5028 u15 15),Z1129,Z1129⟩,⟨(R u102 Z2067 102),Z5986,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2909 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4240,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1327,Z5201,Z1327,Z1327⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨Z3092,(R (R Z7342 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),Z4540,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1587 96),Z5389,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6769,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7491,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),Z4708,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z5734,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,Z6972,Z2716,Z2716⟩,⟨Z3759,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7736,(R u1 Z15 1)⟩,⟨Z950,(R (R Z4923 u15 15) u93 93),Z950,Z950⟩,⟨(R u102 Z1965 102),(R Z5774 u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2757 53),Z7020,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4118 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R Z5070 u86 86),Z1176,Z1176⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z7193,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1353 27),(R Z5273 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6546,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7400,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4573 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5541 u93 93),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2639,Z6823,Z2639,Z2639⟩,⟨Z3582,Z7568,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4951 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,Z5807,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z7072,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R Z4169 u86 86),Z281,Z281⟩,⟨(R u96 Z1217 96),(R (R Z5112 u86 86) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z7248,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z523,(R Z4388 u93 93),Z523,Z523⟩,⟨Z1435,Z5306,Z1435,Z1435⟩,⟨Z2455,(R (R Z6670 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3355,Z7442,Z3355,Z3355⟩⟩,⟨⟨Z739,Z4605,Z739,Z739⟩,⟨(R u102 Z1750 102),(R Z5568 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2671,(R Z6866 u111 111),Z2671,Z2671⟩,⟨Z3642,Z7607,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5011 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2039,Z5856,Z2039,Z2039⟩,⟨(R Z2881 u64 64),Z7112,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z332,(R Z4200 u93 93),Z332,Z332⟩,⟨Z1310,(R Z5174 u86 86),Z1310,Z1310⟩,⟨(R Z2238 u111 111),Z6298,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7289 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4419 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1508 14),Z5370,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2495,Z6732,Z2495,Z2495⟩,⟨Z3428,(R Z7471 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z791,Z4677,Z791,Z791⟩,⟨Z1813,(R Z5712 u106 106),Z1813,Z1813⟩,⟨Z2699,(R (R Z6916 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3716,(R (R Z7659 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4077 u15 15),(R (R Z7848 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1146,(R Z5039 u15 15),Z1146,Z1146⟩,⟨(R u102 Z2072 102),Z6010,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2916 57),Z7145,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4249,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R Z5226 u93 93),Z1331,Z1331⟩,⟨Z2268,Z6370,Z2268,Z2268⟩,⟨(R Z3099 u128 128),Z7357,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z638 109),Z4550,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1605 u91 91) u93 93),Z5402,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2581,Z6781,Z2581,Z2581⟩,⟨Z3539,(R (R Z7511 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z882,Z4725,Z882,Z882⟩,⟨(R u68 Z1848 68),Z5743,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3776,(R Z7694 u111 111),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R (R Z7747 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z4930 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1969 102),(R Z5779 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2780 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4123 u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1180,(R (R Z5078 u86 86) u106 106),Z1180,Z1180⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7216,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z436,Z4310,Z436,Z436⟩,⟨(R u27 Z1365 27),Z5280,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,(R (R Z6565 u64 64) u128 128),Z2348,Z2348⟩,⟨(R (R Z3259 u125 125) u128 128),Z7412,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4578 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u1 Z1672 1),(R (R Z5546 u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R Z6836 u111 111),Z2658,Z2658⟩,⟨Z3589,Z7578,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R Z7784 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4972 u15 15) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,Z5813,Z1998,Z1998⟩,⟨(R u117 Z2835 117),(R Z7079 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4174 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1235,(R (R Z5148 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2213,Z6242,Z2213,Z2213⟩,⟨(R u57 Z3001 57),(R Z7254 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z541,(R Z4397 u93 93),Z541,Z541⟩,⟨(R Z1444 u91 91),(R Z5329 u93 93),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2461,(R (R Z6686 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3382,Z7448,Z3382,Z3382⟩⟩,⟨⟨Z748,Z4612,Z748,Z748⟩,⟨Z1782,(R Z5573 u93 93),Z1782,Z1782⟩,⟨Z2680,(R Z6875 u111 111),Z2680,Z2680⟩,⟨Z3651,Z7625,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3938,(R Z7824 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R (R Z5016 u15 15) u106 106),Z1082,Z1082⟩,⟨(R u102 Z2057 102),Z5863,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2895,Z7122,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),Z4217,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5180 u86 86),Z1315,Z1315⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨Z3052,Z7297,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5376 u106 106),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6744,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3472,(R (R Z7478 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u96 Z803 96),Z4683,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1817,Z5718,Z1817,Z1817⟩,⟨Z2704,Z6940,Z2704,Z2704⟩,⟨Z3722,(R Z7670 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4084 u15 15) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R Z5046 u15 15),Z1157,Z1157⟩,⟨Z2083,(R (R Z6026 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4258 u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R Z5231 u93 93),Z1337,Z1337⟩,⟨Z2276,Z6422,Z2276,Z2276⟩,⟨(R Z3103 u128 128),(R Z7367 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4555 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1637 96),Z5407,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2600,Z6788,Z2600,Z2600⟩,⟨Z3547,(R Z7528 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z899,(R (R Z4904 u15 15) u86 86),Z899,Z899⟩,⟨(R u68 Z1857 68),Z5749,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3783,(R (R Z7704 u64 64) u128 128),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7724 u111 111),(R u1 Z8 1)⟩,⟨(R Z915 u86 86),(R (R Z4912 u15 15) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5758 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z7005,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4097 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,(R Z5053 u15 15),Z1163,Z1163⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6078,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1343 27),Z5261,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R Z2290 u106 106),Z6454,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7387 u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4565 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1646 96),(R (R Z5532 u93 93) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2609,Z6800,Z2609,Z2609⟩,⟨Z3564,Z7550,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R Z7756 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z4938 u15 15) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5787 u106 106),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u53 Z2808 53),Z7042,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4146 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,(R (R Z5104 u86 86) u93 93),Z1198,Z1198⟩,⟨Z2160,Z6162,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z7226 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4379 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1403 27),Z5293,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u109 (R u102 Z2376 102) 109),Z6630,(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,⟨Z3331,Z7424,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z677 14),(R Z4588 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1712,(R Z5553 u93 93),Z1712,Z1712⟩,⟨Z2663,Z6844,Z2663,Z2663⟩,⟨Z3613,Z7589,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R (R Z7793 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4978 u15 15) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5843,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u117 Z2846 117),(R Z7092 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z321,(R Z4187 u86 86),Z321,Z321⟩,⟨(R u121 Z1271 121),(R (R Z5156 u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7275 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4408 u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),(R Z5336 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2472,(R (R Z6710 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3413,(R Z7458 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z756 u111 111),Z4656,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1796,(R Z5580 u93 93),Z1796,Z1796⟩,⟨Z2691,Z6890,Z2691,Z2691⟩,⟨Z3696,Z7641,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4052 u15 15) u86 86),(R Z7834 u111 111),(R u4 Z148 4)⟩,⟨Z1098,(R Z5024 u15 15),Z1098,Z1098⟩,⟨Z2064,Z5966,Z2064,Z2064⟩,⟨(R Z2906 u128 128),Z7133,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4234,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z5189 u86 86),Z1322,Z1322⟩,⟨Z2249,(R Z6338 u111 111),Z2249,Z2249⟩,⟨Z3076,Z7321,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z587 68),Z4536,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1566 27),Z5385,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6759,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3506,(R Z7486 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5724,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,Z6967,Z2713,Z2713⟩,⟨Z3754,(R Z7679 u111 111),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R (R Z7732 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u27 Z935 27),(R (R Z4918 u15 15) u86 86),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u102 Z1962 102),(R Z5770 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,Z7009,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z171 68),(R Z4109 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R Z5066 u86 86),Z1172,Z1172⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6106,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2937 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1348 27),(R Z5268 u106 106),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2294 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3230,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3230,Z3230⟩⟩,⟨⟨(R u14 Z663 14),(R Z4569 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5537 u93 93),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2623,Z6813,Z2623,Z2623⟩,⟨Z3570,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R (R Z7762 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4945 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1978,Z5799,Z1978,Z1978⟩,⟨(R u53 Z2818 53),(R Z7065 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z251 u38 38),(R Z4153 u86 86),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u96 Z1213 96),(R (R Z5109 u86 86) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2191,Z6182,Z2191,Z2191⟩,⟨(R u57 Z2956 57),Z7242,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4385 u93 93),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),Z5300,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2418,Z6654,Z2418,Z2418⟩,⟨Z3351,Z7435,Z3351,Z3351⟩⟩,⟨⟨Z734,Z4599,Z734,Z734⟩,⟨Z1736,(R Z5558 u93 93),Z1736,Z1736⟩,⟨Z2668,(R Z6853 u111 111),Z2668,Z2668⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R (R Z7807 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5007 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5849,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2859,Z7100,Z2859,Z2859⟩⟩,⟨⟨Z328,(R Z4197 u93 93),Z328,Z328⟩,⟨Z1300,(R Z5162 u86 86),Z1300,Z1300⟩,⟨Z2235,Z6286,Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R (R Z7282 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4412 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,Z5366,Z1505,Z1505⟩,⟨(R Z2480 u64 64),Z6722,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3424,Z7466,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z773 14),Z4670,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1803,(R Z5708 u106 106),Z1803,Z1803⟩,⟨Z2695,Z6910,Z2695,Z2695⟩,⟨Z3710,(R (R Z7651 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4058 u15 15),(R (R Z7842 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1134,(R Z5036 u15 15),Z1134,Z1134⟩,⟨(R u102 Z2068 102),Z5990,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2910 u128 128),Z7137,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4241,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5207,Z1328,Z1328⟩,⟨Z2264,Z6354,Z2264,Z2264⟩,⟨Z3093,Z7348,Z3093,Z3093⟩⟩,⟨⟨Z595,Z4541,Z595,Z595⟩,⟨(R u96 Z1588 96),Z5397,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6774,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z7496,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),Z4717,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),Z5737,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z6976,Z2717,Z2717⟩,⟨Z3762,(R (R Z7687 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R Z7738 u111 111),(R u1 Z16 1)⟩,⟨Z956,(R Z4926 u15 15),Z956,Z956⟩,⟨(R u102 Z1966 102),(R Z5775 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7021 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z175,(R Z4120 u15 15),Z175,Z175⟩,⟨Z1177,(R Z5072 u86 86),Z1177,Z1177⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨(R u121 Z2944 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4302,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1355 27),(R Z5274 u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),Z6550,(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7405,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4574 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u1 Z1663 1),(R (R Z5542 u93 93) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R (R Z6828 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3583,Z7574,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R Z7768 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z4968 u15 15) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1988,Z5808,Z1988,Z1988⟩,⟨(R u53 Z2822 53),Z7073,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,(R Z4170 u86 86),Z291,Z291⟩,⟨(R u96 Z1226 96),(R (R Z5114 u86 86) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R Z6222 u111 111),Z2207,Z2207⟩,⟨(R (R Z2998 u106 106) u126 126),Z7250,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z526,(R Z4393 u93 93),Z526,Z526⟩,⟨Z1436,Z5307,Z1436,Z1436⟩,⟨Z2456,(R Z6678 u111 111),Z2456,Z2456⟩,⟨Z3357,(R (R Z7443 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z742,Z4606,Z742,Z742⟩,⟨(R Z1762 u106 106),(R Z5569 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,Z6867,Z2672,Z2672⟩,⟨Z3644,Z7614,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3906,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5012 u15 15) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u38 38),Z5857,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2883 u64 64),(R Z7115 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z333,(R Z4213 u106 106),Z333,Z333⟩,⟨Z1311,(R Z5175 u86 86),Z1311,Z1311⟩,⟨Z2239,Z6302,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4420 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u62 Z1509 62),Z5372,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,⟨Z3430,Z7472,Z3430,Z3430⟩⟩,⟨⟨(R u96 Z792 96),Z4678,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1814,(R Z5713 u106 106),Z1814,Z1814⟩,⟨Z2700,(R (R Z6931 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3718,Z7660,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4080 u15 15),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z159 68)⟩,⟨Z1151,(R Z5041 u15 15),Z1151,Z1151⟩,⟨Z2073,Z6014,Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4250,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R Z5228 u93 93),Z1334,Z1334⟩,⟨Z2273,Z6394,Z2273,Z2273⟩,⟨(R Z3100 u128 128),(R Z7359 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 Z640 109),Z4552,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1633 96),Z5403,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2582,Z6783,Z2582,Z2582⟩,⟨Z3540,Z7512,Z3540,Z3540⟩⟩,⟨⟨Z885,Z4726,Z885,Z885⟩,⟨(R u68 Z1851 68),Z5744,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6985,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3778,(R (R Z7696 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7748,(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z4932 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z1970 102),(R Z5780 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7033 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4124 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5079 u86 86),Z1181,Z1181⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨(R u57 Z2948 57),Z7217,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4311,Z440,Z440⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨(R u62 Z2360 62),(R (R Z6566 u64 64) u128 128),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7414,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4579 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1689 65),(R (R Z5547 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R (R Z6838 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3591,Z7582,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R (R Z7786 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4973 u15 15) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2002,Z5815,Z2002,Z2002⟩,⟨(R u117 Z2836 117),Z7080,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z311,(R Z4177 u86 86),Z311,Z311⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5150 u86 86) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2214,Z6250,Z2214,Z2214⟩,⟨(R u57 Z3002 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4398 u93 93),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R (R Z5330 u93 93) u106 106),Z1450,Z1450⟩,⟨Z2463,(R (R Z6697 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3385,Z7449,Z3385,Z3385⟩⟩,⟨⟨Z752,Z4617,Z752,Z752⟩,⟨Z1787,(R Z5574 u93 93),Z1787,Z1787⟩,⟨Z2681,(R (R Z6877 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3670,(R (R Z7626 u64 64) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3958,(R (R Z7826 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1087,(R (R Z5017 u15 15) u106 106),Z1087,Z1087⟩,⟨(R u102 Z2058 102),Z5865,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2897,Z7123,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),Z4219,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R Z5182 u86 86),Z1316,Z1316⟩,⟨Z2243,Z6322,Z2243,Z2243⟩,⟨Z3072,Z7302,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),Z4528,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5378 u106 106),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6745 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3489,(R Z7480 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u96 Z804 96),Z4689,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2706,(R (R Z6945 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3725,Z7671,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4085 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R Z5047 u15 15),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R Z7160 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4269,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5232 u93 93),Z1338,Z1338⟩,⟨Z2278,Z6430,Z2278,Z2278⟩,⟨(R Z3104 u128 128),(R (R Z7369 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4556 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1638 96),Z5408,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2602,Z6789,Z2602,Z2602⟩,⟨Z3548,(R (R Z7530 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z905,(R (R Z4905 u15 15) u86 86),Z905,Z905⟩,⟨(R u68 Z1859 68),Z5751,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6995,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3784,(R Z7715 u111 111),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R (R Z7726 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z916 u86 86),(R (R Z4914 u15 15) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1887 53),(R Z5760 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2745 117),(R Z7006 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4104 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,(R Z5055 u15 15),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4277,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1344 27),Z5264,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2291 u106 106),(R (R Z6490 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7389 u111 111),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4566 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1649 96),(R Z5533 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2610,(R (R Z6805 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3566,(R (R Z7556 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,Z7757,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4941 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5796,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u53 Z2809 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4148 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5105 u86 86) u93 93) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2161,(R (R Z6165 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7227,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4380 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1404 27),Z5294,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6634,Z2406,Z2406⟩,⟨Z3335,Z7428,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z678 14),Z4595,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1720,(R Z5554 u93 93),Z1720,Z1720⟩,⟨Z2665,(R Z6845 u111 111),Z2665,Z2665⟩,⟨Z3620,Z7592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5002 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2026 u101 101),Z5844,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u117 Z2847 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z322,(R Z4188 u86 86),Z322,Z322⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5158 u86 86),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R (R Z7277 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4409 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),(R Z5337 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2475 u64 64),Z6716,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3415,(R (R Z7460 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z757 u111 111),Z4659,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1797,(R Z5581 u93 93),Z1797,Z1797⟩,⟨Z2692,Z6899,Z2692,Z2692⟩,⟨Z3703,(R (R Z7642 u64 64) u128 128),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4054 u15 15),(R (R Z7836 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1100,(R Z5025 u15 15),Z1100,Z1100⟩,⟨Z2065,Z5970,Z2065,Z2065⟩,⟨(R Z2907 u128 128),(R Z7134 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4237,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z5191 u86 86),Z1325,Z1325⟩,⟨Z2254,Z6342,Z2254,Z2254⟩,⟨Z3086,(R (R Z7331 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z589 68),Z4537,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,Z5386,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z5732,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2714,Z6969,Z2714,Z2714⟩,⟨Z3756,(R (R Z7681 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7733,(R u1 Z13 1)⟩,⟨Z940,(R (R Z4920 u15 15) u86 86),Z940,Z940⟩,⟨(R u102 Z1963 102),(R Z5771 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2754 53),Z7014,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4112 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1173,(R Z5067 u86 86),Z1173,Z1173⟩,⟨Z2137,Z6110,Z2137,Z2137⟩,⟨(R u121 Z2938 121),Z7189,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1349 27),(R Z5270 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u109 Z2328 109),Z6534,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4570 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5538 u93 93),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2634,Z6816,Z2634,Z2634⟩,⟨Z3575,(R (R Z7566 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R (R Z7765 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z4947 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,Z5801,Z1982,Z1982⟩,⟨(R u53 Z2819 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4156 u86 86),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1215,(R (R Z5110 u86 86) u93 93),Z1215,Z1215⟩,⟨Z2194,Z6194,Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z7246,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,(R Z4386 u93 93),Z493,Z493⟩,⟨(R u96 Z1432 96),Z5302,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6662 u111 111),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3352,Z7439,Z3352,Z3352⟩⟩,⟨⟨Z736,Z4600,Z736,Z736⟩,⟨(R u102 Z1739 102),(R Z5566 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2669,(R (R Z6855 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3639,Z7601,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R (R Z7811 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5008 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,Z5851,Z2030,Z2030⟩,⟨Z2878,(R (R Z7106 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z329,(R Z4198 u93 93),Z329,Z329⟩,⟨Z1302,(R Z5164 u86 86),Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R (R Z6290 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3027 121),(R Z7284 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4417 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1506 14),Z5368,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2491,Z6725,Z2491,Z2491⟩,⟨Z3425,(R (R Z7467 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4672,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1805,(R Z5710 u106 106),Z1805,Z1805⟩,⟨Z2697,Z6913,Z2697,Z2697⟩,⟨Z3712,Z7656,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4066 u15 15) u93 93),(R (R Z7845 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1135,(R Z5037 u15 15),Z1135,Z1135⟩,⟨(R u102 Z2070 102),Z6002,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2911 u128 128),(R Z7142 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4242,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R Z5224 u93 93),Z1329,Z1329⟩,⟨Z2266,Z6358,Z2266,Z2266⟩,⟨Z3094,(R Z7350 u111 111),Z3094,Z3094⟩⟩,⟨⟨Z599,Z4544,Z599,Z599⟩,⟨(R u96 Z1589 96),Z5398,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2560,(R Z6776 u111 111),Z2560,Z2560⟩,⟨Z3536,Z7499,Z3536,Z3536⟩⟩,⟨⟨Z859,Z4718,Z859,Z859⟩,⟨(R u4 Z1837 4),Z5740,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2718,Z6978,Z2718,Z2718⟩,⟨Z3763,Z7688,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,Z7739,(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R (R Z4927 u15 15) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1967 102),(R Z5776 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2760 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4121 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z5074 u86 86) u93 93),Z1178,Z1178⟩,⟨Z2147,Z6129,Z2147,Z2147⟩,⟨(R (R u121 Z2945 121) u125 125),Z7205,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1358 27),(R Z5276 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z6554,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨(R Z3237 u61 61),(R Z7408 u111 111),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4576 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u1 Z1666 1),(R (R Z5544 u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z6833,Z2648,Z2648⟩,⟨Z3585,Z7576,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7779 u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4969 u15 15) u93 93) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z5810,Z1990,Z1990⟩,⟨(R u117 Z2833 117),Z7077,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4172 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1228 96),(R Z5139 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,(R (R Z6230 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨Z532,(R Z4394 u93 93),Z532,Z532⟩,⟨(R u96 Z1438 96),Z5309,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2458,Z6682,Z2458,Z2458⟩,⟨Z3359,Z7444,Z3359,Z3359⟩⟩,⟨⟨Z743,Z4609,Z743,Z743⟩,⟨Z1765,(R Z5571 u93 93),Z1765,Z1765⟩,⟨Z2677,(R (R Z6868 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3645,(R (R Z7617 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3934 u106 106),(R Z7820 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5014 u15 15) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2053 u38 38),Z5859,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2891,(R (R Z7117 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1312,(R Z5177 u86 86),Z1312,Z1312⟩,⟨(R Z2240 u111 111),Z6306,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7292 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4513 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5373 u106 106),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6738,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3456,(R (R Z7473 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z793,Z4681,Z793,Z793⟩,⟨Z1815,(R Z5714 u106 106),Z1815,Z1815⟩,⟨Z2701,Z6934,Z2701,Z2701⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4081 u15 15) u106 106),(R (R Z7851 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1155,(R Z5042 u15 15),Z1155,Z1155⟩,⟨Z2076,(R Z6018 u111 111),Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R Z7155 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4251,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R Z5229 u93 93),Z1335,Z1335⟩,⟨Z2274,(R (R Z6398 u64 64) u128 128),Z2274,Z2274⟩,⟨(R Z3101 u128 128),Z7360,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4553 u106 106),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u96 Z1634 96),Z5404,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2585,Z6784,Z2585,Z2585⟩,⟨Z3545,(R (R Z7521 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z888,Z4727,Z888,Z888⟩,⟨(R u68 Z1853 68),Z5746,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6986,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,Z7699,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7749,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z4933 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5782 u106 106),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4126 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5081 u86 86),Z1182,Z1182⟩,⟨Z2157,Z6150,Z2157,Z2157⟩,⟨(R u57 Z2949 57),Z7220,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4312,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u27 Z1396 27),Z5282,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u14 Z2361 14),Z6594,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7421,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4580 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1694 65),(R (R Z5548 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6839,Z2660,Z2660⟩,⟨Z3593,Z7586,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R Z7788 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4974 u15 15) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,Z5838,Z2009,Z2009⟩,⟨(R u117 Z2843 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z315,(R Z4178 u86 86),Z315,Z315⟩,⟨(R u57 Z1242 57),(R (R Z5151 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6254,Z2215,Z2215⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7259,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4402 u93 93),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1461,(R Z5331 u93 93),Z1461,Z1461⟩,⟨Z2465,(R Z6702 u111 111),Z2465,Z2465⟩,⟨Z3386,(R Z7450 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z753 u111 111),Z4618,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1788,(R Z5576 u93 93),Z1788,Z1788⟩,⟨Z2684,(R (R Z6880 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3684,(R (R Z7629 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3963,(R (R Z7829 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1088,(R (R Z5018 u15 15) u106 106),Z1088,Z1088⟩,⟨(R u102 Z2059 102),Z5867,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2898,(R Z7125 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),Z4220,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,(R Z5183 u86 86),Z1317,Z1317⟩,⟨Z2245,Z6326,Z2245,Z2245⟩,⟨(R Z3073 u64 64),(R Z7304 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4529,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u93 93) u126 126),(R Z5379 u106 106),(R (R (R (R Z1551 u78 78) u86 86) u93 93) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u93 93) u126 126)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6746,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z806 u78 78),Z4690,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1822 4),Z5720,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z6957,Z2707,Z2707⟩,⟨Z3727,(R (R Z7672 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4087 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R Z5048 u15 15),Z1160,Z1160⟩,⟨(R u57 Z2091 57),Z6050,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2928 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,Z4270,Z384,Z384⟩,⟨Z1339,(R Z5234 u93 93),Z1339,Z1339⟩,⟨Z2285,(R Z6438 u111 111),Z2285,Z2285⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7380 u111 111),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4562 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1640 96),Z5411,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2606,(R Z6790 u111 111),Z2606,Z2606⟩,⟨Z3550,(R Z7536 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4907 u15 15) u86 86) u93 93),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1860 68),(R Z5754 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z6998 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,(R (R Z7717 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35161 ok35161)
