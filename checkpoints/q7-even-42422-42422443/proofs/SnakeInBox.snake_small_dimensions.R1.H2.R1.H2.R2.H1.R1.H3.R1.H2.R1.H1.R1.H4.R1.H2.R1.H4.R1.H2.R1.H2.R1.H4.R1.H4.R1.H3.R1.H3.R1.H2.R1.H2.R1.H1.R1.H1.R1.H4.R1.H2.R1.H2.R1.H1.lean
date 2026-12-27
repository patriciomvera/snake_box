import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29827 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 13825065036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015844192414) (lf 1022435876628267088) (lf 105015844192414) (lf 105015844192414)) (node (lf 8855486620552901755048) (lf 846777891324133432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 1022395190134030348) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 7969786151448175050766) (lf 7047028805) (lf 7047028805)) (lf 132507192074449)) (node (node (lf 1204243) (lf 737287) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 140754333909014) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 7969822184643240591382) (lf 5839167571) (lf 5839167571)) (lf 1007707)) (node (node (lf 50031738707979) (lf 113261241024556) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 855780692867924016) (lf 1515577) (lf 1515577)) (node (lf 14564335777) (lf 1153024869706203172) (lf 14564335777) (lf 14564335777)) (lf 3277083))) (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1144027563506171982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969377509408) (lf 1153003977374351372) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1958125) (lf 1153025970828460092) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 113260301967438) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 1022435872064864268) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 7674737325460087685134) (lf 5167996995) (lf 5167996995)) (lf 9445818463007429755056)) (node (node (lf 46732801155093) (lf 17046683653) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 792721501991600160) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7231916395095520575514) (lf 48934106488855) (lf 48934106488855)) (lf 1153061709118619838)) (node (node (lf 1319067) (lf 98961684267060) (lf 1319067) (lf 1319067)) (node (lf 833265998702641304) (lf 1022420481854636088) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 13134568226422340206660) (lf 936839988267057190) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3440941))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 1035927981061849222) (lf 1080989262411497556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 1153022669072302092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 891820484667686980) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301739535) (lf 12214255621) (lf 5301739535) (lf 5301739535)) (node (lf 8707709974640019669132) (lf 124804099981326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 6789122476433113088020) (lf 44535523106831) (lf 44535523106831)) (lf 2056371)) (node (node (lf 100615985488019) (lf 117658348077132) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 1022408385884373028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068102) (lf 6936768493214165762080) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178761)) (node (node (lf 1548429) (lf 12214435894) (lf 1548429) (lf 1548429)) (node (lf 105015911276699) (lf 882808887701962812) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 7305757426680649449520) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473719))) (node (node (node (lf 204817) (lf 3539307) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 15301640282) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 7674566188674247294990) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735119) (lf 140751447769168) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 125351037140999) (lf 3288473613) (lf 3288473613)) (node (lf 401449) (lf 1022435872601735188) (lf 401449) (lf 401449)) (node (lf 1071970524325265550) (lf 6493974572352735019030) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986798647)) (node (node (lf 3825475609) (lf 14362591318) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091735) (lf 1022418281623388198) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 8560145022098342395936) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326223)) (node (node (lf 158331889188880) (lf 12482871354) (lf 158331889188880) (lf 158331889188880)) (node (lf 103916332548268) (lf 1022431477373730878) (lf 103916332548268) (lf 103916332548268)) (node (lf 7584161895) (lf 8560172052492199690288) (lf 7584161895) (lf 7584161895)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 14362001484) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358193) (lf 140752723771472) (lf 4228358193) (lf 4228358193)) (node (lf 893027) (lf 1153025970560024632) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3506553) (lf 1646761) (lf 1646761)) (node (lf 33538124898317) (lf 1022405085738827788) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512069) (lf 6936804512115580141582) (lf 13490512069) (lf 13490512069)) (lf 141303419347177)) (node (node (lf 3422773267) (lf 15301640197) (lf 3422773267) (lf 3422773267)) (node (lf 12282405043) (lf 1022413882771505178) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1153024868766679062) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 1270064576834265098) (lf 11543461932) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825655849) (lf 1130511270421233712) (lf 3825655849) (lf 3825655849)) (node (lf 1859683) (lf 7231916401692590342182) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 125358150811726) (lf 1368103) (lf 1368103)) (node (lf 97322144410151951708749891) (lf 1153009474932572172) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1941675) (lf 8560172059089269456956) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 1294341) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 1022398488803180558) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 936826794127523854) (lf 13893198019) (lf 13893198019)) (lf 679987)) (node (node (lf 10182981059645284720644) (lf 1080958479173025836) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11363446580124630417428) (lf 846764697520144416) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232641372183) (lf 792718203121172506) (lf 52232641372183) (lf 52232641372183)) (lf 17249059056)) (node (node (lf 12684845197) (lf 1144013269855010868) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 1022425979412856888) (lf 34638710399003) (lf 34638710399003)) (node (lf 134705812644037) (lf 1153049059096592422) (lf 134705812644037) (lf 134705812644037)) (lf 3359023))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 15435874388) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 7969876222341210996748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315497005) (lf 140750642462788) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 1144014369970962486) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485351) (lf 1022405086275698708) (lf 7449485351) (lf 7449485351)) (node (lf 52232104501263) (lf 7010555462912068419604) (lf 52232104501263) (lf 52232104501263)) (lf 9224480056518695862450)) (node (node (lf 6715326495144419672198) (lf 963883580558852174) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 846766896543399972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 7674638256163890004000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 88521357582479) (lf 1144014369366638646) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150619963546) (lf 936852083230507068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135805324288167) (lf 8560136023695180660784) (lf 135805324288167) (lf 135805324288167)) (lf 3440955))) (node (node (node (lf 598041) (lf 3441009) (lf 598041) (lf 598041)) (node (lf 15637815465) (lf 126459138850916) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 1153011674090078222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114734831)) (node (node (lf 5436219409) (lf 688135) (lf 5436219409) (lf 5436219409)) (node (lf 7583703085) (lf 140754333892628) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 7305658333195195957270) (lf 62127843418129) (lf 62127843418129)) (lf 17114783927)) (node (node (lf 10805780631) (lf 1035953269224816740) (lf 10805780631) (lf 10805780631)) (node (lf 135802102669463) (lf 1022425978204897318) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 891800693458386976) (lf 69825364451415) (lf 69825364451415)) (lf 3277077)) (node (node (lf 10805829785) (lf 113262180548666) (lf 10805829785) (lf 10805829785)) (node (lf 8523341883) (lf 1022425980218163268) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227497) (lf 891809489551409200) (lf 62129454227497) (lf 62129454227497)) (lf 3293509)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 15301640268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228259873) (lf 140752723837016) (lf 4228259873) (lf 4228259873)) (node (lf 909411) (lf 891813887597920312) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 1130500272888872972) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 828740403070435342) (lf 14027399365) (lf 14027399365)) (lf 141303419314353)) (node (node (lf 14161191059) (lf 15435874309) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1022421579353014298) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 936831192174034966) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 14093884496544902529086)) (node (node (lf 12550627475) (lf 131952938975276) (lf 12550627475) (lf 12550627475)) (node (lf 466997) (lf 1130517867491098672) (lf 466997) (lf 466997)) (node (lf 811043) (lf 8560118003799113007142) (lf 811043) (lf 811043)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1026938369496236116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 7231916387398939181068) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 8560262131081817030716) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 11543085061) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 1022408384407977998) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1153040261392826382) (lf 44535388872717) (lf 44535388872717)) (lf 2007267)) (node (node (lf 1237015) (lf 12080889908) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1022424878290599968) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1153022670011826202) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227907)) (node (node (lf 12684894357) (lf 8855464075059188760628) (lf 12684894357) (lf 12684894357)) (node (lf 32439015923739) (lf 1022435875017654328) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003074085041039229092) (lf 7305739412282139934768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 17046683732) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 1153049057351761932) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 8560226107782356140102) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 12483354682) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088564097038) (lf 1022413882368851988) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858300559) (lf 792714904586289172) (lf 114912858300559) (lf 114912858300559)) (lf 1040503)) (node (node (lf 1253401) (lf 13825720398) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1022425978070679588) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 1153018272367902752) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 105014032031895) (lf 12214550582) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094124085) (lf 103360737558588) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 7674701315354766327856) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375425))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 368683) (lf 139653278580836) (lf 368683) (lf 368683)) (node (lf 8486466157489704943750) (lf 747675609777618958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718415)) (node (node (lf 14026940559) (lf 1026938371845161046) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 846759199962005526) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027448521) (lf 7231916392896497319958) (lf 14027448521) (lf 14027448521)) (lf 7986815065)) (node (node (lf 12416393365) (lf 16107421808) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322647) (lf 1044959919260631078) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576329145188270158) (lf 140748226543648) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3211543)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 1044959921273897028) (lf 4228341815) (lf 4228341815)) (node (lf 108807456308923179341512744) (lf 1153035865627951152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 17046683724) (lf 99517413531813) (lf 99517413531813)) (node (lf 3825606689) (lf 5903597691702104670220) (lf 3825606689) (lf 3825606689)) (node (lf 811083) (lf 1153040264211398712) (lf 811083) (lf 811083))) (node (node (lf 5033385995) (lf 3441023) (lf 5033385995) (lf 5033385995)) (node (lf 90673421238059478307651596) (lf 1022421578413490188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 7305793436785970806798) (lf 15638077641) (lf 15638077641)) (lf 9445818464107210014896)) (node (node (lf 14161240211) (lf 16107044869) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 124804905287706) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 6493974574551758274586) (lf 48934106587159) (lf 48934106587159)) (lf 141304358953151)) (node (node (lf 837756402512576650) (lf 819754094268170292) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101717107974297) (lf 140752723509296) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859747) (lf 1153025969352065062) (lf 1859747) (lf 1859747)) (lf 3309863))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 819747502366670982) (lf 131948912263252) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 792710506539778060) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 1153040264614051902) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 98961684070407) (lf 11610988683) (lf 11610988683)) (node (lf 6936768500368374268044) (lf 1022424877082640398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 5903633724897170210836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023635)) (node (node (lf 10256777044238889312262) (lf 12215107638) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973625493) (lf 124805307940896) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1153011675298037792) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 1548449) (lf 131953475846196) (lf 1548449) (lf 1548449)) (node (lf 94905178115550791936065562) (lf 140752723574840) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 8560118009296671146032) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 335879) (lf 3391851) (lf 335879) (lf 335879)) (node (lf 11342766245) (lf 126458199326806) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 675618015739559950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 925807) (lf 140750776680518) (lf 925807) (lf 925807))) (node (node (lf 2214731791) (lf 113258758045774) (lf 2214731791) (lf 2214731791)) (node (lf 11142328850567259275278) (lf 1022421578950361108) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1071971074416656582) (lf 1153024868632461332) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8523800679)) (node (node (lf 5972893719) (lf 1294420) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 124805576376356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 1153022670414479392) (lf 14564384921) (lf 14564384921)) (lf 3162383)) (node (node (lf 855771900802187414) (lf 126456051843126) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665325) (lf 140752723607612) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870067985174806694) (lf 1153025970023153712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 3959775267) (lf 139654083887216) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 7010555459613533536270) (lf 5973286983) (lf 5973286983)) (lf 13577312605488510992464)) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 1022431474689376278) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948553) (lf 792716004097916950) (lf 16174948553) (lf 16174948553)) (lf 206716105719864)) (node (node (lf 14564139161) (lf 100067101294636) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 828759096714264624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2105553) (lf 6789194542823244169252) (lf 2105553) (lf 2105553)) (lf 3326231)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 1022435875957178438) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789388489) (lf 140749300285488) (lf 132506789388489) (lf 132506789388489)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 688204) (lf 1351717) (lf 1351717)) (node (lf 139650796044470) (lf 124808529166416) (lf 139650796044470) (lf 139650796044470)) (node (lf 1049465172316979368) (lf 1153024871048380472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1022398488668962828) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 792711606051405838) (lf 5973352521) (lf 5973352521)) (lf 132507192074417)) (node (node (lf 1543675923) (lf 1106010) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 1022405086678351898) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 828744801116946454) (lf 6107603027) (lf 6107603027)) (lf 1007675)) (node (node (lf 1270046982567772170) (lf 11543412780) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825655861) (lf 1022421580829409328) (lf 3825655861) (lf 3825655861)) (node (lf 17248755873) (lf 7674701308757696561188) (lf 17248755873) (lf 17248755873)) (lf 3178785))) (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 117661569302606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 6493947545257412608012) (lf 1597507) (lf 1597507)) (node (lf 1941731) (lf 7674728343549600366652) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 117658348478550) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 124803965763596) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 7969885230639977381902) (lf 6107537483) (lf 6107537483)) (lf 974947)) (node (node (lf 10182836929063844724740) (lf 17046741118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1022413883174158368) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 7305703371390492999706) (lf 52232641470535) (lf 52232641470535)) (lf 1153061709118554302)) (node (node (lf 10403094669) (lf 12080218164) (lf 10403094669) (lf 10403094669)) (node (lf 101717040758936) (lf 855785090914435128) (lf 101717040758936) (lf 101717040758936)) (node (lf 13134568226422340206628) (lf 1153035864956862502) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457325))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15301640276) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904068) (lf 1153024868095590412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584194605) (lf 8560181070686570725444) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593089371192508422) (lf 12214902838) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488437388) (lf 1044959917650018318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271347279) (lf 7969714097152671875092) (lf 61029271347279) (lf 61029271347279)) (lf 1859795)) (node (node (lf 118208171532435) (lf 1294412) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 1022413883442593828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 7010555469509138186272) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211529)) (node (node (lf 846764701211852940) (lf 8855364996966898057270) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911211163) (lf 1022424880169648188) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563297027211302) (lf 7674692308155511570480) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522871))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 15435874394) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 720654012013346830) (lf 127007486173379) (lf 127007486173379)) (node (lf 1040495) (lf 1153049061915164752) (lf 1040495) (lf 1040495))) (node (node (lf 5435957261) (lf 126452897726548) (lf 5435957261) (lf 5435957261)) (node (lf 401425) (lf 124804502634516) (lf 401425) (lf 401425)) (node (lf 1712209) (lf 6789122477532624715798) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 5972959257) (lf 1144031963700510806) (lf 5972959257) (lf 5972959257)) (node (lf 135802505339063) (lf 846767996055027750) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388194831515674) (lf 1153025968949411872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178773)) (node (node (lf 10805829785) (lf 1144016568389828666) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 1022435875420307518) (lf 1564735) (lf 1564735)) (node (lf 62129454243881) (lf 1153029268558086192) (lf 62129454243881) (lf 62129454243881)) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 737356) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228358177) (lf 124809066037336) (lf 4228358177) (lf 4228358177)) (node (lf 1007725) (lf 1153029269094957112) (lf 1007725) (lf 1007725))) (node (node (lf 7379454317793767374980) (lf 3539321) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1022407284762116108) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 7231952417295469838350) (lf 14027399367) (lf 14027399367)) (lf 132507057856689)) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 1022418280818081818) (lf 12550840499) (lf 12550840499)) (node (lf 117661905731730) (lf 1153029266813255702) (lf 117661905731730) (lf 117661905731730)) (lf 69826975096895)) (node (node (lf 10671579283) (lf 125355869110316) (lf 10671579283) (lf 10671579283)) (node (lf 3825655833) (lf 1022425978875985968) (lf 3825655833) (lf 3825655833)) (node (lf 827491) (lf 7305703377987562766374) (lf 827491) (lf 827491)) (lf 3326241))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 3691323431) (lf 126457662455886) (lf 3691323431) (lf 3691323431)) (node (lf 13356277955) (lf 1153011673955860492) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 1153029269363392572) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 1294469) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1022399588314824718) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 8560226076996030562318) (lf 13893197963) (lf 13893197963)) (lf 13651140118577370775602)) (node (node (lf 12147925139) (lf 11544018988) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 1022420480244023328) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907479) (lf 1153018271965249562) (lf 65427317907479) (lf 65427317907479)) (lf 3162371)) (node (node (lf 1269901) (lf 117659824472116) (lf 1269901) (lf 1269901)) (node (lf 33539064487963) (lf 936849884207251512) (lf 33539064487963) (lf 33539064487963)) (node (lf 134705812644005) (lf 6936804530807277813808) (lf 134705812644005) (lf 134705812644005)) (lf 3408175))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 1144040757645852756) (lf 7046766631) (lf 7046766631)) (node (lf 125357547602052) (lf 8560172032700990390284) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 1153049061109858372) (lf 16175177957) (lf 16175177957))) (node (node (lf 711647915559436422) (lf 12482723845) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 1022407285298987028) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929465414) (lf 7305703368091958116372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 113260301598798) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 1022420480512458788) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7969786161343779700768) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 105014166282391) (lf 8855401025763917086774) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224218816401005428890) (lf 1022431477239513148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608413863) (lf 1153024870511509552) (lf 128108608413863) (lf 128108608413863)) (lf 3473723))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 15637881001) (lf 9371981942711529554020) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 6494001589552452780046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194319)) (node (node (lf 9731956877) (lf 1106004) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672337) (lf 1022401787874983958) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396576851988690042896) (lf 747680007824130070) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577781975)) (node (node (lf 12416393367) (lf 15302115428) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841239) (lf 1022431475763118118) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 936836689732173856) (lf 69825364451407) (lf 69825364451407)) (lf 3293461)) (node (node (lf 10805829777) (lf 963872580610719802) (lf 10805829777) (lf 10805829777)) (node (lf 516151) (lf 1022431477776384068) (lf 516151) (lf 516151)) (node (lf 7047258185) (lf 1153030368069730352) (lf 7047258185) (lf 7047258185)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 1080990361923141708) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094107697) (lf 127558583386206) (lf 4094107697) (lf 4094107697)) (node (lf 1007727) (lf 936849883871707192) (lf 1007727) (lf 1007727))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 1022418279878557708) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270277) (lf 1153022669206519822) (lf 14564270277) (lf 14564270277)) (lf 132506789224625)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1022424877887946778) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1153035863883120662) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 14093884496544902398014)) (node (node (lf 12550627467) (lf 139649520484396) (lf 12550627467) (lf 12550627467)) (node (lf 466985) (lf 1022435874480783408) (lf 466985) (lf 466985)) (node (lf 1876195) (lf 1153022670817132582) (lf 1876195) (lf 1876195)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 1035945568885194836) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161600707) (lf 7305703363693911605260) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 1153040264479834172) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1022418280012775438) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 1044913185855619086) (lf 59928820162573) (lf 59928820162573)) (lf 2007251)) (node (node (lf 10256632912558071889926) (lf 1144013272002838580) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 1022425977802244128) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1153024869035114522) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 1319061) (lf 125356405981236) (lf 1319061) (lf 1319061)) (node (lf 94905178124558541550665770) (lf 972878682836893752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 7674674293757002055728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391797))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 14362034262) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 1153002877996924942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1153035867104346182) (lf 7584211047) (lf 7584211047))) (node (node (lf 927828394254614662) (lf 117656804573260) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661961254) (lf 1022418280415428628) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131405666967751) (lf 1153018271562596372) (lf 131405666967751) (lf 131405666967751)) (lf 974951)) (node (node (lf 1677910037) (lf 1144027565653999694) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 936838889090973732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 6936804522011184791584) (lf 5973385241) (lf 5973385241)) (lf 3260685)) (node (node (lf 105014032031887) (lf 8486529194683838267446) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124077) (lf 1044938474623098940) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394278) (lf 7969849220534656024624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408193))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 3020251171) (lf 131956831289446) (lf 3020251171) (lf 3020251171)) (node (lf 1646665) (lf 1153012773601722382) (lf 1646665) (lf 1646665)) (lf 1974385)) (node (node (lf 10805715085) (lf 1080981567373705302) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011240) (lf 1022420479572934678) (lf 131953275011240) (lf 131953275011240)) (node (lf 16174948559) (lf 7305703369191469744150) (lf 16174948559) (lf 16174948559)) (lf 7986815033)) (node (node (lf 14563877013) (lf 17046945918) (lf 14563877013) (lf 14563877013)) (node (lf 135801968320663) (lf 140752723427366) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777873) (lf 1153049058693939232) (lf 1777873) (lf 1777873)) (lf 3227927)) (node (node (lf 2617548835) (lf 1080966172667232314) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 140752723673156) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789404901) (lf 972874282844225584) (lf 132506789404901) (lf 132506789404901)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 963883575726997582) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441185969646010416) (lf 7674485122781442850828) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811051) (lf 140749837156408) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 1022424876948422668) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 7674728318260832927758) (lf 15638143177) (lf 15638143177)) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 16107217008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1044959918455324698) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 6789122479731647971354) (lf 52232775721031) (lf 52232775721031)) (lf 141304358887615)) (node (node (lf 10805797013) (lf 100067638165556) (lf 10805797013) (lf 10805797013)) (node (lf 833265998702641304) (lf 140749300523056) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3326247))) (node (node (node (lf 565253) (lf 3342687) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 737364) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 1153018271025725452) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023323630321834) (lf 140750239809598) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 12080021509) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 1022425976594284558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 6789077440436839301140) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 100615985504407) (lf 1144014371514466358) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 1044959918857977888) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 6789149504627947126816) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 12684796045) (lf 139650057355316) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 140749837393976) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 65427989127239) (lf 1153022671488221232) (lf 65427989127239) (lf 65427989127239)) (lf 3359031))) (node (node (node (lf 598023) (lf 3441003) (lf 598023) (lf 598023)) (node (lf 11879653543) (lf 131955757547606) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1153003977508569102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735143) (lf 1153049061244076102) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 1080977169192976462) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 1022424877485293588) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 1153035863748902932) (lf 936862535504150670) (lf 936862535504150670)) (lf 8523800663)) (node (node (lf 2214797333) (lf 139648580960340) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091763) (lf 1044959919126413348) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374549144) (lf 7231970441589584003104) (lf 119311374549144) (lf 119311374549144)) (lf 3211535)) (node (node (lf 855771900802187406) (lf 131953610063926) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685107381) (lf 140750105829436) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 7674728336952530599984) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 138001326563388) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 7231916388498450808846) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992432)) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1022435872735952918) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1153018271696814102) (lf 16174948497) (lf 16174948497)) (lf 206716105588792)) (node (node (lf 7969822190145161576596) (lf 9371765739143089799212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 846773493613166640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1712289) (lf 6936768495413189017636) (lf 1712289) (lf 1712289)) (lf 3162395)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866551) (lf 124807858077766) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789388457) (lf 1153049059767681072) (lf 132506789388457) (lf 132506789388457)) (lf 3391821))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 139646433132620) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650796044446) (lf 1044959922079203408) (lf 139650796044446) (lf 139650796044446)) (node (lf 1080992019110232232) (lf 7674701319752812838968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 1022399588180606988) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047094345) (lf 8560081961807954444302) (lf 7047094345) (lf 7047094345)) (lf 141303419363505)) (node (node (lf 1812111379) (lf 1035953267547095140) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 1022408385213284378) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 8560117995003019984918) (lf 6107619411) (lf 6107619411)) (lf 2089211)) (node (node (lf 1270064574753816586) (lf 1144008871808499756) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772813353) (lf 855780694478536752) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248690337) (lf 1153025969217847332) (lf 17248690337) (lf 17248690337)) (lf 3211553))) (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 13825163342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 6493974566855176880140) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 7969876248729490063420) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 10604306522) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 1044959917515800588) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996939) (lf 8560181040999756775438) (lf 5167996939) (lf 5167996939)) (lf 974899)) (node (node (lf 10182981044251920580612) (lf 17046683655) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11363464596172608782372) (lf 828750299010629664) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641470487) (lf 7674638252865355120666) (lf 52232641470487) (lf 52232641470487)) (lf 1148555360443678910)) (node (node (lf 12684845205) (lf 113261777895476) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 1022421581366280248) (lf 101716906541208) (lf 101716906541208)) (node (lf 13134568224772871192612) (lf 1153040263003439142) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506477))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 1144039658134208596) (lf 2751782949) (lf 2751782949)) (node (lf 125907571876035) (lf 1153025967607234572) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 936856480941473860) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365067) (lf 12214255623) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259879) (lf 140752723230734) (lf 4228259879) (lf 4228259879)) (node (lf 52232238784527) (lf 1153009475469443092) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 118209782145171) (lf 139648580960332) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 828752498033885220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 7231916398394055458848) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227913)) (node (node (lf 88521357615255) (lf 113261912113206) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029098) (lf 891816086956720188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777095) (lf 7969840213335401267248) (lf 131407277777095) (lf 131407277777095)) (lf 3359035))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 16107044954) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 1153009475066789902) (lf 127008023044291) (lf 127008023044291)) (node (lf 909391) (lf 140751984640088) (lf 909391) (lf 909391))) (node (node (lf 3288604689) (lf 688133) (lf 3288604689) (lf 3288604689)) (node (lf 925745) (lf 1044959918052671508) (lf 925745) (lf 925745)) (node (lf 62127843434573) (lf 7969714098252183502870) (lf 62127843434573) (lf 62127843434573)) (lf 17114783975)) (node (node (lf 5973155865) (lf 1294426) (lf 5973155865) (lf 5973155865)) (node (lf 101717107859607) (lf 1022420480646676518) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1153029267484344352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 10805829777) (lf 7896134307331279798330) (lf 10805829777) (lf 10805829777)) (node (lf 4228341815) (lf 124807321206846) (lf 4228341815) (lf 4228341815)) (node (lf 7047274569) (lf 7674737344151785357360) (lf 7047274569) (lf 7047274569)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1035953265466703948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325425) (lf 1044959922616074328) (lf 4228325425) (lf 4228325425)) (node (lf 893003) (lf 7674737348549831868472) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1022408384273760268) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 7305739393590442262542) (lf 14564270279) (lf 14564270279)) (lf 141303419347153)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 846761398985261082) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 7674737329858134196246) (lf 48933972369429) (lf 48933972369429)) (lf 69826438225983)) (node (node (lf 10671579275) (lf 126455380754476) (lf 10671579275) (lf 10671579275)) (node (lf 466999) (lf 936845486160740400) (lf 466999) (lf 466999)) (node (lf 843875) (lf 8560081975002093977638) (lf 843875) (lf 843875)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 131955220676686) (lf 6912532515) (lf 6912532515)) (node (lf 13624713411) (lf 6789194529629104635916) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 1153030368875036732) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 1294343) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1022405085873045518) (lf 103915728511117) (lf 103915728511117)) (node (lf 113263322349706) (lf 1153035863346249742) (lf 113263322349706) (lf 113263322349706)) (lf 2023669)) (node (node (lf 12147957909) (lf 1144008873956327468) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 855771896774901792) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 7010591495007622332442) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075)) (node (node (lf 1548443) (lf 12080332852) (lf 1548443) (lf 1548443)) (node (lf 33539064422427) (lf 1022431476971077688) (lf 33539064422427) (lf 33539064422427)) (node (lf 128108474179749) (lf 7010591507102250238000) (lf 128108474179749) (lf 128108474179749)) (lf 3440943))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 16107044948) (lf 3288670245) (lf 3288670245)) (node (lf 125357748953220) (lf 1153035863212032012) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177901) (lf 7969930297422576746566) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600770206283894702214) (lf 12483338298) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228210703) (lf 1022408384810631188) (lf 4228210703) (lf 4228210703)) (node (lf 100949364581849158054887438) (lf 7674638249566820237332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16443539636)) (node (node (lf 7896026202252887867526) (lf 1026933975342153806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 1022421580024102948) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 792721501656055840) (lf 5973401685) (lf 5973401685)) (lf 3178765)) (node (node (lf 105014166282383) (lf 117659958689846) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 972880880249536572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 7231979457584931782704) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 131956697071716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 7305658328797149446158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439)) (node (node (lf 10805715087) (lf 139646903238740) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 1022405086409916438) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540187664) (lf 6789194535126662774806) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16577781943)) (node (node (lf 14563877015) (lf 1144039660281905252) (lf 14563877015) (lf 14563877015)) (node (lf 100617327796375) (lf 1022435873809694758) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 1153035864554209312) (lf 69825364418639) (lf 69825364418639)) (lf 3326229)) (node (node (lf 1319065) (lf 12482936890) (lf 1319065) (lf 1319065)) (node (lf 8523341879) (lf 1022435875822960708) (lf 8523341879) (lf 8523341879)) (node (lf 7047258153) (lf 7969930285327948841008) (lf 7047258153) (lf 7047258153)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 15435874380) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094107681) (lf 17181925470) (lf 4094107681) (lf 4094107681)) (node (lf 909387) (lf 1153035866164822072) (lf 909387) (lf 909387))) (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 846753702403866636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 1153024868229808142) (lf 15638012101) (lf 15638012101)) (lf 141303419117745)) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1022425977399590938) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1044917583902130198) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 14093884496544365527102)) (node (node (lf 102815008776339) (lf 7600878312461798129716) (lf 102815008776339) (lf 102815008776339)) (node (lf 466969) (lf 1044959919931719728) (lf 466969) (lf 466969)) (node (lf 1892579) (lf 8560136018197622521894) (lf 1892579) (lf 1892579)) (lf 3162407))) (node (node (node (lf 106501) (lf 3162463) (lf 106501) (lf 106501)) (node (lf 127005875314855) (lf 14362001492) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161633475) (lf 7674638245168773726220) (lf 14161633475) (lf 14161633475)) (node (lf 1859755) (lf 140750105591868) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 1144008872278605868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 846754801915494414) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386436) (lf 140747018584078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2007219)) (node (node (lf 10256777027746147745798) (lf 837769596852715574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 1022431475360464928) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1153035864151556122) (lf 119311441748119) (lf 119311441748119)) (lf 3293443)) (node (node (lf 12684894349) (lf 8855473082258443518004) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 1044959920468590648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003056068993060733092) (lf 7969822198936891752496) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565))) (node (node (node (lf 139271) (lf 3342697) (lf 139271) (lf 139271)) (node (lf 7046832169) (lf 8486529212276024311894) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 7305586271203111387150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523751535) (lf 972886377472131142) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 131950321729612) (lf 1187857) (lf 1187857)) (node (lf 11142328850567661961230) (lf 846758100450377748) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858267791) (lf 6936804515414115024916) (lf 114912858267791) (lf 114912858267791)) (lf 974935)) (node (node (lf 2214797335) (lf 117658348077140) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 1022431475628900388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 7010591498306157215776) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293453)) (node (node (lf 105014031999119) (lf 125356540198966) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504365) (lf 1044959920737026108) (lf 33539064504365) (lf 33539064504365)) (node (lf 8781695141208057757862) (lf 855780692532379696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440961))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 9372026979807314968678) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 6789194530728616263694) (lf 4899528773) (lf 4899528773)) (lf 62129856913489)) (node (node (lf 11879456909) (lf 14362001413) (lf 11879456909) (lf 11879456909)) (node (lf 131953275011216) (lf 1022424877619511318) (lf 131953275011216) (lf 131953275011216)) (node (lf 14027448465) (lf 7674638250666331865110) (lf 14027448465) (lf 14027448465)) (lf 7047159865)) (node (node (lf 12416458905) (lf 810742496027377708) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 828759095103651888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105561) (lf 6789149506826970382372) (lf 2105561) (lf 2105561)) (lf 3277079)) (node (node (lf 2885984291) (lf 12482986042) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 140750642700356) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404873) (lf 8560262124484747264048) (lf 132506789404873) (lf 132506789404873)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1080977167783460942) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969646010400) (lf 7231790286609372577804) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 614443) (lf 7231979464182001549372) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 1022425976460066828) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 882783598598979598) (lf 1663051) (lf 1663051)) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 16107044871) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 1022407286104293408) (lf 33538930286629) (lf 33538930286629)) (node (lf 65427317923927) (lf 6789194537325686030362) (lf 65427317923927) (lf 65427317923927)) (lf 1153061709118619886)) (node (node (lf 10805797005) (lf 9371765743541136310324) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857256) (lf 140754334122032) (lf 101717040857256) (lf 101717040857256)) (node (lf 59930430971941) (lf 891803991993270310) (lf 59930430971941) (lf 59930430971941)) (lf 3375405))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 8486322021408760414342) (lf 139646433181780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 6936804511016068513804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 1153049060707205182) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 12080685108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 1022431474152505358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 7969669061156398088212) (lf 44535523139599) (lf 44535523139599)) (lf 2056419)) (node (node (lf 118208171548823) (lf 12483543098) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 140748226584608) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1153012774809681952) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 1220749) (lf 102266795671606) (lf 1220749) (lf 1220749)) (node (lf 105016045559963) (lf 855787289937690684) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273252903) (lf 7010609521500759752752) (lf 57731273252903) (lf 57731273252903)) (lf 3408183))) (node (node (node (lf 139269) (lf 3457387) (lf 139269) (lf 139269)) (node (lf 12416524455) (lf 139652339056726) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 6493974567954688507918) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927759) (lf 972891875030270032) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 401453) (lf 1022425976996937748) (lf 401453) (lf 401453)) (node (lf 1071971074416656526) (lf 140747421237268) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8523800631)) (node (node (lf 3825410069) (lf 117658348109910) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 140752723410980) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1153024869437767712) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 855771900802154638) (lf 9372026953419035902006) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685107373) (lf 140754334220348) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243941) (lf 7969876242132420296752) (lf 62129454243941) (lf 62129454243941)) (lf 3359043))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 127558583541864) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 7305703364793423233038) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510795824)) (node (node (lf 14027202705) (lf 131950455947354) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 124804636852246) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 7305739397988488773654) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1693418338057388088)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1022420481317765168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105505) (lf 7674638258362913259556) (lf 2105505) (lf 2105505)) (lf 3195163)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 1044959921408114758) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110461640) (lf 7010609525898806263864) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 1035945568885194828) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650796011678) (lf 140751447810128) (lf 139650796011678) (lf 139650796011678)) (node (lf 1080992018976014504) (lf 7969849224932702535736) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 1022401787203895308) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 1153018271159943182) (lf 7047159881) (lf 7047159881)) (lf 132507191877809)) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 792718203456716826) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 1153022669743390742) (lf 14430134467) (lf 14430134467)) (lf 2056379)) (node (node (lf 1270064576834265106) (lf 117659287601196) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825655861) (lf 1022424879364341808) (lf 3825655861) (lf 3825655861)) (node (lf 140751985574048) (lf 6789194543922755797030) (lf 140751985574048) (lf 140751985574048)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3342681) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 8486529207877977800782) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5033746499) (lf 7674566187574735667212) (lf 5033746499) (lf 5033746499)) (node (lf 1941707) (lf 882808887366418492) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 131951999639664) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 140752723214348) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1153030365788028942) (lf 6107553867) (lf 6107553867)) (lf 811059)) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363464596172608782356) (lf 1022418281220735008) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65427317907527) (lf 7969786158045244817434) (lf 65427317907527) (lf 65427317907527)) (lf 17249067249)) (node (node (lf 1269909) (lf 12080283700) (lf 1269909) (lf 1269909)) (node (lf 1531963) (lf 1022424879901212728) (lf 1531963) (lf 1531963)) (node (lf 130307766132933) (lf 140748629196838) (lf 130307766132933) (lf 130307766132933)) (lf 3522861))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 1080990361923141716) (lf 3288670247) (lf 3288670247)) (node (lf 109964384813188) (lf 7674728317161321299980) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693613) (lf 8560226106682844512324) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124972175) (lf 12214919222) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288653839) (lf 140754333843470) (lf 3288653839) (lf 3288653839)) (node (lf 52232104534031) (lf 6789194534027151147028) (lf 52232104534031) (lf 52232104534031)) (lf 1728691)) (node (node (lf 118209782210711) (lf 113260301549646) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 1022418281489170468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270018969750) (lf 7305703374689027883040) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3260681)) (node (node (lf 105014166282395) (lf 12214501430) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 1022425979681292348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 846773493277622320) (lf 131407277777063) (lf 131407277777063)) (lf 3391803))) (node (node (node (lf 335897) (lf 3408241) (lf 335897) (lf 335897)) (node (lf 12416589993) (lf 17046683738) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 7674584203072756809742) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 140753058463838) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 1089620) (lf 5436088337) (lf 5436088337)) (node (lf 3288702993) (lf 140752723279892) (lf 3288702993) (lf 3288702993)) (node (lf 62127843418185) (lf 1153009475603660822) (lf 62127843418185) (lf 62127843418185)) (lf 17114783959)) (node (node (lf 10268893333) (lf 139648580960346) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1022424878693253158) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 7674737335355692335136) (lf 52232909938767) (lf 52232909938767)) (lf 3227925)) (node (node (lf 1319071) (lf 8855364999165921312826) (lf 1319071) (lf 1319071)) (node (lf 516155) (lf 1044959920871243838) (lf 516155) (lf 516155)) (node (lf 7584161893) (lf 7969885249331675054128) (lf 7584161893) (lf 7584161893)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1080989262411497548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325409) (lf 140751984681048) (lf 4228325409) (lf 4228325409)) (node (lf 892971) (lf 7969885253729721565240) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 1022413881831981068) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 7674674275065304383502) (lf 15638012103) (lf 15638012103)) (lf 141303419347121)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1022420479841370138) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 891795195900248086) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902529118)) (node (node (lf 12550660251) (lf 9371981911925203976236) (lf 12550660251) (lf 12550660251)) (node (lf 3825655849) (lf 1022431476434206768) (lf 3825655849) (lf 3825655849)) (node (lf 811075) (lf 1153018272770555942) (lf 811075) (lf 811075)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 139651802185806) (lf 6912663591) (lf 6912663591)) (node (lf 14161584323) (lf 7010555458514021908492) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 1153035866433257532) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 1294471) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812916909) (lf 1022407284896333838) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921869) (lf 972855591146553358) (lf 44535388921869) (lf 44535388921869)) (lf 2056437)) (node (node (lf 810731505810817156) (lf 819754098831573044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 1022421579755667488) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 828747000140202010) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 10805747853) (lf 8486529193584326639668) (lf 10805747853) (lf 10805747853)) (node (lf 34638576115739) (lf 972878681226281016) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003074085041039229124) (lf 7231952435987167510576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1144046255204073556) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 140746884366348) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 936857580453101638) (lf 15906676909) (lf 15906676909))) (node (node (lf 927820697673220230) (lf 12482723847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228177935) (lf 792714904921833492) (lf 4228177935) (lf 4228177935)) (node (lf 114912858300615) (lf 7969786154746709934100) (lf 114912858300615) (lf 114912858300615)) (lf 2023543)) (node (node (lf 7896026205551489900678) (lf 1035941174596911182) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307680295) (lf 1022424878559035428) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 8560081971703559094304) (lf 5973401673) (lf 5973401673)) (lf 3195149)) (node (node (lf 87421577519247) (lf 1080963973643976758) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 1022435875286089788) (lf 1548349) (lf 1548349)) (node (lf 135805189808295) (lf 7305766433879904206896) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 1187975) (lf 3539313) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 9372026978707803340900) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 7674593210272011567118) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911055)) (node (node (lf 11879456911) (lf 1026938369496236039) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 1022408384944848918) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 6936768487716607623190) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577650871)) (node (node (lf 10805780629) (lf 15436333158) (lf 10805780629) (lf 10805780629)) (node (lf 105015642742935) (lf 124805710594086) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312102422495310) (lf 1153040262600785952) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3162391)) (node (node (lf 1319057) (lf 1144016568389894202) (lf 1319057) (lf 1319057)) (node (lf 1040447) (lf 124807723860036) (lf 1040447) (lf 1040447)) (node (lf 7584161833) (lf 936845485825196080) (lf 7584161833) (lf 7584161833)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 16107044940) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094042145) (lf 140753059471464) (lf 4094042145) (lf 4094042145)) (node (lf 909355) (lf 972878680890736696) (lf 909355) (lf 909355))) (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (node (lf 90673421238059478307651620) (lf 1022420478901846028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 1153025967741452302) (lf 14564335817) (lf 14564335817)) (lf 9445818464107210014928)) (node (node (lf 14161207443) (lf 1144040758250029158) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1022431474957811738) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 140747555454998) (lf 1761367) (lf 1761367)) (lf 115457101795695841518534718)) (node (node (lf 102815008776331) (lf 819754093865517108) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717107974313) (lf 140749300326448) (lf 101717107974313) (lf 101717107974313)) (node (lf 1859779) (lf 1153024869840420902) (lf 1859779) (lf 1859779)) (lf 3211559))) (node (node (node (lf 172037) (lf 3277151) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 1144031961552699476) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 7969786150348663422988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056363) (lf 1153049060572987452) (lf 2056363) (lf 2056363))) (node (node (lf 9731940491) (lf 1144008872412823596) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884109) (lf 1022420479036063758) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 1153049057485979662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023651)) (node (node (lf 84023517546404981246148614) (lf 1080963976731164726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859493557) (lf 1022435873407041568) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 1153049058291286042) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 1319053) (lf 126455917625396) (lf 1319053) (lf 1319053)) (node (lf 94905178124558541550600218) (lf 140749837197368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074083391570215076) (lf 828759094768107568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717))) (node (node (node (lf 204807) (lf 3359083) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 125358687682646) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 7674521152677973508110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 1044943972181196870) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 113258623828046) (lf 1140973581) (lf 1140973581)) (node (lf 11142328850567661928462) (lf 1022420479438716948) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405666967695) (lf 1153022669609173012) (lf 131405666967695) (lf 131405666967695)) (lf 974903)) (node (node (lf 3825410071) (lf 10603937876) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 936838890701586468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 7674674284960909033504) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 720663361889681550) (lf 8855473083357955145782) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094074925) (lf 140750105632828) (lf 4094074925) (lf 4094074925)) (node (lf 9076843046387410583718) (lf 8560145030894435418160) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473729))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 483371) (lf 139653412798566) (lf 483371) (lf 483371)) (node (lf 5436416071) (lf 6936768483318561112078) (lf 5436416071) (lf 5436416071)) (lf 62129454063665)) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 131953274978448) (lf 1022425977131155478) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178595473) (lf 7969786155846221561878) (lf 132505178595473) (lf 132505178595473)) (lf 206716105719896)) (node (node (lf 14563942553) (lf 98967589650476) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 1022418282294476848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777825) (lf 7674593222366639472676) (lf 1777825) (lf 1777825)) (lf 3293463)) (node (node (lf 11208532131) (lf 8486529196882861523002) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 1022431477910601798) (lf 8523341879) (lf 8523341879)) (node (lf 132506789404841) (lf 1153040263674527792) (lf 132506789404841) (lf 132506789404841)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 13825114190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969645944864) (lf 6493929530858903093260) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 109412288176133264657432618) (lf 8560145037491505184828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 1022431474018287628) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 1153029266276384782) (lf 5302231115) (lf 5302231115)) (lf 9445818464106941382832)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286613) (lf 1022408385615937568) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 7010555466210603302938) (lf 52232775720983) (lf 52232775720983)) (lf 9445881521099734106302)) (node (node (lf 12684894363) (lf 102266661453876) (lf 12684894363) (lf 12684894363)) (node (lf 101717040857240) (lf 846777891659677752) (lf 101717040857240) (lf 101717040857240)) (node (lf 57731139018789) (lf 1153030367398641702) (lf 57731139018789) (lf 57731139018789)) (lf 3391789))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 1035927981128999046) (lf 1035953265466703956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681079912863791333380) (lf 7231952416195958210572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194661) (lf 7674737355146901635140) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 12080701492) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1022435872199081998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 6493974571253223391252) (lf 52232238784583) (lf 52232238784583)) (lf 2056403)) (node (node (lf 118209782161559) (lf 1144016570537721914) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 140752723378208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 6789194540624220913696) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 1548437) (lf 9371783759039157452854) (lf 1548437) (lf 1548437)) (node (lf 103916399648939) (lf 1022421581634715708) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798918) (lf 7231970450385677025328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567))) (node (node (node (lf 204805) (lf 3506539) (lf 204805) (lf 204805)) (node (lf 15637749927) (lf 1035953265466703962) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 7305631307199385174030) (lf 127008023060679) (lf 127008023060679)) (node (lf 909415) (lf 1044949469739335760) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 117656804573268) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 1022431474555158548) (lf 7583703085) (lf 7583703085)) (node (lf 1071971074416623758) (lf 1153049057888632852) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7986798679)) (node (node (lf 5972893717) (lf 1026938373388664918) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091751) (lf 1022413883576811558) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 7674701306558673305632) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260687)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 1022424880303865918) (lf 12685058221) (lf 12685058221)) (node (lf 7047274597) (lf 882802290296651824) (lf 7047274597) (lf 7047274597)) (lf 3490115))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 17181925475) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 7674638246268285353998) (lf 5973286981) (lf 5973286981)) (lf 141303419363561)) (node (node (lf 7674638256168252850316) (lf 737285) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 1044959918186889238) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 7674674279463350894614) (lf 1728595) (lf 1728595)) (lf 1040507)) (node (node (lf 50031738707987) (lf 11543347244) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 1130506872374657072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248755921) (lf 1153018272636338212) (lf 17248755921) (lf 17248755921)) (lf 3244315)) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833759) (lf 140752723689542) (lf 140200551833759) (lf 140200551833759)) (node (lf 1080992019110461608) (lf 7674692312553558081592) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9416e89909fab11b42cb84330d913f4e364811b01553f4631a828305021b247e7c5070a1200ca055c6350c6602ac7794fcd9aba380c20c8dca9f97196c2e044cf899e10c42354fc98e021c0c4fa4fc78c8e082c14b4fc58e021bfc5334fc380a6150a7e0c58b0b1a29a26cccc97058e36627dfc27d07ba067415f4fbd895603240554fbb80e6008c1114f99809e01441bf47cd8f9a1f6c7cc4fb9912620fa7dbc58d0cbe1b8411785c09f6b3b7c16947a390da1e8a7d9c4a71cdd3ec633584f309bd3ebe735841c9f5b1dec0c14fab84ee3b4273ec2771cf90a7e14f863a9f5308a416d82d29f4f19ac279869c9f4b199c34c4fa387f63dfa7d0c5050ad21582404c86d10113e7e2b4870e9f3b14cc3644f9584163e527cdc2ff06493e6644f8f009e673ccc7c84f83807a01047c1484586160f6c1a347b7908a21b43db4f9784ea0f4c7684f958b16191c16e827107ae168c14b8843110a1e827c9c7b106493dde16e8f769f230bf41c183529f1f18c434e47d98fb21aac3ed887a9f1b1ebc3e54f8b87fe22aa3d4c8950f513e261228b709ed33da40364f8780da3da405a4f858cd613cc34b4f8384fa3dd27c0c07700f60bc27bfc6690e3d3df601e80410d3218c415e4f7b8cce174a7bcc7c50fa13dde13882d2909f213c44288069eeb0f741604f7390da2112396c0450e593dc632d85be8e8b21f43a2806c9edf204c0f087cf0f153d262768f4900d93d2e0368f4b04193db60b5808a9ed720843b7c88d0edd3d460ba8f5090e7224443986aa8e8f1d1c0364f5d83c23d743b94765911e1d927b4cf570e853d9e08181348e9f05b40a4418983121d3a7b2c4fb01153d8e17f830113353d861aa88990f7f22143df4875910a21d435547b391221eca7afc7830eb322343ac482390463d7643e878694473d745118a529ebb15a42b68a249eb70fa41f689bc9eb320347abc88f0e9d3d560a3837a9ea705dc7a8c0f901153d3e07d808a9e9b02ec15f4f4b8f1e1d0a3a3c747024a218c3b44f498e8a21f44074f4785de022a7a2c26705e13d0e078808a9e8339ac20d4f3f82f2022a511c56b14453cf60c78e7787ba39da79dc7cd0fb620ca79cc7050dca19b438f481f910a207a402c65709ca187c40284ca90af187c42b889510ca3bda79bc0fd01153cd63ed87cc9e671f04428c86d10a13cc616e82d48e231bfc38886a507653cbe312862107fe39a2768c70307ca3b42401c89510053b5e2c68ed69e5b11442df4f2b8bba19ea794c26707493c9e16e841e9e4b12540454f2383c2060c3c1877b911a1dea760c78910b33b04036480590b22244402452f8a0a14ba790c5cb0c05217642e861e9e3f19a438e4f1d8dce1c7278dc4511cb13c66272867c9e2f063c7874829912a20a238ac6ff0e293c5633087149e2719a43914f118dba1c4a769c70706223b4a787c70706220fe41e34f0d8e0e0ff439242f584d20bc2179c2f501020bca785c0bf09b9151e377814706fd150e2a386b90a853c263318f078dfe1b741fb87109e0b19ac31d4f03895612a40194f018dfe1b6432d87108b8716342e14eff8b2a19bc23386eb0bb13bf612f82590b611cfe39f88570c3d3bee30f82d310b222443d548318b2a166411d473b8e7620c277cc89110551ce638784358e7220aa08cc6c9015302a421a811900653bde174867a9deb3b7444c4ef38b2e16640194ef18dfe0fbc38a47ff90da1ffa396c72d0eb2030a1c5c38b06ae05542104eef91262192776c6431db219ec3d4889510c93bae32a8ee98dfe1c42773c5930c9e3a9a772c2df0cf93b8e377814706f13b8636385489dbf1eb476ec885109d3b6e13b82d29db309c416f82d2873f0e7c30f4ed788a2170a76ac61f105e21b442e4ed387f20f12768c30107653b3e13b830107751c3e37f870e9d9b138c33c4ecb82f20e92764c27705ca0b4a3d7c86d0f5d3b1e3d7886d11353b1606980d1004e01fc0a54ec3821604ba11cc05104713b0643187469d7f0c54364811706f13af6215846a8b8f01442e3823a8693010412c81f704450cfe19f86b506913aee028825b04713ae61b183a29d6f1d940c4c88f0f09061e0c4800f030d043e088810f0d913ad618583c49d670524377814a9d631aec36385409d5f00fc0b8808a9d47172c2478ea28b9b16542e6863a9d5b07dc1104eab80a209ec11d4ea984b6096415d4ea78e0e09f431d4ea380a23a8a752c05104ba022a751c23d006211b2750c053091e022a6b9cd730cee35b274fc2ad05f13a762ca87050dca1b2274dc19b033e0d1a74cc1af036a0d1a74bc6910746021c302478f911e1e3a008c2591d2d00060088001041a191c1084e9780a207dc11e4e9580a2096c11f47ed911a1fb2749c27d058206ac1e54e918932022a747c6090c1e1aac1d98875110a1f223e2c8950f893a3637f83010dba0eec73f87108e731ce444b4e8b88c200ca744c21d057939ee2c586471cf53a1e0a385449d0b0c2c1a345af8b2616ba741c77310fa1d72740c6ef0d911cf639e87d89cff225c3e3c8910f8d39f617f83b29cf7082c2d24e79892a181273bc27d079139d637f866304e21c44739c61f112e0e7e4488858873b0e7c042839c9ce30e4437d4e6f8e02140c2af4e6d85ba198c1f7841b0e2239ae3e88893912a224a734c6e90e4917fe03f808505f117f62fe80890bfd) (ReplayFast.packedGroup 6 0x19bc37584670ba1420e24d8606a1030bf443a507f8cc61c5283ec6d310e941ee36586c8a0c30fec18886e920c21c7a2d1c5df0b4541e62818560a0ef10ec2d25075843a0d1a839c40720e30f6c82a506f84c20bda836c38d0df541ae516846714e541a6781863a9fdf1b2c7f750679fa20f2a822c7210e461aec82250278cde409a832c6cb0b5d418e30c855ea0c318c41e681ad0789417e04d8032a0bb1534288505b82ce052282cc21d0b61415e11782d2a0ab0c2c1e34e978cca3a5a829c5db0ba5414642186faa09f1d143ae504d8c720afa1dac3010769412e0b6814e8f731ee4355504984ba08fa823c6ad0d6a1c7c822c6310789046638d871902323a9a821c2dd083541060ba83a2a07f0f6415f503d86160d0a7fec3dd1ff940ee0b48148a013140480450398eca1d0281bc21d0c9e16da81ac3d304ea0eda819c8430f9140c618586c8a05f0e44193502d8e762274389502b814a034a814c27d1d69409e23384d8a04b10bc22350238dca19b438e50218fb6203a80fc5db089e174280ec5db2037152c37b4839907217c280cc1fb043d405e2158468a02b10ec28884b50ffe206a809c5050a9a3cb2808c1ab01fd403e12f8238a01b3be42af500b887a1fac03650098a9a14b2803c8910dee4016408887ea0071cec42f4f2d88763cb2800c0a301953ffe2ef86f89ffb09f41e54ffb84d618127fcc3db07953fde296881f10593fd612587449fe7028c0694ff18bbe3bb63228eec9e5b3cb47374fef843a0d027f6c8971df239ba7f5c7e308793fa601580ca9fcf1dbc39b4fe5814603327f1c5a11fc314447edc81d108d3f2e07880d09f4719c478e4fa1887639227c3c4a30abd3dc622785be9ecf09a43004f51894e157a796c511103220b2788c11302913bb621d85a09db3164c2d785b30d5e1b2c130863b053a087a767c2690c093b16338871c900f201c40f852c9d3f03bc0684e9784e2217226dc62f09b53a4e215846c9d1f1cac39b4e8d8a9a1bda737c4a31cdd3a1e01a8f86900b127c4024e7d8e0e3a4a736c04d1fb50b7e16f8eec8c17182c74748958dfe39b2448c6df1e59223e1338e96911b0fcc74648858b1a3f2a441c6ef1d0d21f63828fa290f71c0c73e4879808e3d9a43bc58d1ee121c61338f5090db1bfc7d0486b8cb23b62431c04f1d8921861f88ece90971bfc788484181ea3a7a1dbc703076d16862c585a0824700dc09145bf8b1a16fa107c039041d084601c8210841b00e4106443f807610fa21ec03b0879110601d8440816700d405940af806a02ba058c035016102d601a80b4826f011c09b4135808e04d209cc047027104ce0238132824f00dc09340c3808a030a118c049046104a601b8128888700ec2214125806e049222ac04b08a9115e025845688a7012c229445b8096116a22cc04b08b11c4e37f87128b8316342e0479f91221e7a3fdc8910ff5205e4488816907b224442047df912a1f7a3a4c8950e91204644a884a8f7722543dd473390c61cca3f3c8630fcd1e4643187908ea7218c3a9475f90c61d7a3f9c86310211fc643187f28e6321f439847e590fa1f923b9c87d0ee51d9e43e87668fb721f43f847c38fb61f0a3dcc7db0f711e9e3ed87a6885320f4214481d907a2072400c83d10012176436885c90ab21b44354843910a220a3dac8850f69206644288189077221442147cf8f9e20ea3f5c7cf0fd5214e3e78854904f1f3c41348138f9e204a3fbc7cf0fed20e641c88528f3320e43cc479390721e4a397c88f0e5d1f8e44787e28efb223c3be472b911a1caa41ac88d10691e5644687948d5721ec355485f90f21aaa42dc8770d551f7e43886aa8c3f218430f47dd90be187a3a5c85b0c3d10a63ef84288e931f74214406d8e9601b23a1c74900d91d063a1806c8e6f1d0403640198e6e0062399c73300311cd639a80188e631cc400c472f8e5e0062415c43b0c8a12e405682c1040616922b2c897112220ac2b24f158dfe3c521d9c70307650eee38183ba876b1c0c1da43b98e060ee238bc6ff0e2d159638085648abf1c042af45618e0215822b1c7010ac5168e2c585a28b4b162c2d244cf80a6133a3a7c04f0e9d3dfe3828f7e9ef716547bd4e778e0e39da79ec7071e793c4e3828f129e3f1c1478f4f1d8e0a3c72759c04f1d65171e12d85c69fbf096411c4efd8b263bf2761c03f1d853af60298ebc9d6b1c1c75a4ead84b23ab2751c25f1d4508ee028823a847b014411e424180a20902236c05308d911c6029847088d7014c235446980a611a2237c05308dd1c8638287208e3f1c1438f47238e0a1c8a38ec7050e391c9638287249cd31c14734423f80a208fa110c04104410f3638383cc8403166410044378b2e10da067c04d019d034e02680d28bb316542ec414b809e052a0a6c04f0299053e027814e81a3013406840cb809a032a066c04d019902f601e80bc825f00fc0974149809e05222d8c5930b6116d62c985b48baf16542eb45d58b2a17522e9c5950ba517462ca85d0843f010410f42278082089a111c041044508960208224888f010c223444b8086112a224c04308911136021844c878b1c1c1e243c78e0e0f1a1e4c70707910f2e38383ca8b67164c2d945b78b2616da7ddc0411f7520c6028883098570a3c1458c2a8e571cac00c4fdd897613b27edc0cb014a3f66053863a9faf)) (q (ReplayFast.packedGroup 6 0x143c28b800900ae016c18d8127104f1db441385549e4323840258ca703fe14e46588115009231cc761833d0d96324c75fc6f5196e325e12f8f20958f10ac22448e18096329c0ff85391962145c0248c7308be123c2458489002232dc64f8c690b3e20942878c530366161a412c00d00ae016c2aa84410fce20920ffc04918e6012c6538ea3196e2b1c65881ff010e022437a83a3192507fe5638cb10096329c0248c731d4632dc470814d02d607fa470c115005e042c6298c650d96112464f850f11c21bd42cf8c93067631a2632c04918e6450c0ff4ac78096329c0b68116822b012c65381150b9f05b429c8117891a156a08ac11718ca05a4658804918e6012c6538ac7158a3afc08a85cb0b9e32dc8ab81490396325c860904103ff1bd46494115809231cc0258ca7158e2b140ff802f005a045411e853f011211b20ffc169009231cc0258ca7158e2b140a681490a7e072c0ff8c97047a430612d825d190e10346494ebf809231cc0258ca7158e2b141b7837306da0d9475f86c90a7e4252477c6f5196d045e0248c730096329c5638ac503be430429f88ef022e0dbc1b28c97081e324a08bc04b194e2b148608ac7009231cc2e786c90866455c29f81df022e05346498087083211a42c38c8709e6425a29fc53d0a7e1b22860c04918e6471c1b681ff2392430464951c988323aec64351c784b60974643841919253a4e3c287650245045e0b59143029a0c3c08b86c891df32c40248c730096329c5638e93193e471c0088ea318d216d465b859f11c2153447751c7809e0dcc1b68fd50916161a8e2c25d04793b0e0b38ec2a38707dc10f51c186221bb41bc43c5862e0a041e2500f8bb2403c2e851bf8b6e09942d7505187da212c1c69051113146f61fd8e68a30710ec8c151bb84d605d41d2515d8dba3ba2350d15d10fd1a7e35086210d3d22462c68890a37305a40a551b78ce23c328dac2fd0dc61f7a8d9cdd50816371a6afc467210a46c42a485d90e9e097c01682389aaf35246af840d1aad401e32b858d0bc2401a0a7c16b029d46c623386eb0a813e7e36d8f9ea35f08ec1bb51ad84c20bc28d5c4672353051c2a151a78dee40142df51a5861e043c1a351a39dd2185c1d951a18f6a210c43a83270a1a1bea8cfcef7233b1be48cdc84310d13e6e1c88f9aa333219433d519786220f1277bc6431ded46562f3867aa32717cc333869683d307a42ac8586a32319a478e518f8dea14428c6c73f0f39462e42e885aa16742cc77447b9a1ea0bf43dc5189a04a111c2158540a30f3dcc4175185a30212e28c1c5a1096a46064008846a2ff1254226517d85fa1f7a8bdc65522f30fa487f5177871a0f947cb91759ef2106a8b9c7050dd245c618486c8a2df09d41d9516d8dda1b228b5c6bb0681457e8af889aa2d3087432782baa2cf20f443350e1a1c222628b2c5e70b41458e41e8880a2c30c3c0958342a2bf215433d515d91261c3a82cc64f20b1456e190820ca2b305348abc117022a1b228aac4530ec31fdc3b0515380524546076914f8392032a8a6c16d0a72052a8a5c103024d45260738f6f09d5451e18b8281079545163c381e0a28705ac12e8365074145063b78132a27f00d407187368b4f169c224513d82ea03b4792513b867204ba89cc49b0c0616dc30291378c96180a89ac5750ae61a72899c6cb0b6d137e3fb877889b7136c26f51318cda1c924dfc3ef07ce0fac4df512f8fd61d5a896c089216d425e0429096a2570a1c1795127a24e0492894c48f08dd449e3f5876ca24b1f4420e472d812a1cb2891c47b0e89448604482f69dc31bbc0a38ee10a8d0df642a87d686eb0df435d8374a23f057c0818521026d4476012808aa1cf03ac873511b8206049288cc1fb04451dae2d582228eab01a4032806b041a1e4c3b58755001f048c00780aea22f16b42245115820a0492052c0a5019d444e3b887650249444608181250ec61dbc43c510f8422443611887950f19442e3c9876aa2130d340f98230a20b023c882475b9eae1d6a883c123214204d2882c0c30eb63d5c05840cd813603ac066471191261f1438851038fa61f443e388930e21440636286b706f543fe38190fd10ba1f2c44d8710a1fb1a8c35390fb9dd239fc1d94e8b9f9e42f42a081431d1543e61308222a1ef098c11050f585fa0e0c1924f2580863c92879c48301ce3d22878c5ad089943ae38390eb21df267c876c3d312ed43ae38390e987ae0f444be50e7813602f2872c0c70809438e28888171101438642186f8a1bf14142808a3aa1bb1b5c36a89cca1b71f7c43f50d986c60d7c7bd50d7820e04ca86ac0db01b23522869c171066a0e92868c0950185433e07380dd18b94336241847d1bb9432e0b88346a1930d2c1d150c786c2053a862c5050a0228f2861c361218305ac1d150bf80fe032a85ecfcf0a8942ee36c8f011dea21da85cc27705a942de04383a29d27122474950b58db23c047ff90b390862262858c1f3041942be1548220a15b03bc17850ab87a6261a854c169029d429e07680d0a14b19bc11b85d8a147048c850c7650ee1427e1288858a13b0f1c1e486bb0c621c7a84dc64520ed42663a98768a12f01fc17b50958866142a849c4a30971424607184ef1eb202ca847c113029542361c182fd06a9422e13e83dd0789422637483fb0e3d421e31883cca10b) (ReplayFast.packedGroup 6 0x14ec0a652c590e61ef41a952c3890603a439b529d892e156a935cffd05e144be1e8929c8887125493540b581c612c4221912f01694b060e79000a57f146c25f8452a57b1bac2eb52bb808e05643a25065843e419411052b98496167c95bc1f3041d3f6607780cf014a3f6295ac5cb08d54ace31384dca1e3125487852b184ce425c1d152af8b5a088a88ec4fb223a111a956c64d0d354aae01d87e50e8a003421e52a981de4002953c6210c620aea952c0f1019d3a4607b80bc8b8b09a474844d38b8a134c23552a39dfa08ea950c30d00654a7e215884ca53b0bfc91291d7064d3d3e0b48f4ea0631c1c818517787a645da94dcffd1d4e4a660c981911de54a5e24f84b4a52b165c2ca86c30d6e15044b3c48b08d5258e4b189530ace259a949c65905a94a464dd897313be27fc947c3f920e14a362c686530e7d401e44f87149cbb08541004e558dbe1534803488d84ee2232657ccaf1cba130472a4d7b841635ea509c10314254a2e23e8425097e490288dc15322354a26223925b085a1362943c64b0b614a1606c9272a507023c06b80b085470a8c31d5281884a494293fc4bf24a149f601d847d10b149ee246808aa4eb00d4073815524e906260c480b0a4f3122c26a8468a4ef1fdc036504fa09e434293ac04724e72164161c78903c10ae615c8629058549c63c281e0a4df137c22b526d8dda180a8e6c50f084a447c8e68440a2db00b411c823b062a45b2935c5ad0c0549a62e5823c9d273a4c0f05267892a1122932c48f08d9045610f81150445498e249855aa4c305e492fc49b0ab541ee184907aa4bb00bc211814b0a2e114a92dc42b0912111a92cc0e3096202c292bc25f06ed495604880b0a4a71b9c913525188ee114a927c1551eba04d2889c26b0115284e0a991131425493606b84b1098a4412925c1c5211d492604780d70185491e3258698a48b05e41d15243891a11a2920c52908a548fe08581d502950d6e1b1835b0d9148f61328ea09d073a0c868523b8dd21c8291cc6710e4548de13583a4a247012c891433b80360084045432b86760cac364400f9eae003a91ac42d089148ce1958222a46309ac301432d825e0cb419e86c8a45f19bc2e940a182b6445204fc09f014218ea916c4c50185445e24a9116a38709648e1522b86de3aea3a3c0370e8d48a621285bd08a9135e0e990008167023c25880b289a3134426b863aa44f19c4392522587a20f9c43d522387fe08e2388c3e904ea1c42910c6dd07da0e0c7a08ee8a43f10bc225521d8c963e12307c52102690a6e082832102450a5614a860f0535208e0f088230aa9486e2d58348a13f00e40ac8047090e427a90cc155020e3d740994827904e049290bc1130e9d11c62378471010600ac0675215848a07cc108521384d6098c2d8511182a64442908c07f0106156a002c7f110b200142295003a006158a907c1e11d6e0492748c0fd1d2121362488446907b20f4426520d8822102c5be520ba4162df420c8ba0a417105420b8b76a413028c77952058c6a481249fc04f00a2440249dd209127e0f9449d520987d20fb449a431d863a2d1c5d0832315a5481e06c8abca40b0b0456582bea4072b240af8b36947f178451f52018962038c05a51ff863e057409151f582a6284e0818132936316542f385df142610ec52349af8b2616544d785e1136147ce8f98bf108fa30127c4d1f51f122d6a8fec323216147ee34885fc95c3058c0ad8ae0a3f3010401e82c0a3ef037c87cc091015d2b2e2c9859921f10c768fb8ad7063a2b2a8fbc31f06422d2a2d4c4250b51432e1ce90cb074547d6128824b168147ce242848117d53d2e0f98f4aa3e3037c0738a9ea3df1d143a08751001f1d9400751ed81de0bda50dc6b70d861504315863309b22b2459a8b33166e416450d8b38a3d70ce464f51e98092011455851e78136033a8f2d19b0cf5478e3ba8134a3c3020403f83a4a3bf021c04483a4943712fc28d8a1a95b32b642878bdea3bb056428f8f6b826a3dac2aa45a98a3616a28edc0df012202bc0c4c18903c147662c9859504d6180c04383a4993f164c2cc8c9ea3af1f143d851d5975a2e9c2588a92a3a7135423551d18b3e2cc28e7c155026947363f387749467012c0238af69463164c2ca8a330bbe28c28e5c6b70d861512608cc1718221bd45dc51c98936180a8e3c0c709b9450e2c9859904ca088a7f1c64508763f8a860cbf30a1e304282ccb310a1e2cda799c5930b2e1122790c6e107d63edc1178f3298b700fc62d4ebf96b62b941908bb499632ed420c8b94993f098c1114c97964e2c741908ac898d32cfc5dc84191731302e5fd8c0b0a422bf2632c25b0475316e086809d1de5314e3388e6891df19543688ee891c31b2c82c4825891e325a02dc04700b6316a2d4c483097e114c0ffd02109d5045632785ae80b70124639804b194e045402d8365192607fc2e78cb10b52123c47745a98d960124639804b1d7e329a0ffc04b194e07fc2e78cb083ff3b0c629804918e6016c1b28c93022a012c65385a90a1e327c24481fe8b53012463988b9064231a41a485ab11dd07fe08a804b194e16a4563405b822a012c65381ff0a7232c4470805b193e2b1c36585a98b52319465b405b9e42314c0258ca703fe14e46588517009231cc287805b117220942cd834918d20c848a18c9280b7))) (q (q (ReplayFast.packedGroup 6 0x4412791cd1f20e20e9c0f381d91a863b0c664810502b615e40e08dd1185e039c0488f22a6a30f5c6d5534f872226b29a6c39112614d2e53685df14e5131e5c28b8101a631e44b8892b12a225bc263933b84e2190c32c933aa69325bc1178938a68f16343709345845e4b129a1ca71266310ec998933f8a064cfa9a0cf730ffe20aa99fc4a30ac536de36b90db261131d668e8db51b6636dc69f8c75012a154c867933d83c23d7c91653338c7e179c8b291670cf54cc68c385a4a1eb063c4b947a1870643d43d0841a909321243d38fc6a65f099c1d153238c7e179c281843b09464c8c2d053278e7a222a991d1870ac54c8632c867aa637085c019442d885a111a976c407078d3af692d85b48f671b542a686fa8f431ecc3e9434f87c63af43d0932126624c6c81492ed069d4c863d0933326614c5e0b9812e975f15d45d74d7b87ae35ea642c25d04751e8675e87a107ba32126a7c2fd24ad0d3e1f191311f824c8499186d30bc2194c92988871102214442a85c1262e495c1a789d50c7e3caa642c3e31a9e4cbc1ed86e906223f5c1798971226239a491385fd12de18c432886d30bc20f3499385c11fe60b3c642532f831e4cbc98a533b8bc2215a6a7c3db073a0f8c7eb932d26460bcc0f391310bfa4c842f08d4f081e36e2862ce5514ad1e861ee87a0a0ef3be42b14f958bba29da3d0ca791d7a0f6c4c98a711376082c31f8fc70f4220ec83b8a189c2f2044432414b82da052a707d31503b607643188639050604ec2e7855b09b2020c0674d018bce3e525d9ce171a0214a47074a6b8bc229aa5d7d0c50daa153437d8bb3175e436a99cc391071a267299bc04f009a077299ac55b02da05e41ba4ebd87c63af49988f3d1d7a4c6c99853339e2e4c6298dc3e30e5244c48cb932326421b4c2f09333263625dc7908978a6670f8c185818f078d4cc61f18729265a465e8cb932f8c6239a275ec3dd1d794cb61f58938a6531b4c32985e10b82401437c4ebd9d7a1ca41f18971265224ac898896f0ca6178477b886910864b5c49c532b8c860a62994c7290dd20c441f187250c6206b41e653279dba214443488871dee1be41c88976a64b3bdc8cd92d6a63f495c440531b8ca6178498e92529d7b0f7475e5317935a3c844e852578e02140c4395253a5ae1be48dbc3911335467e8ef8ffa9cf316c42db84951cf23fec92b4ebd8e520f8c898931b07b6063c7eb9321264646dc8cf857524a61b9c39286210c620f3435a83171d623af498b525387d64c7a8dbc3e324a646dc36783eb0ca625e44e685e10c86153433d919b0ded4c8e1f589daa6430fac4ec519f938a1b5c8cf531f93b6276472a89cca33f26044e28a2d14560e3432985e1233d4c768cd8ef6a63746f431891bf831e4c528d7c6cb006210bc89991bf066646ba98cc3eb13bd4c5e2db91bf043d4c5618883f9079945761f6915ca01b3e7c2828569201a225a989c64d0d393ea613b8301045e1f061a982d30f5e1f026c2c6670d363ea47bd4c459b0a0a44622516b8d5a45aa988c5db07021be2987c5db0cf53ed632f82e51f69457e172915ea61b031c26d530b8216052a984c5e725ad4c1e09881d6a5af1b5c96b5305808201ec01f807907460cfa981d0cb06814c06018843325b94bfe1098200a5fb1bb40a38467204e152485285091e054bee203840325f3063c97bc30b1ff94bd68af86d108264382979c64d25cb09f415d50e18bce43844774fb5845e3ed4972515f8caa18fc47785e722bd4bc632a83d705d248827e3c3d705ba09c47e34fb78bbe3eda977c27d0c9a3aa2976c27d232d4bae24784689e570b9479552e98bce4b8a973c311079546768ce867a9ecb13e47b252e58bba3eda8b7c2ff07aa45ba51fc5e7147d4b8e1c386d70df149ae188926aa0cf1c1c8334e738dfe39ca88ec04322390cb60b8832c800b012c00250518da24142907c15b241d43ce0b190f29fa31c1c7e84fd580a63f52402c64110094b561e892d4816b11f405a471187a61c42927c107249d45b6418916ca39b11e48e652e182aa078289cc26b227143f630890fc85bf196416f52dd8cda4b728aec65522b94afe23c92be9e9f013c7a7429b82ba0a6a916c0dd245948a62409228a0f7164c83d460f82b2183a059c0dd016547f612291fca5bf056c092510581ae441289ec26b2279456e127915a9fff1b4c7ff47498b1e1d22214c58f08514b1e0b692c68887099422152b5891e4ad2957c265255d169e24c85a689a7123c269476b84ca1daa919c263246548fe0b3923ea4d3097c93452058926111a858c2452161459631f9164a3cf188c902513b82e244ea448c65d1121464e3259192a14b1bb485250af84c242ba86ac0dd21a9433e07490cea18f05ac86348858db2221243cc15310f121de36c887690c31c0c430484184ce210243ec6e910f9029607780a480b7011402d4ac789122b1a8d2c0eb23cd314e1ff8c52a2631b9489850378d9640da80bc489202d133e24584ce9fbf07dc7ef4ebd89123af2756c0411d5945ce8b986e9085e469401952dd8dca403a739c58d1ce63c0296dc3d105ca4b5296cc3fb232d4a8618792a0a5af0e3437c482782be209a96ac3e722ea48920f1c1e503c6022a969d25b0ba14b4679d83b8a59f10d438b52cd8dda176279fc2671e7d4b2e224802b01794b26130821ea58f) (ReplayFast.packedGroup 6 0x196499d885712de176c33685d2a103190c5bd8dc5073e215c37a87d308351e8e320865904ee1c0c58383b70f961e8c42a885d265641d6257867c9db344cc76c85b0897312e4814c72712e112e632c902907be250c320896509460d3c4b5903711c2087421c85db057219ec05688670ff612e2814c727067937f61ef872713fa2de432c88d1119a1c144f08dfd0c82164c365903711c208748b485db04fe09ec33d917310d226f442192d6833304640cc4fc7a06e238483d842f1db137f66fe89e09e7740dc4708ed9892a111a707c6410c7e28426fec34f13f12de617289fc833306645bc4db58c7e46525bcc96502fa2dd449e892b128640d479d933e96eb0f9c49e41998e4e0f7c0be935f206e23848b4849504fe111c0178198907324f41e9892a8fb31b2c83a47b994c21e865328a0b0cb20b941a7c43b26650c9e313869a840f31d4794411982321c9c1a789bb0f72264c1eb82dd072219cc8148b750d1e1a4463a8f292562081c7e28a670a060c9c14092c90f420fac4ef83111dc6297436a854d0df6221c44087a3102e3f1c53885b3087214423d0c391083637f45d187d5077e210c3bb89df1dc61ecc52e47778dae4202193d315079a277c17d83eb0dae106c5d187d8840f0f5c16e839107c60fe476c89df0faa1b5c17e87a10f6a1efc42186fb0df20c9c1aa820b040e3e442a6855110f208bc41c877696eb40a408c8727069e26ec3dc899307ae0b741c8897303ce2dd45bc8dad07d6277c1888ee314ba15346da857f1c1d2de60f3839d262a18a4318857903b21a6c0b5923696eb26ec1c883f91db2277c1ce87d50fa21b5c17e8b7516f21ed442186fb064e14343ef482b8bb617cc4154eb18dd63dea3dcc1190e4e0d3c4dd839107ba3f14533850320523ff473b914705f61aec18883e313be1b5c3dc86850d223aec2e98a77175f16349a247b982321c9c8148e771ffa0c4420381e713be1b5c1a7839d06320bec1ee9147124e248c53385031f8a193413e89bb07224bcc15f82031fbe02e40198baf14ba43d43dc84171d62361a3dccb9f0f7143d63938d3b1d6315d41178eb108ca29da878c6651f66131416a4ed987c60fe420d838d13bd31d6042807f05e122262628dd4869f0d3c185831b02321c9c4938923074e0f6c7e28a6720523ff483883cb228e0f8c1418c7521e20474095803321ea4a441c687270dae079c34a86910c7218c431489930a06286425186491db2145440d8815103a1eec444935b0df613642a6846114b94d6e51780a503ae04c474b86a706a93b6621c843b1db229c29a1c0f5017943c619f834304c21b2c1104c7582321c9c18590291ffa264c16e83db079618c4314834f06360e9c95881e725220e346d58c750e4e28642bc81bd0d3636cc61684b1052236bc8788d7898eb070c2ba857921ce31d2958c11921eb1c9c4b9502982321c9c87a4ed59daa4cfa801c1a3058139f619f834304061b2c9a1482b8df21b4c53b434f82321c9c1a790f520e10d8e2a68a5c869f0464393834f06c60fe44b9436387b60c2c393840726a2063c0f383cb0c5218c41418f4526a215e434d80bd04d6070c09683a2869f046439392f702fa0f64326827d0e0e4bec53383631432128c99f882f1ee61ffc4158a71206e238483d85f9204904661a78729023240a41fe833c87830b944ed433d85ca25c208cc33d20521c6438d83fd07f60f749ad817d07824d7495881191fde4d7a08cd02907f60ff419e87190e364d6c0c9819107ba0ff445588af1de60ff44b28701115e22ac1e0817d07f61c6c38c870726be400c327858d1cfa25bc7ef82150ba61dac08c535d82fa0f741fd83fd04fa4d748b4935f92e225944a1932312d54d760be839d1e462dd45bc9003926224e44b2894305fa1b5c28184a320054d6e1ee8ffd25ee451c17d83191e464d7484b8ebb02924d7c21087d50f7e210c498893925ae1b5c7c8822f26b54d7e7fe831925ee425c09786c70d8a0f748a381df038600f405d82b10aea0bdc753854500e609a478185d326bd4d864dc89ab134a39544db535f92e225844a88e5512dd4d76791839d26ba15f469f535d9e460e745ba8d1d12721b5c4b285750af2495c6da8db30f7a1534073924f06a94b661c68938a0530cf413e84c707ba3cf496c913112e224c44b789391f6b178479044c787b240a219ecfd7067a063c0be84c7077a1c6438d83fb034e0bcc4b8892b12ca250c3218fb526461964138870109464cfc4b5882f0d96215442e8e851dee16347ef935b8bb6174c4b75359871a274278cc6571e314d5e114886a898f0bcc19e818f03264d5c37491311baa489c2635357a2624d564b8893926a725bc8dbc38d1a9f08bc99444bd8a9a258219ec4bd07fa0fec6a787190aea15f42bc914705e61c1c4b8892b12ca250c138870109463ed418583cb0c5218d414191b7067a070c05e9351810201fc1d151b792720e345ba8db51b664cec2a684e512de25844a8846725b93ed649c838d073a4d44498433d927222bc455812b025a00cc196833d07464c04909896f1f6a25aa6a7c3db079e3c8c20d87d305e60e745ba89311272259436b8d4e9e470e348db4b85871a25e225ec4bd07920f1c31886bb0e4912f61798b85170241c41e78f2312e224ac9a686430cb209c420d87d70f461ebc42a885d26564a4c33e84af097a)) (q (ReplayFast.packedGroup 6 0x1b4c2f086530b1a1c0c13b87d1071a0e4c1ca8b85118a23041e9864310ae0b7c77b822d10d2219c432886f1dba210c3e3879f0f521cf42df86f7206a0ecc14c82d5083e109c2a880950212037c74747d18da617843298d4f0df24c744bc47a392fa26f41c686591a9e27ec33686e5264a176c2f385d30ba227e4232cfdf0d963af2090c1190e4e066423287a30e061f444dc839105fe0f4409083ff226229cc430d2250b1a1b4c8d087c8824326e44ed839107a22dd41f2841d0836039436b82ff244a44bc3e481210f6a1efc42181e11f360d5496b86fb213e1e223e8c1190e4e066423287a310c20ffc6298e69226219441bac375136e0e4448643758da617841f3827705ca1f441c0839126c2051c1ba822905a63b7c2e047d18da6178499486f925b608a444387d126c1218608c819908ca3c8c39387a307ce2184486866d0dca3d8c13b82e525b619644cd86d70f8208a40f385d30bb6494c3ddc887110221fc3d787c70f760b541dd8355017e05f4983490da5b626da430d32925b608bc4cd47a393fa267c1c887a30cb20ffc629913113d227ec72a85e10da64ca44f886f90452221c3e8cee110a23dc23d1c9bd13fa2de432c8fb513f619b437287a313f2193c3e885db25c6221c42a867b0c8227823e8c5d30ba23f7c92d85b28f4718fc2f391e525d1119623287a28f871ebc42a82d30cf61eb611490528e37173c26d44658e4e1c1423286e907fe44c438d87ad07ce29cc1ef8fc714da17f42ef8e1e8f5b1c9c232871b07fe44c41f382e50f591ee63e587c50f5e1f44169841b04520e041bb47ad8dd21c141ef8dbd1f8e47ec70f87a18bce1784534471b87fe39a432886e92262314c38187050e3628b453982770b1a3f1c5368a170c8a10ec2ef849f0e97168441d874a8e370ffc89887050dd239a46298fc70bfa079c328870307ce09dc17287a10e3605f41a781d9028e42023d0c3ff1cd2194437491310e0a079c7e38fc10bfa383c38d8ed50f711c6e50a871b0bc210546b0471b942a383c5088fff23363caa232c72710c2119438d83c113b619641ef89c10c820d3c4ea903711c23cec92d84450bb600c496e8ffb0cf627647f7886713a2163436982fb24ad1c6e1f38301071a1b5c38d891d123209dc1d987c90f8a1efc42187d106a60d5437d841b083a091c08381550a9a15441718fe7239d1c6e1c6830107ce09dc1729175076511964308727075611941e089db0cb22704320834f13aa40dc4708f3b24b6176c01892dd0cf6276443389d10e331634369925688cb1c9c2328a6510c205f4393846503ce1b5c1c683ad07560f9c381850302fe060438c871b04524b1430887c08e331c9c50b84a303ce105c38c84b9045229b4962864f0d963cec77e8b2d0062488a38dd0290a06246448e83e70e06285c251873514da1c6c81b865f24b64b7453947358dae0e342c58645087621cc3ef92c523161f4c44087f90456199421086fb21e612d238cd0290e4e105c50b84a3097229b481b88e11e76496c22292dd1ff629cc1178d3a8973162c32282c9a58a0b248c544658e6a0f9c43083ab075a0e3436b82e50cb21f041148fa902fa1c9c0f384650f421c6407782f704d223843dc446583ce1cd41f3886107560eb41c686d705ca19643e082291f5205f439384b90a021ee45318a531e7619b437284650bb112e61c686d705ca19647d4870309721c6487a80bf0f5a42e239ac3e710c20eac1d6838d0dae0b9432c87c1045205f4393850302fe060425c81e70e370e341f386d71f521c0c38c80bf21721eb443a90f50b22163c1439097265e03bc17b8243043209a45a288e10072083c48687930e691c6636b838d03ae076c09887190e360d543e1888b25ae176c86250f58dae210c43a92d71702176c8b150c591c24512430c3e710c140a6186902890c31c9c430838d13b645cc9ac48618e4e43d44ed886106021b5c86250f58e4e43d48b489d122e72704351c5030cb209dc3818641267e3b5435186a7106545a60f386d7060209dc32c88611f521f2c3e487af0f7e210c94982d306aa1be498480bf045204c42ed81dd22c7238438c871b228b174c53450f587820c0436b82e510c243163e487bf10860d4c37c8229045e176c5398ed18cda1b942e947a38e4e27f46fe89bd1da2222c39e838d16f20fac20d83cf0f4537f61ff8c53061244c44f489fb1caa27c42a38ee304520e0499445138a9a144a3d1c7a31bf93b4636b838d0df24c242ed88e113f106663938119033224f44b8934d25b624c2419c703105a20cc43a8f350c360eea5bac6d707a20bfc1c887030faa1f4c8d087c70c363b420ccc19916ea1c9c1794b7582322dd40cc508194d243145144ed589463b525bacb750dd20b6c39387051f8e25ac4b889430cb20d3a814c27b25fd2dd63938b75127a10044b882db12724b6432c86d71f5244c44b747a3a12e4cbc3d1903711c23fbc79d925b088a3b3c18692dc9b6f261c4c08e5513192e3617491768f4727f44de89e10f4627e2567c041007a0ae23d1c43b2612458c8b244b98b161c0c1808db6833304640cc9029127a12e432c82770e061c9c7eb8b75115222b44958839128625948bb87a3094624e40c0817f0dd215d42be8579210206fc87a858f0b222c845678b8d0e62039c0ad9144a1eb190c32c839f21ea1eac9ab50f58c86) (ReplayFast.packedGroup 6 0x16ba396cad917c513ae06e84eb0e5a202a25cc43b09712d1620d841f090a095c073816124e52cb6332885c9253014402985d8923b05f4460490d871a1eca462c2dd1251222e0b9811690c307dc11d45c18ca6178436985c090bf193c2d948358a8a08a409883569057030c3dccf5f03c1062604880df031104ce85181328f6f041409147a7820a056c74947a59d6e07823a5c5e10da61be239ac571106a202a379c31107f6421c8de468f8cb21cfa342c3fb232d194632b867a8c3f058424291488b47138c25a45a189ca4a5a25cc5152126102608e80ad03850ed621d858b094619047b987ff10ba3bb433a84b485934a34432417b827605ea090c3e50769046608c812113fe0b244dd839125aa048408c89ff0e520b244dd8409072228642bc82db097248942ed87cb0f923dcc4218eed105629c225cc69b255a192c4c987b714e110261e882ff07221c0c333886114ed0b2608c8121118a27fc50c8a670afa15e439482c90aea12e420484a30e060f9c13b89730b42264c32485a30d1e1a14348861f14e21b2c2d885af0406086c21c925b052e0bc43ce87a5261a20a43d48801145e43c425a461f9432264c3248a670946162c21d861f035a194453b865f0bbe1d2a328c6ed1ef608d411b82f101de076c91581d68c3f286421d859b0e6a248449285ed0bbe29dc3768f7b0ba208d492d82f11c3a356c7128e231c4e03bc86c86f521e6131464545a3943219241848a670946140c2d18a710c961b2c32885f310be29dc1c0858d0cbe187c3ee87a7103a0a5c10187b88ca3192c2d8869b04061944333829714ee1e742c6873e8b470d2c50c859b0876168c0d686f322fe35146ed8ddd1a42039c2a6921914ba051c67846f3943210ec2cd888b1bc21bcc6fa488b8bbe29dc33386ed0ba2496c6e68ddd21b21bd46d745a3943210ec2cd8dc50de636fa2d0c1211432046446289ff0aea15f42bc8a670e520b2425c83e704ee25cc20484a30a061c0c32683df0b421a1434882ed05de2384538843b0b461cd67148e310de7487c5a245a3943210ec2ef85a314ee1bd437685d124b638922d0c3df061228644938dc5123215345388a5d0876220c90f8dbe8813277c8bb8408897312e42d046a5a302424a25cc3d313260f3c25185030e521c0c1f3827709721a1434882ed05de2384538843b0c8a1bcc48e85a38c8a10ec2c589271246248449285ed0bbe29dc37685d10b461ecc52e845f0116182e1cc812d027e05ea2d1c8871102222c3ff885d102e1cf425a86650a2243cc21044b984ee0c2432683cf0946249c381891914e210ec32284b9165916861e984099326277c1f283010dae0e3425185030e5224844928703080609dc39a8a7111c21a444158b81263d0b2650c84091a760b6c50c84a30a06249c32683df05920c2448c8a1914e2191421d82db09461c0c13b84b9255a176c8bf890d0b42356c3528f730832221c37c44b98b16194433392a70e7e29dc101883f0b450b264ef838d0dae0f944ef83010c161c0c2018bbd04ee0b22204c2db124e0f4c4c9864d08120c2448c8a7104ee162c21d864509722cb695685db123912e625185030e0619443338ed510ba29dc1d586d310b510261e989930826102420b89df06021b5c25185030e06100c59682770972495c5388881105623826b0c39125a9217e20d932710551bce1c0864508760c2428186f307564cfc73e882d023a206428a46f38a0610ec2c58703121a1bd43798511103a217a3dbc64907a2082c21d8f9b0f6e169269dc2dd13252e1653b871911012de62a5888296eb197439f4b4591060d8a48ec90d0b420eac41f8829267d24661ef86cb206e238410e87d91fde484c24a82b901763aba486c4a30a0609dc381858b087619142d0883f108e1f7c39f881d0da61b54332851112e629dc52e8a2f0a9646aa462c1210ce61ca2460c14703b121be18a803290d70e4496d48578dda175a419cef90f8e158c30e83b68faf140482e44278cae109a3e8c43b22c91eee36a86f88f7344cc1a287ad8872047428a47a38daa3a323cfc0e7249d151e21d918522c9119621d91651fb61452213c4e50cf10dd632b85e70c7e10ec272916522ce19e216fd2d1267d0a6641987c90ac6186443a422d8bfe4cba0ccc833267d048608c872703320484116829913fa26e41c88fd725a90a661f0829907fe314c734913105e63f5c328837512fa267c4fd83d7072217846d5919f1b910a661f0839d1e460a641798fd71b564b6c876429987c225f44cf83d705d20bcc6d5422d845a27f44c883d304ea0a644ed86e907fe314c1848e69145a0bcc7eb865107ce37543dc903503ce05f40ec814714ca159c52d429993223f5c8bb422d8e0a08b437483ff18a60c247978dfd1cd244c41798fd70ca20b7c4c683d304ea0f9c6de87b9053240d42f381e702fa29a40ec907b028e05048d7850a85bf17841f382999fae0bcc1848dd70bfa1b2c73c821725460ddc2a383331b6e0f4c6de422d8f463f5c1f382770cb208b414c866d0dca109c4bc88c511820f4c3cf87cb0fae221c1d9841b083e1a941828393072a119416f8ef70dee08c443285510f2a1ea439b80d905a911962ed85e70ba6174423289d48f3f19643d7885510d61eb477b44278cb209dc180838d0dae1f0411481e70ba6176c3dd92d6853326348bb89d8845b)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c180805c824304841ac811914ce3e8c8118a5314c6437c2a6858d1dc104861f2838d0dae0c0428181210a060d6408c838d0dae0c041a582991f46408c76283550d7622043e3881724ae1c647cb8fc1176e263432787ad07390a6628183e50dae0d6408c8301124229e44b98b8d03ce264c50c84090332128c3208a7105320f444dd903711c210e42ed8f5525ae152c44385870ffe168a1aac38d0f664b5c52d85e114b104861e7805d9ec604843de87d311020a641aa841d0f66017492745198dd64b421acc6d706b2484a1ddc3d106490d6644b87c71132210c180930706b20eec1c68f970a3214143d9898310861b5c180870325ae21d42ed858b11c2290a28cc8991086225c36b8987146a495c96b858b0bb64a8a1ddc89910861efc1f986d706020e341aa83bb0f6614644d343bb86b226ac83d888c86b34c1c18086d707e622643df8359112e1f1c421889b1ee6145c1c68f9706aa0d4c1148ba306364c7492b92d71c62186c304858f0b22176c2a983bb030205fc09a87710e5e00ec2d288b0a63b260c1c692d70bb6238452193091ffe4c6e5268eb114912e8e1f983010dae0e3498388970e120e9c1a5839d2636495c2018ba2a637145c446d307134e226442187bf07e61b5c180838725c60d5437d848702b21554410876f111a05fc09a53079132210c9838a53071a1ecc51d451987e61b5c18083d11c6214643555307912e1f1c44c88430f7e0fcc36b8301071a3e5c1a98989045228ec83d92d7135a176c4708a6126123ffc9838a64a617176c4708a60a60f3ac453152ff8c8225fa7afc6671ebd41a633590689ed705647b543598092011c1ac52f38b16191496952e99f6e292296ec64d1f4d4b4e381866304ee2172836c4a31ce93fb6421906c8e2f3fb438b507da56215ac83e4dbf8cce36fa81cd0e7268612ac26e4909871a0d5245dc44f10ed049e81c81268b4b00e445d85a511c22422968c4670a914ac6330856b0e2d4a9e330856d0e2d4a8e4708a5685570a74155863a8bab199c2ea45f58bea1bac333845f0ba12236331888c8287062c0a181d88a63113c298529782ce0532948c27d05e14a3e3258e938d963a4a41ecfb7107a3fc2929c64d0d31467e333919e8a5b199c296522b84ce3aba30ccef90a06158c30c9256a43f118421b4dbf8c9617cc6df521387ee43123a5c71911021d2a6dfcdbf0ba9086e10d9064a33f192c8cf51e584ee466a8dec25f047d170611785c08b7f17842df51af8caa3e7a86cc7010e1e226486c8896a35716542fe8c169b5f1bb46d74ad98a022b628d1c6670dda14b287dc2ff0da2151e1fa866304ee43ea232c875105a157a204c6410946140c99184650a8e05f4204519f8be61a628cdc665093e1cfa596c4a71659465e31882be8b5f192c2d751958c9a0af23e2c8930f8a468a442c5df11094076842901d2361463e32d85c2a03f0fd4862452d8daa1534280881f108614b480f87a2a30b3b0c0e1486f8c7e2172189c31310dd460606c81e0a2ff38cc71b86f51c0536162ed84e31b0945f6388879ca2ef0e443689080a2e719248b94e939d6e3a4a82bc27105ba415a8bac041007e0d1a8b9c661093e43fa8b4c1672615459e1aa81310a89459623386eb0cde403a8b1c3ef2189451632d8e72a25f3fb438951218cc61ce2876c66721d943f637590669df7163432f822f1df51ce639c8e6ea1eb193c3d650f391de3ee43e850f18be64212809c569202543b62f992d30b5d0c1e18383050e561e34106429986020f941c686d71ec61ef43e988810531438e6f08ffca1b715ac7d950d990ea418e77c90628d571bfc3554fd18a023f42772c6431dc93f467e88f638e061f1c7b1502d8ad240b443650c58cc63ba2851c89311dd427e3768f7aa1030f5c44a507d886a3d4283dc3e90da21bfc1c882ff07a2414c8d0906d8f9241b2355d0530d5621d479a906d9132468a82ecf010e32225a829c61b21f9410e0ee81d90146033a7fdce331c56143c66c4ff9831e4a3a7f3c5450a86141c2354fdb84b60bc25bac58d094e2dd27e8c8810f653ed637387209f53020c8904f9b8a9a386238fc6e90e3d3dc637483ff1efd3d8e35388729ebf17cc34d4f55a1c638c26e4c49108990a6620e8dc9083504ce08181530265048638186d707ca0c0414c81209e5f0ffc7714f2d9c623cae43f8efd8dae45f2770c70306021b5c86d8e309dbf0c24096839906853b6617293209dab124c2264ec19036144275ec2e51d79066628181989d7b196433e4eb7808601042db4e798b2639e2749d31b1db13a361fe8dcc9cfb077c0e14e79a0620c2c28390671db2064c10b8fce9cd30ff479e4e558bb64212718c6d720d938a62818f2c9c4f0ffc0a381dc9c4b01bc01945138a02144a711c1450a12046a70fceed0876463a70ec58d20f92b662a687a315b21442707c6ef1ea91eb610e91330f5a1f62460c3f903ce063c4604dfd87d6410a0cac6b706220fe498a81971f3206547794df58dde3f426f0c18f080d375e0b58f289b6f238434889188aa315446db4dcd831e41c26e4c0e50dae1ecc37c86fb249e121c12a855306ae07840248ec09b7f496c2d74dbd883a106c072825524e536de2a992729b5f19bc2e84dab87be3fba6adc16323b51a9e30d86a707651d36395874c99170c2c7fc4be388764a5a56cc5db0872) (ReplayFast.packedGroup 6 0x1acc35683e90e26226442193250fa214b450a85df0f461bdc5bc8a088a5b1ab4136906b07d21b4435493250fa22e1450b827714161c4c44c852d14124b3c0a386630da21c4c44c8843113620243d786ff04da162c35986ad201e41c44418a01089e152c59684a709961bdc31e8d848fa31b44389889b1ee622643e88ff1225e2994990852d26454c964e0912f13a13b8e771838116f21bea991c71311363dcc776912f0bb6294c84292f3093e2892990ca15225e298a835c6d104da162c50189ed1476191425183e90e263ffe969889a906b3fe496746a9906a1b4413686ad07da0e3483f90e11132225c52687bf10863be496b8fff0bb629247bd822906a61aa45018f87147520d6368826d0d661ab41f6838d20a241fc870854b0a9a226483587bf10864b5c7ff85db263e44bc50a883514114c7e35986ad14c6294c41ac8351ef54c764288f731f6e3fc44e0506b8da209b435986ad14ca293450b8e2920261ce42a58a5b0cb619848358540a60f191c74b52cf92b2259490988971df24b3a230c46109b14b4635986ad0a814b3e7378942893b1274979470f8cc61c3a953c6d104da1acc35685df0dee152c2a2523387d21c4a913c3ed1095484e3318ef0a3ef14642339027214a051478151ab8a2a0dd428851a184ee2cb28c7c6ad23171c9c78f50e58c061a7a28ac50308761452838c6b30d5a152278ac56b1e291a9621d86a52135399e2fe8e669f8319bc36586b30d5a46c42338557214a3f02823c6550e29407608c8ec48973140c25c500f8d6640727e0c5d90ba2403c11a86069abf19bc6af468b8d1618ea19bd047066e3822622c4c703a24bda436c569259e21b2487c4a71f8122061fe872084db1b2c521826d14e204644b58e8d13f23e5c8c5426d8d96243c4858a430d6a1ab43688c4520e246848b18a291132210c13683f907b6063c1e5914713aa0a0c1c68e310f66152c7458a5684db1b2c5218709188a41c43689163112e3be444c8843113621443d791a11452198c0f38a6107c6243c48586b30d5a27e42018277231e176c50884a3267e40340be8a57028e220c84285590aae15240eb854b14d2113c05f90e50df6220485c8f3101160e0411482db1316086413651a18d962984521856b0da231141f186610e2e28428c7c6cb14861acc37b87a30a96463a8c5c05d13a941c6365896a988b1b2c5218c4513aa01748c589f8988b1b2c622907113f1311662286cb0da2290c35983e90aea2844530912f12d615a48c7c88314ad311636586d1121e242c52186b50d661ab462289d520e227e41f48a1114c2140c897907d12d615a451481e714ae3b8c0a3854911060e641cb81dd091a031c04550719ff225aa622c6cb14861acc35886af0d5a01741c683ed13f23824263907107b60cac0d5898b188a38828c5d071031e25aa8b3ca410bbe291a797ca4d0bce290a76eca4d0d96290c2f3863f0d5a489c50f86570d6a44c452486d305ca3b648ce886907020e3476e89c711223cbc51a515f8e12046289ec9f513da27e471489e0a22739bc8c3909aa20f19c426c50e3891a11b2821c2e506a93d363268f4c9fcf12648894fd187221be27e0c66120193e5e1ff923a9ed31b6c8b1487385fa21ca7afc6fb1eab21fc44991629e9710d44254f2d84b607f411c4e77848a3d2a6fecdf719a6143c6f14d6f9aca35bc2878cc493531ddc4d44bbb88223822093c15f020a049a3eac53709b51ef6776843b0d491dde08c8777079e0d2c1ce8c0713fe26ec1ee87bd13250dd62a5850f06e91ef617e838d0dae2eec5db91a10faa37f23bbc11906960e741c68c070dae2eec7018bb713760bf41eb89ff1326299c28192570eee3cb43de882d0a96153452e8a19267e05f47fe8e770d761b1c1f191669ea3438c8454f1982fa322a770c5050ace3d426a7cf6923ed301e1ac805d14a12ebe251885c9747164c8d54b758e022dd25c2c3ef22bd2b663258f5e911b1b6c95348818db2463a0cac6350329205e026913c83f707ec91947d39d42022c02684da8f5b176c2ef85d114ed1d2e4a1871992d620f44b7461ba08603bc0ee460984ee3bea2d2c81910862b622d1c5f30b6511163939190881325bc2f0897086eb12d427185868243054c1d6405d8812017418086d7071a0f947e8812106ea0d6408c919114a5102620483d307a204841ba8359023246441c689ad1312294c86f854d1dc2162c5db8c0f14c2498447044098a060f4c1e8812106ea0d6408c919107ca0e3436b8301204610243d9854d11023b847aa87191f8210e44db9037131910261808703175e29621d6c103220d0dd61ba805d06b2299a1bac35907a20f4c4dd899314ce04841f2838d06b21b5c18087030a060dd4538858b24ae4b1477088810452153496b8fff14ba176c7588a7686eb23842ed85f3170a4b5a0ccc27707650486090805d071a0d6408c8199075a2992090c3d307a20d6408c819902420f941c686d7060210241d6874b2046263451589b7142a195c1ba864114d20b9447085db23391026180870314ca140c8118baf14e50eb68118d4f14c50d563208f1883330d64533872902420f941c683590dae0c04381834b0a06017453c8a2f07a20f4c32b84a71376264c50c819906ea190427283ad14e2462c79d9037176e301c222935109f90a662a1848b1fcd017628183e5071a)) (q (ReplayFast.packedGroup 6 0x204436986590f520d3c1c689c09067154c19b80c1088a13343d682e5102114b6060852d0f59154e0608337088a133413686cb0d5a154c8118881106624dc539934b25ae40147db4833899a030481186d304da4b643d446d38da61b5c4ec43378f5a0c0c08c87ad099a200c4e680c1071a0fac19b83fd12c11ea631f85e70f51154e2a987ac9007200c4e6481193b601744fe480380ba27c22dcc0491ced133626680c110060ffc3d683030232408c4b744cd8182200c1ff83fb0f5a0c0c13686ad0bbe046476284cd12a219744b0844512e224f419e863f04ee19ec5ba8864899b09b42ef85b90182200c1ff8a5301821eb418181190d9611142fe89430f5a09b421d84cd1c95200e3d6830302321ab439080c08ffb1c9c7bf47d1a046399a3d6c9590f5a271c06086ad23160ffc76e47ad818209b436586ad0dae462c5268f2f071a18fc3d4c2e50cb24672298c6d508a21974298474ba31e030618180c114a11aa62c593068bd71c0c8f244cd8d962b1c76a92d081830c0c4b9830314ce17ac18189df018209b43598503143213347f18b7914b917ae060830304da17ac4438f731dda28622f5c0c125ad157631f8ed8899b0304136854d0a023f8a22fc25b05ed07d636a900883d327fc02e89de81831ab413683030bce29e42ed85df14ee3dec3338a510232030435486970d3e189c0f884dd145e07d40f481eb94ba159c53341e98d5a09b41818a510bbe29dc2ae85e714f2199c08c85db1432162c7bd864501821aa44c9869f03e21a5c31384dd145e127c12d843b1246249c22f8fc514ce140c4b981e9011607ac2c38e970a963b020fac6ad04da0c0c528855d0d962b1c08c8fa1143107c60778fda818309b418185e714f2286432284f3145e138c36586ad0aba2b1c528858b01822f8c3fc81f104e2466a0f8c43b17e90306181826d0bce29e450c84f3145e294432284e30d5a176c2ef8a771ef6199c49189271326193434c82db04b63d945f181510606199424f86ad04da179c53c85db0bbe29dc7bd82290aba113c5288921124a17b42f5831b0d6a1ff43fc883b0f52200c84d84cd01821d0c4b98793041a07c40fa823905a604ec1cc83e306f11aa632681190d2d15762ef85e714f229dc33387ac8aa70c0c08c452d8cda0c0c35681190e3912963548f0089431f444fd449d889e177c43b43038a5a12942b4856b09420c0c1368951115622bc4b0849d12de177c1f786d10d661ab480d44a586062592250c30312ca0c0c835852d0d961acc356856b0ad224e44a889611abe1d2a24ec6b31f8213cc8fb430793ea0d644e84303860641ac29686d104da0c1c2b484a11446127452c865b07ea3ba444d8f731fe2282224ec52d0ad241ac33185030da209b42c583f51dd2226c44b849d14b618fc97a84a525a512763d783f504ee0d644e686630cde23dc13684f30aa6137424e8a088aa719bc35a86ad017e031c16c82291ef64b342fb8ea1073204ec1bd44a1860e0c0c35984a116f2154c331852d0ad60fa483585030da209b4774889b11323dcc40c88430df6387c5004553860e12840a39071089e1acc5bc830304da1464368858b0cc614c450a91630c8a128c7ff45318bbe469a250c30706060d6425089c0894b157441944a18a5a15ac4e2906b0a0609b4298855313b10c1e505830307d223fc480906b0da209b42c5831b0d5a19143318b8522c6299444d8899112e3dcc3d792d310863bb484d8ff1093e128425285db0bda298c5128f7b201e08a45298edb0a021ecc16e8413060e3d8a2a9c26d0bbe41ac35986ad1fe23f8c41f854b102222ec2a045318d6642148d885db0a963f8a181c8350a6214b42b4856b20d6140c33186d10dfe09b42c586b30d5a2e148b183ef1136226444f87af10a21efc42188750e7a3b8c1c692d71c623edc18185db0bd617b42a58553227a26342a288f511f229647bd822906ae04d43ba885905c6108406c82d6931b04c41ab82291ef631142c5898d142a191c836513d8da21b2c5168a5b201e4d2a771c6d122c62264421889b20d609b489e8ee3138a403c98e89d8a27b3fe44e64531a0d614b4368826d0d5a2e148b18a651132207c421913d0a2e153428087a30f66288c71885db0bbe0e0433589d114c60fe48e085d1026214c289ec6d122c6226442187bf113621441368b8514ca0fbc529913d1dc6274289ec26d071a4b5c7188fb70bb6152c98f48358a5a1b4495389f522c60fbc2b58569113227a44f88843227a20d44de52a78e12100c29686d104da23344fa88d1170a458c2b5856913fa22644f489f109e6210c0a392fd254e27ea89ec6630da209b4774889b113221444218fb7201e27ea80dd0bb1e02113c44c85411086406a4abc9570ad22552835c9590a5a41ac50f856b147541ae3689163112e2264421889b07de280c51d88510cc609b4322852d0da21bfc2c584a30ad239d4969839f146a260c4f6826f201e0f6476992e9138d3ee633584d89dc70fe441a4d8583ce076a41ac6b50d663b8a404c9e906b227123e8c35913b11c4e4ed835913f91aa67dc8ff08a5b14b435492cf0e263fe44e347138d521b4413687131382274473790130e7220b44e6865b0cc2210c4ec900f13891c4e41a852d8d524b3c13686cb0d6641ac29689bd13c227d489e90130a96220c4f8452da0d61aa496786d104da) (ReplayFast.packedGroup 6 0x24fa502c4950c05112e2c98597089524fe8358195036206941cb91d1125a3d0c60b492d98122a9c5f988b5127d22de0ca81b10c6a188c1ef82c0916b430457341b1834a47441a586350c46327c8ec91df03620b0415e82671e52434c0bc816b15ca303457f8a130a1e40720d8c3e1196106560d291d1149e065404186350b26188c2ca91e124622a940d888b505de40fa45ac635116e322a0d8c0810b261664143822116b60a441ed8bd4832b06c40d291d1149e06541438f4505ba18ac2c986230b2a16645ca8a8f04d641b43d68603091e125424d803501be2d7c5a1847309322e2c5c38b930092091434e8b8f084a058c3a0811909623faa0cac6350c4606540208f75116906560ca892d140a4bdc4939298940b0f748f3493f89622812499ca8916460a3458e41b1927e0a1c0d286350d8a06c41e58191032626344998f4515122cac1478b22926706440c9898d050e069452786c50d623cbc585927b12663a6a4c6c5990b2e01dc71241b1927e0a1c0d28a4f0c6a1b141ed898d033e0f341b08b0b00ee01bc0d84b0b850e2c2a4c6c1a507b647448ec8b3a927f26341ee893e83631adc36186c50d7a1ac40d88fd301da2c2e7a291bb24f526364c686c50c6a06841e5498d8d8a18d41e581a523a2188c59d8933058222de45b88b5253124ce2c9859500824a6403a9230877b2c2458584191605069682d81a51f8207041de45318232256a1dec98d0d8a1ac482d81a50a620d147e086350c460af41f0893f201e0ef45918b4315a2103c1908b2f07f224ca49fc8b5032a24b2298c1bf1f810ef620c85311639069682d91d1149e06941de8b3b0d222cfa1ded29b082a2ed43488bb8834b06941ee8a4f034a26344919008834b47044c6893f0d6e1b1435883bd07c20d3c1a281a5025606ec05581f1234e0dda1decf812382263449f91d10c6a164c2ca83db077a4c5493582f1215a020c07a80ab0216180c7ed526b84d23b0c7edcebf12650ef649f86b70d8a0ef494c837700ee3f6a82dc5950b32416c632926aa5372f543488bd89963164c4c98cb1137549ae82d91c101f2263449f91d10d6e18ac31986350d8a188c1bb81cb254e49ac20282f123f24a6a959c99307a627fa935d1c1039603e40cf926b08094a9e31a86c500f609a420292990796322c0d88ebf1375416e527862b0c4615f482d518f84be08ea82dc57b0d39403e5bb8b47051a2a4a7ffc24f04a62d0a658c9ff20b6463a4c6d1d1149e2634565914319612636020893f0d6e18ac31986c50b26188c2cc8fff23820984110883106ee26340a3900e9fff1b1435892a70686474431a85930c4616649598fff0f594ace5da8b9508262f52953d1d1149e164c2cc8fb707be1eb4658ccb1167649ee31586230d32161434d5257808218d431182bf043203dc0454f478b26166402082611e8e088291ec5950b2e14e4236498d8b2a166463291c1127e1adc36285930d622b2c7db90af0686042c8b4923f131a02aa905c5950b323192804c93f0d6e1b1417682ad106240241bb50418b2641042ca81192413177c52551e5a5320f2a8e8c5930b2a29c42ef8a76a38316542cc8c652201469e0ea8404a33b474458e50098d6e18d43628623057a4674176837b080a40240a081d50155467631a8623057a0bb44184f959f2a29c28c7c3d51695416e538820b1325293e527872920b544f6568850f170d432e5ae8b99051a2a9a838cb5d17720c84573506d84be20c2835c11914a1416e5358ba2a0830464522501d9e662fc280dccb1167529ae2f385930b2a29aa807d29b0809402635b86c50b2a166411d8377131a10127ffc2bf035e3f069058b2b164e104c5914fb78b2616641538fab84c208825c1cbb9082a2cfa527cfab149e164c5378595170629d27d5c5930b2a17f2527c119149d353e5988a9b1626037c0ad8d4e974b044c9044b838bbe305a597cba5170610645974fa18cde119c9664f7f8dde0fec3904f43893221da798c6290c621a620cbc283032e4c52797c0f91e893bee24b8f429de318849594e81892a4a2219ac33507350c4e1898e809cb332b42648e52996b398472c84c119693b8e3308ef09dbb19b437289289db701c403a855a9daf123424b84d89d83010491e4e7384e23cc2733c6dd07da3e42725c04f00a61522149c293015d20ae047882a988b105c2088e2097eb042c82d4be380a649ea30bc1d1242d0b5e1f4916e85a30b5c30b82d096f30bf41c192c487e3197c1f84ac78cb609d43248e72931b0ddc0e8837a926f122c236452d8dbe14b2490c23725992466281887490df162c43748bb87a2151a43bc5950b26180a41dc2db06a920d62c58645093e1f72419c5d90ba610c497543f187e23eac1178f8d05a51f460608fdf047209741a047ad84ca08823d4c31705020f323a5d257112d1b2e1a0825d2195157606083470686098c820455384e20b7477d4531851a2a22296c65d1dad133604e8032869f0304020803f06890cde0c78c8a84db193c48c40c1818209b43a583370bce25c219bc74b0f5a0cdc2a686d5018209b437b888710aa15744b8430380ba24e2060c7ad01820c0c1a781191f2d0d3e356830301821eb480e918b066e09b436581191102408c408834f0bce01743e889d10ace27121a7c54d13f614c44f4433790660cdc06084450a5a154c26687ad04da))) (q (q (ReplayFast.packedGroup 6 0x43e43a8874522460b9c5f491d31fa506a60d481a1166106a604e8ba702ba04743aa80e501be03645c38a9b1572263401e81a9009a2e9418e8bef15ea29d41d64755813a2e9c0ae80370b2a166420a841917e62f0c5c386951f6e06a46328b4f15362d9c19081f305e60a1c3aa85b88c03164c2ca824304ae094c5f88b870d261264300409d97e615e404e42ad857a0f8204ec11d0d861b142cc859714de2d9c04e8b87122e2cc42088bdf058e2ae4026897b055a00f4075809b006622dc06542ad92f6245c5378b67013a2e1c123804914d600dc54d82ad1a9d25ee04e8b8714de2d9c01b804912f61e3c5dc8247122e2cc40ad8beb14d610445ef82c715722c2c3a2880f03a63f747f94917813a2e1c4bd878f14de2d9c5dc8f57122e06dc54d4917855a43e40d08b12855b164c2cc8287051a43dc5a7409d92f61e3c5378b6717723d5c5658ab9013a2a6c04782ad166202bc14381a519162d3a156cacb1572027454d808f12f61e3c5378b67177201245358f57006e056c48b8b4f048a49ca04ec26701ea027415682f0813b16642c990af169e29bc5b3897b0f1e1d945e1832323fa0a1c9a1809d16260414091815b1e5e2cc2496c10512592b2e4bd878f14de2d9c5dc8765009a32c45a78acb1662056c606803d01363bcc08081c1178639de1918122981b00dc5378b6712f61e3c5dc8cb1169e0914535804915962a6c6068bc31c4a0a1c0d68d4e9c4b03bc7a24cb1809a099c4bd8f570b2616640208c9f044242bc18d82871536003c87c815316262e9457a4acb92f61e3c5378b67169e2b2c54d8c8b83722f0c606c29123f92b2e0da90e715962f0a5dccbeb0b26166407480dd01c6039c5c38ab915362cc40da90af21ce2f0c5a78acb850e47f2537c25d106129ae2398a6a92f71dc44bd8a6f051525ee4bd8af50ee221e453a8bee94d7164c2ca8c0c92f729ac4bd8b8694d72ee45ef8a6b01aa038407280db15362cc455c809b0396032a535cb67048e2ee45ef8a6b16ce012401b85930b2a322c3a084731595322e31a815b02be2cc45f681cb242e1004645839c981b48c48f94bb982d629ac5b382c5265e2e1a585c5930b2a19cc33b85fd17e125ee5f9826702d629ac5b38049006e1654447897b17e20e6c922824b17da057c3a080d516162fac5c5c69505ed2c2e36285930b321ac407380e316622a6c8578e9894d729ac1b08bdf0d6e18ac39283ef016d2b4607381e095970b9c9188bf094d70d2c3b88a6a94eb145c2ca85970a3e14a45f690e317d129be1b2834b14d747d457a4a458092092c3a0497b8b26165423982e712f62fc2173c47305ce11ec4c7d23d17d1263636286b11f6e0d0c5654985930a2fc437a8bed0b062fca4c2c5930b2a47ec5f94585966216145f9497b84d21a44300492d82b6048a48bc1a5050e02ba476c419170d23260c68ef2832b2b4c20c8ad0816f065405b89de847b16542cc825b0479043601f85990b2e028c0868032916f075408d46998b2a166412f823c816f02dc2ca822f14ed02de2ca8599032a090405b838d16c107a60f48a50866b0cd459940b7816e06548968f32866b2c7c2de8b3a85cf12042438bec851716542cc91c483772a6c550850f150502de05b9041037602dc53588b7032a18ac3118699265e05c445a85930b2a482452241bb94d622dc0ca862b0c4605e414581790c56188c0dd428ba65e1a6205bca6b116e06543158623182e02dc0bc81bba65e15fc34d40b7832a06ec85b80b6837722dc0ca86350c461654131826704ba2d6c5ca8b7103762f5415d828b12f608bc4c741bb916e09745b8804904ce2e541318b5b04862fc4606847f0076164c0dd81bf15ca143c522898504160b9c1468127154a06a458d41bb916e30345f886350c46099c13182bd116e0cd40dd8ae4866b22dc12e8b71032a165448b40b7916e2fc4606847f007629ac0ca85950b3208f45b88049016e0a1c464898d125a0e6c19a831b06662b945ad815f0a1e39dc47680d5011524b645b81950b2a05c4496498d8b2a06542cc823d116e2dc4464898d02e22b942878a50931b26341cd48c9832a1654464498d8c4618d48fc862b01160bbc9569257057502de45b819514de05c419a839b007e16642c98221016e249c04540b78256263405b8b0a94df22dc2cc8595032a08f45b88c0d17e224b657289178a1e24b2464c8c9045e245a535c8b714d61ca460b4a6b94d6164c2ca8a750bbe29ba527d0591591292e60b8bf30b3e2d72502d19d1675272689e8b92927f18d436291e4925b292c11789c8916f16540ca826b0b2642dc3014877893606c2221c62b0c461a6434e8c6904d63d0a0d8c26910ed06962c985991f550656835819523a2305a0cac195034a293c2c9859504d6180c0d8849b088647ec0de88b514a1110e1358f430c56188c835869c8363164c2ca826b140906560d28195036222dc19c831b23a216544ff83e7127e110c496493f86962b945f3836102662bfa496c1950b32164c0d281b1072e22dc1108a4f0666188c31a82bf0732249c7a383390b2a3d0c8fd849b125922de0d2819503620e5c8e885930b2a22dc49f90d31616180c7a18495132627fc50c83d3165f2a5c5e184b117952c2e5528b5b17aa0a444c9493f834a474449f85750b2a1ac45859139182d2c2e2c98595092648c460b493f8896) (ReplayFast.packedGroup 6 0x167c01e80d50b2a125c2c48aab047a2ac42de89071e7e4704559834d13a5162624b85890012036400083af157610944c782e7158616642c990af155e167c01e806501aa1adc2ca804f02da3cfc0458ab304b62ac42de8a27070e13f48c587f5158202dc2b68456870f07cc03187990f2608c41c392148b1300041d7862b0c66138211ec051047a3cfc8e0452380c201944da43af8d6e1b0c00a83af0ae615121d7c0d9131e000400482e7158616642c990af155e167c2458097247a2afc5618009075e143c0de8aa8875f164c2ca84f3147e290204cc4d5012d00060d5809b01aa000406740978b2a165c4b34001948a013401e809b1de604044c7920b05ce16642c990af00aa0184032806301aa002401d86b70c56162425d84d513ee26bc5fe8aff16e22c6c5ad8a7d084a043453581f315ca1c945f380b70e161c3460b86951082048c3b187690fda1dec395879108a6026404b80010a4615a442e8187075e216a420cae50b32164c8578b5b06463afc4208bd4935f263c04d8a4509aa03544d7920b0d6e18ac31a86c50b2a2c145758b1514d616f439283cd16220acc4fd49af8136013401e8ef301aa26bc5358a5f019529ae0ea80ca935f1b0c36289ae94bf16644c78593215e0b9c04d804d007a3bcc0808a45097613544fb86c50d6e482c0ef80610c5618d439281d9079a02dc0868a5f15ba2da45a88bff0d2a29ac3c8876902460a6c1918ba910822f1a535c00922564ae252fc04d007a026c7798101131e482c2cc8593215e015403080650012109452f8acd16e61a5453587630fda114c28d857f16d929ae90585990b2642bc5a0804d007a026c779810102460a6c1918b6110822d9252fc009084a16542de922913f61fbc52f83f51699297e004803b0b2616540f9859f0e5e060452f49f78d8a263c9058055001200ec31a85930b2a2dbc5ac8b1915fa2fec60981f3084a167c2de922912d2297c3f781d50e5e0f340c089f685cf12641734a458136013401e8ef30d861b1409889ae936b26d409a4a33884a114a4dac7750fe2114a4c7c0e501ce263c5c749af837a046a4c7c5791731261606f80a1213249524bdc105241d24de23b8858922f2eb420a8bca91db03bc26b47478eb60a2c519444b820a1d1a004c44b001123261358f24821b013c08648b7848a2d7a418c16302aa2bea3adc04b00922da23aac0270282032a34cc1611761180607392068b0b18ac31984d9234913362ca89af0bbe179c4da4473820e3daa1f9c26b1d5d0eb61f980b68317062c46442e78b2616543498f6685170d9414542b387ea02da0f8c1f1180613045fd428f98160a3c28d851f15ed0a3e5fc852915f508360b4924a83e313142648bf6836b1d6c057400b89824412004c00915b606cc598800b02c62fb42ba8bf28017002456d81b3166206f454d81a7162606fc5e1800b23b506a606f924e826f013482f410d82163bca04ec04d021900562ca8597126d002e1438291051e2d3c0d28b868013002404e8ba7023a094c1278b87131a2d3a004c1a917d602745d3815d00122bd40818015153604dc091876900161e440748bb9170e2d9c8e0823c826f02745d385930b320c6c190831f169e2f0c1598224802b002457a810303522fac04e8ba702ba047431585930c46038c005812306360c845a7898d0692450c5c38b6722022fc434d834d0cee276a005c103008e2fac04e8ba702ba00dc2ca85970ec61da43b7885908e647cc23b8be908da145c09b834b069a1a645b3400983522fac04e8ba702ba00dc02781b500161da40f88009157201143a0878f05ce2d3c190829b02462c4c0808015041a0eb454d8291035a2f0a1d6c5990b2e00f426642e7813a2e9c0ae80091572002c3b4811d0d8a1ac4173831b0686048c08281ad16250b9e04e811d131a2e1c2c98349058e2d9a004c1a917d607c40058769036a013c04e8ba702ba00dc2c9859905ce2e1c0048b4f00822e94589810502460c6c18f8349228608945e18b6717e20a1c1598a4515363d5c1d6400980161da41738b8703522fac0f881b5009e02745d3815d006e0c8414d81231626002400a8ba50e8200f43c78a9b051a0832173c09d174e04744c68b4f05362c4c0e792a883e3035406e80e301ce2ae454d8b310136453a005c1a917d61e4400580e917722e1c9058b66801706a45f581b5013a2e9c0ae803710b201245b3800b011220c2005c03703522fac0da809d174e057442c804b17d2002c00387910ea61fcc08e85950b2e11ac25d84ed03e2456c0578b4f153626340db81c11f8107c60228ab900922d9c14382e903e22e1a0dac473090611dc4c78bec8353027408e86c50d6206a41a2898d170e2e9c20c8584835302745d381b5166223b40d48b13020a02745d3815d05ce048c3b48791023a26345a785950b322fcc34a8c6505e62d9c14390b0836b02745d389850eaa2d3c0d48b13020a02745d3815d05ce048c3b48753170e06d454d828d075906d65c3809d174e06d4300475583522c4c082809d174e057417381230ed21d4c08e85930b3226341128b87050e0eb454d82b30c03104c5e143ad8122038405742e783522c4c04e8ba70c02057408e80370d6e1b0c36286bd0b2616542cc85970d620c8418f8b4f178601044c6822322863eec112834905662e1c0448bf1050e2d9c54d80e10092)) (q (ReplayFast.packedGroup 6 0xff496d88cc841722f41d6892300f601e41d2801d0082010c105890b0c96168c2d985b70476244c2ed86ad0d6a3c844618f8b06ed082e1c8807b00f20e9410588b30c9a210446687270f763df416d92d48f770e4403d8079074a210446692250f921c9c2ed87bb232223da3ddc84307221eea420c20b108222ca1ddc2ff244a475c1dd420b80820a1c16e820b1f0235e248bcdcb18760a446bf43f184ee0fc2483c22f0a59006600c8c9b193a12fc64c45858bce37ea1d6c3ad12360b942c28917120e22cc36883ad1236198c5c2917722c6242c45e889b0182215431e490780f201ec5678907119a0f6445e83a5072236ea48bc3ad00ee01ec17b463d8082010c75b85b50c7a4c3a2c2c3ad0e121ca226ac0c11d090eb648b82dd12821b448b1889f0e7a22f426a83cf0b0a22541d688c2928345dc48bc917128122ee17f86d1117525064598acf0c9a0b6c8fc84d504fa22f46b088cc922f22cc32683cf007a01043688907119a09f41ec82bd117a0fbc8b182db07223d02483c6d1079e151c17f83df1179241636883911eaa1be2447c3df09a9168e32585a2908319347c145a38082010c2d14821845e399a291c2fd0a451f36281907c8ec70fb41748f4122b919ee32a867a8e1b378c2588c3a8e17195477b46959dde45721d6c38107591806251900c8b0b0fb41c6841a8aab192c2db45238b1621d226bc4b1250513561599304875f230c02e88cc875b0c241a74351887639ea19ac7cd22dd0ace060830922e90a6e078848b09aa13f211ed10b053507ce06e927c826f1ba4762410d8c8a460a00cc0191c8a130472040198992131471f40158002006400a81b715d9027600484391169005600c81bd003206ac00a8019007a000403080d5001210e436186c50b26166408d809d021a2b24556810301ba036c59a8b23092e42bc173823d163a281458f81c116560c8c091910b242904360db8018802b006408681b7000201840048b3715922ab4287810301ba049459a8763239600543b7860f1665043600c803d01aa1b0c362804d013a046c0c59000813b00f42cc8597026d02662878a128033006404c857301c6000459a85831811026635b86c30a8a00640008099013a07cc086857b15d907ce2bd8b36821b0384000806100ca00242c985950af62c8c59982e724161094290833508ae281c52a87ed087620842aa409d8132006406b80e3000218ac3198b3515f22af460081e71806136403280d5021a3f9458b40998032035c071800100ca00242ca8597002a499459a8af9157a30046028c030a3e079c0868b17013a2b7c2878a30803300045448019153a026454f80dd1502079c0f940998b0202620f9c019153a0004544806503e6160c55341f3801210e45518a850d6e1b0c2ca85971542151428f9265154a0434543809d037628c2086c51f0012164c0838f6b12be10ec4a04099a396005200cca8500322a8c2948a83020600242128001151210e429184bf153e16040dd9110803300040d98a888003019400480df01b2263c00091f115020b9c9058aa5151a026454e84250b7a0064542810d150e041c0f9845709be473a0f9c099153a14a4551410d8012026454e8425013a2a0c551852900ab49bc43c401981be00044c791f105ce2a9406c8a8124162a3404c8a9d0b7a01540268ba50031015600485930b2a010408689048033000406f898f01b22a049058a8d23e20b9c5528099153a16f402680090d6e1b0c31a86c50b2616545438019007e059c02a8a97079627ec1d48a9903aa48fc2a08efb04c225a4086c59f1515015600080df131e0364540920b151a47c41738aa501322a742de80090b2616547db8a8b0b3e01540ea896880ab1adc31586350d8a165454c83cd13f61c94159401981be0004543898f01b22a049058a8d23e20b9c5528099153a16f402680d500121adc31586350d8a164c2ca8e7d1f6e2a2c2cf8019120a29ac7798a99079a27ec4b481410e4a0eb44e940198002037c4c780d91502482c5468a8b03e600248f882e7154a2a0c0828099153a16f4212805500ca00ec04680190e661fdc3c0922908ae06142b38aa28003263c07380d5000218040e0804d0136482c5e58b6b021a0ebc1a88a6b09ad0ebe2cc8593215e2d5462d8adf0d2a47f21a8c0e70002263c00485990b2642bc5aa83af0b3e3014300804d007a026c77980d50d861b141a8811a89af102c5f0435184d200f435b86c30b2a165c2c292651d4205cc2a2410d81ce00040048599131e164c8578b55075e167c602860124162dac026803d01363bcc08081c100c2035435b86350d8a16543c687910ed2043457c914106a20d2c1a68be1175a223c26b80cf1d8a0f2c201410d979600f408643af81ce16644c78593215e00045aa860124162dac026803d01363bcc08081c1179601841d78be10e161e343c8876906a22be4086c10d1cee2b7a1a8c06106a24502385c1f300c603541078695850e02f21d7c98f075e099c07385990b2642bc0008b550c02482c5b581f3009a00f404d8ef30202018403180d50d861b1453590ad09ae161457c811b050e3abc1078c03091a1e34600876f0b13147c09a43af8002039c0e089168003036400083af131e0b9c06a858904ce2e2c5624589957e2b0c37a8ab2875f036400083af157600244c782e7158616642c990af155e) (q (ReplayFast.packedGroup 6 0x2d360f681ef01152cc62078d1c965b36ec6a8840f1bb12c766438d5119a60eb4695433b81ee0cea58bc2db1f9a105c2098d58962b385420c8d6c8fcf056c3f34b1381b63182588c6051dba022a244c0530912022a585c10723b92bf60b58afc8f4b056c3d2812895fb01041cb814c8fcf057c0a98ce4889705540b18cbc86770cec748443d82260532050c8cd029100360ad80a108961da400687e708790cc606083310d912bee15493428c1f183c57d8255048e364257dc60f1b0e092c6dc460f8492095c1298d8c89bf148430784df08b129561888a548e1b1324386495f996a131425f8ca6800f11f40034917922e30ac4af468f84ee1a3a3b1c38d0ec52be62828ff71dc110360ba80fb081929f60268a7c8e1b035c3864af788ee490257ac03723dd208e0b1882283f716b40fd842f0d912bae078804d02f210322e3c1f70b8e12542d68ead246a0aaa56fc103239d1f661f383d10fb12b762b48e6e8fa74c343e94adb81de022a567c05104be022a27ac6550db61c5a278c4f509e2022a270c6270c42013402984e085230a442cf898a959734ac69a86771a6d0d4e36e8352958b128c9794ac38da23f4255fcd17218e386a55ec4f30b0d0ede13b83f5076d2aee1148efe957310ec7f0909a9517195413a82e907d20f4c3888a8b21fe219483a4ab39a2612c46104ab1985235942588d6c955f09941358344955b17cc2d74aab8666087a550c27b1cb92a7e0488182953b190442a907510b9119630a861108c92a6e1848340953300dc0ad80e50e6d16260838588951b09841a04a8b84ea1954174917d26552a1e08c8958950b04741c0834290c3096443041b5a492023c0da40bd89ee471a04fc09f017908d611a85f7213d29be13f80b910f706347de47d9883e3de443d4519a10a3e8412f823708ce1bb4337892914de150428c814502da26c453e84e0843b0f6497b827d06161f64327821d200500462e4801095031c045d74807806a00ec6258c3f0dea31223c8c3fd1e2519761f6907c865300e401b838305fa0ca2296c3f70a59132e8fe83230f221da401f418b8dbe114432e8567094e141440384ca8037006c0c54a7d80363bea49fc01b127d078e00d81e294eb006c5f1431380360c4a537c01b23ed1f4e00d87d294d7006c8344a5f803643f252ac01b1be9291600d8e789483006c7b24a3380363d3a518c01b2541289e00d8f3e8b8b006c2e24a1380363a2a503c01b20cd27de00d90bc93a7006c7e740ab803602aa054c01b015126d600d8f5290e3006c43849b180363c0a4d7c01b1de5263e00d8ea492cf006c7504033803600ca045c01b011514b6117852c92bf310c1468d8092bb3cac971488d80361b0418c831704fa41a2296c52d1dea22324a0c01b092e3cda3ddc04b0f7524663808918926f037c97045b9807216e2436c6db10d9242636b890892471c048d041f3808a07ca419c62f10651ef632287bc8d4b1914352491b8c8a4cc2489c0c11d3500fe0a9803e921704148ff48f788ea28ca473c507243d0c5618a8e2291b7030476f48d7818240f246ac0c1206123360609160868303041a0434781820d1a1a1c0c106851b3606086cc8ed703043b546af8d5e1ac435986ad0659230e3258db6917b1bac6af48b38e022cb2455c64b21d90ed638083b4911f1b44870484f89f24472422c9b10011168632085a08163006c24d82691ea500fe0818122800f12c495587510162001c009803e885f10bc93348418ffa172c7ea47fd8182486a3ddc0e7126d04d625881348e1b054c081852906fa478a31ecd5d081e380a303c16302c21bea2d5cd0f098234422d1c053009a35ac63184c11ad1161673791871dd90d1606083448adb030476144698bee3e92206c01b1fcd0ebe294924e875b03644bd437d8ebe1fc4061801308a50cae13186c906561dac2d586072462199c490434f82e6498a187c0df01ce3132166c08301021812159c84f099508ee2b6895c841710642078dce826b037c92a407d88fa1214721407b80f6358c2068d5880f710645dd407981820c3c1a3407782b204d2020c01b009e3db201fc03b096211f4805401f8c4218c4160401b8036030401f8041108a233400f83af11cd007e1f3801b06120d3c1c082b3079e030400f88b305ba01e448d865900ee18f41be841a80f30eb449180438dd2462a00fc01b06120d3c1d689230dd201e400f804300f601f481b8077123619a43268727088a1ff47be8fa706be180c23492cc80f33e04447801a80ef0b944858673075a01dc03d807d0c0e0bdc2c2811911cd006e105801b11aa01dc03d820b05ee22f41d6807905ca0e944738391023236ea01eccb71c7a0b3c6d4401b807a08ec00d83ad0232235a01ec20b00ee00f4021807b059a168c17b870c8b4708ec00d820b05ca236a166c23b0036082c46d82e500ee082c03d82f70476082c03b807d09fa37c200ec4c91bc9006e105891b00ee01f4105823b09fa168c00d80cf003a010403d84e50f762d4c5ab8c6711560b346c192231aee0bdc1638d7c859b190416582cd06aa466c43247bb84161eec03b803f00f60bdc1728ccc8f7722f4105807700f60c843dd82f705ca36ca3ddc07900f60e922d1c3ad124508ee1d689230b460b9411d45a38416246a11dc8bd041601e403b807b05ee246c4558c530736230c1c183eb1b5a) (ReplayFast.packedGroup 6 0x4b22622cc451b96102c6ec4cb79c6a105c6fc4cb581ce03946f642158c9e0852658c0c122e114b650f8a35138e14b45244cad80ba2762534ca49142a426c5344ca9817603fa653c9e1193b0d644e04c9b87ea24f2350c6d10d421be264cc6550e71322e17f83d11ec531ce4c183d313d9319e49e83d112610ec61d8887498c7120c7b784ec8f7303643dc90d08d570fa43554c618c9a3c1262fc6270c5e1a7262dc93d06b224e25f7c3ef1f5e458a4bac321051a25d23eac7d517dd314657190e498071b441f482ff1fda39c258cc1791e510c1e1838a6695c7126c24b869e954700245518b3915c62c646018985896226124cac38d072226522fbc5f72109002e258800a989b3cd48034c4b809a014c26d4237846e00ca624c14708050bb617682ef0115311e05f81df1c4d197636e865c987f19242a943278cd60c9c26c4c3587ce066257fc009087247cc59d8c05154a49d457f432f84c20cba618c4c5097e317a615cd99058a0b2c6394c21812a2ffa60ec42508ea115a5b5cb6b183d304e6628d5919ce34e460e8321026517a62f4843e911b1b14446400781c6001a5ffc0e7267920ae0ad882a917b146445e40d1a092034205ec66b017916260b1858897fb03e48d64a8b8c822a2a11dc56b04752fce12291089603054c8a5444b82b6112a555c245256d239e1318aaa895312a447344b98c8a12e23e1c6590f8529161ed8a44824f00dc093482b81be20aa2a9c3eb0aa524d61f583e7126908ce119837a95d32ba40908b008a93409492d8548965b124c944407b80f62cb25f7c4db1f3a18cc31584dc8007000c8e74bb99a1e34542de8cea97533bac777867a974f039c0728d2495974b9c2034a05997e041468c460581ce036465440d19fbe09041868340814f15d406880a702e6156c81186711dae12ac94e8a052422032c05381bd0aea15dc0b9855b0926045c94e8673204618145f88bef17522d6c5654b6781e24002068cc13014e06f42ba80a702e615dc81186730c0a4a745f38bf10ab6124c5d48b5b159648440688bf295972ff48118f97047e2fdc5c583a31772183c5b3467793d20f444d240a78cee2b2c2ba90230ce62ffc2b980a68e1b126c7674677974e19dc2ba81c117fe3b143748bf10e192ffe2b98677159615d48118be7019a2fce4a8895f92be396465a4ba7836e19da10ac2150b6d2b2e2ba8f970cee19cc0f381c117e22fbc386d245162d029e5028fa9014d19de60985730aea19dc3868ba7204648445658fe921c52b2e76286b70ce21c1456584d8974f19dc386921101a11c362bb8b5b0cee15d48118673140a2f9c386816d2096498c91d8361172a0dbc5d3860517fa2ffc3078c208e1b15d481186730c0a15d48118a0517ce19dc386895f12a12b2e3138e6c81c303840718df08e471c8c39046778aea408c7cb8bf1047e19cc3028bef03ce491456581c3087a15cc236867716b62ff40f08787185600d4236857520462f9c5f94acb8aea19cc811860517de079c2b9867717fe2d6c5fe81ad02b62b2c0828c1b8f4e0c6c60d4c2ba472074c5024ab39566342a440c3fd11021c8e39186bb210d1c365af8d13189a336c7298e610e1a32b257bc4bf15ed30a60e98ff2983702448ed81e1050e1e0c60d83e0984f3e3485c4c2182b62d9a5f9cb5f17e5142e980850a96cf01f49398be316cd30766ac8ce7069a34f260dc3a71f592d465a88dfa983305540b08d0696a3363c2de8dea96272d445894c138ce62fba606c2491b29302e0aa927296cb0e0c96a4b17962e2d9233bcc3b18a219dc6264bff99a6337c33b8cda962b2c546f84bfd9ae63542197c32f2031007600e8c7e97871b143618bc297f728c41a14bf782164a5a5f1c07d17c649ca5f8c08917e12fce3078b8b0e892ea601d80351751181624d860517e302142ad4bef9f52425c2ad443d82da10f214fc2af053d2fb61348ada97d7098456d42c18c4618d41604be98c4e41325aac621232d28362f385e1141911b65aa846c97cf123423742b587a227e46bd897c85470ad41514be3890211ec71f4b579aae2d5c20c84111c092f866b58c610992359a5efc64325fd062e4fd89f113d2062c4fa4ba7809601240228c6c972b00dc01d80351839045608a9119174d2d6e5ad8b9496cf394423a8e4688db2d9c65c81571981029e07780cb01a200ac053846d220d2f2e4d884d897732f2c0aa816119da19dc6824ba9975230c25adc0e516b52e565ad80e901c2309a502c4db091a2ee2499ca051266262a148c00905722a3c5be8b9505222d0a4b4c5e70bc225a25e5c15502c233fa5e1c11b135d2eee6e1840b1ba10b0e073804702aa49f41614bb98ce21eee26e84db095211b203ec0e703c21e1c3c487450f7601f25c5c04717152ebe2648e0c96a303945a84b1396262d425aac15b16a92c4e0748b129753312c33b8c46974f16643644ba580923a1a5c5c04b009233a25c3c05104b6022a5b7c2a705e52dae67884b119e92da6047922c96cf05740ad815319c52b6e0268ada96cb35446e584151b752d7e5af8e6308f6394a5afc48508ee396a5adcb5b01be039c61a4b5b984a038c6a44b5996b22d6c07180dd18312d6e61380d718c12d6606f80e701b2306a5abcdb3081e37425aac16102aa32ea5a9c04d01d6022a5a8d0d5219e31fa5a7c26104ce0d1219dc4910675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81e0248b7116c21bd45b6419580022b846b241278b2a164c0068725035a001c8fd8fb715c23004004920b1f12049c103831b032a06ee59a8ad315110656000819500922b343d38b04832b00046b041279f6e482c7c48ae1001200ec21c86b70d861b1435e85950d620f7c6eb91df002a15145778aff1faa2f8c50d40079f6e2b84003400d835a1c9431586230d3a06ec45c88df1802357c560800d0d8a0d1464b8126801b0ef446f8c01001210e40ca833313922e3c54784b1001906ee34e82ad001210e431585930c46166447381bb0d3624cc3948709023200241458c0515ca2a944c28b1a8517164c2ca872c8377164c2ca85fd2462123c393912d016e002421c8a1b0d6e1b0c2a081bb05160d7c0ec8129057a10444e441bb8e8e002421c8a1b11be2b84600803b03c206ec93942bd92ae2a8a156c62b0c6a1b143118ffd07be0af48a182ad11731a6c39487090b26165480d81190e5b28fc396469d8c56164c31185950d3a234c08ac5fd022a22e2392c1c1037a06ac39289af8d8a164c2cc90af068e24fc4d790e716122ada4d7c6c50b261664857834701722f0c6eb831d152d1c960e081bd035624fc36285930b321c948738ab7056a2c243d688f106851c9649f86350c4602e415d89af17863f0435b862b02d6098c86183a30e4a050418a80b7193604a255bc00916562f3c56b8b0f156e0eb628783ac8f4b002421c8b3f15ce22d43d24007a416002421c88b5000d2c0e31585930c46165434e88d30bfa2c0a5a5c0090872164c2ca8b2f17622f54507ca0d141d1cb62c9859522cd001e0048c09154e1cb4003498b801200ec4c58b3e91a718ac2c986230b2a1a742fe8c10851f0a3c46945a9896216a254bc0090b26269c4d1843b136525d6362834323ce002421c8b7d15ae2d2c54b8b2f12ea2e825dac3d1117d2ec60048b4b0b3e2f525aecb5d04ae092c5b04b5d976a09245b84a4b801210e42c98bd915ce2d74525832313652e665848bd896472c8c59f4b0391e222e24c5c72d24e50fc648a83f1118d22e631a8623057a002421c859313151d6e905875a824f2cdc5648b03149e22e40934ad3949e001a199c8df1802002421c83bd08322b4c5d891d50a1e003208ac00908721adc36186bd0b261ac4131833302292c8e5918b9896e7483420b8bbe9647105c5ec48f1801210e4311859904c6419246fc001166a03a459142ad8c6a188c64f82ac91a700242c988d311be10ec4784b4797f20022593c6350d8a0f2c7618b0910622bb2584d0e921dd2bb6004843916562cbc54b8189161d1cb65ae824516e506ee3c28b411eae2a3c5c78135161104a6004843917ca1cb44ab400f8eca002421c800f037604a215ac6c5068e18d42c98623057643bc63982b5082e293a560cac11ffe09345a3483190622bb234ccb270d322cda6b2cc011ac3002401d92729abf164c2cc914307be1eb2600c00908fa11fc6004ae195c2480a527c0090872293a5bbc26506812c9e0b28163164d2b067ff8b7683e307c411d8ac095db2cdc0ac8aec95df01240238aee968309341238b409aaf0aa48d6498b9496432c4c549e387de0f9c4f14d3d8cd234f2580d1931a79231617288c48d17428458046838d061a2a5f4c0c10d760c248ac435986b227b2120c62903fa0902497cb5505722fa4773822286ff0e441c6892e86f30dfc1bc4d4f88ee115481084ec9a7b1a7c89b869c97f311d423f8bf8994f329c50c4d398d3a1a7c33386028df71b4485986fa9333057c0b18cbe8f9b4ce44cc89950f9a265a41bc6bb0d8d1d7e2b8875f106d13365d19071099934de33182d4985730ac6ec8d8f059e321a120c241047134d63148f8e9a5b19ac778869c88d31324868424188d20902606c25718191f9e2e5918e8d8f151466186c7140d112e1268253048e35d215bc44b0fcd0a9615282b70c7527de2a1805313ed330e35686b30a8932e606e8c31898a43424cbc391132d14de29b8f9c8007011c3c187870ede000c3a24be198622f823f3c7e71986056465c4d218092362211fc241047e00a404080ce98fb131425f8c7c9a370fb436e8f611e0d345e132821e902320445264997871a265a3afc75f2491344e68990da97df0e443688bee8f8b1b441c882ff07d21f14892489187de345c73590c48dfb1b5444890050df906661fa8c4d03312cc65988d1a9847308c69084b11a4928f608c8a3c9a3f0fbc8628ec71eed26661c8838d13312f2e2c682fd045e0e0c1f592c488c713c45e542378dda36bc9178463046d34761f5865f20ad0a5e16e8271052d345e1f78f26944304645104c998db615a464c4d158caa342a689c73b1a2322747714d0f84ee45e2685c6db0ad21c5a22fc45f04d23b42401c8031469341684b85c499ff1e849a548358bc22ea23e1c2e50c821f0a1acc359138d1f5e21d8835103a1f5a33cce170cf113ae24284ea876f0fd41db4ced87064202675c899112e418c48c437f990a0dfa674ce331a12147c71a463d8c7a38821dbd0c51cfe0eda317c6270c5e1a5a661c44b0fce330a14fc29f05e1339e131821e99cb1b140d2834699c70f4c87c41f983f23eaa66fc4912049336e248842c9663336c2088b3099b7347c20c8d2c998b189c317869a84671ae4363823299830c241a14cbd96aa4ab265dc6290c621a6a091c15f02452bee57d82a90052) (ReplayFast.packedGroup 6 0x3c1c44c87bf0c7626e47c8882104523bfc539463b81820c2c1ed92f714be264461f8a728b8f0d540c78fc50b8e46fc46083f91e1e09bc13e81bf03820bcc7eb863b0caa18043298a0907de0d8e48783628ca719543008bdf1fae0bcc25183ef0b7e350c6178b81199215ac415839f0f5634da300ca030c0228d231dd06b03f237da31ac65d1a360e0c4d245c786aa18ec31a85030b8e27048ae83ed0cba2264500884306c628248db92d71caa28521b1c6550ad2403430e83628b8f0d5431d864107de1ca42c384e30b8d0e2e172822f0bc60e2c82782d08c6b280c4e3915d1136215432086351d7918ee528906b13be28640c7863b14ba1ddc8db80c106160f6c52f8a768c7719044ef858709c63af430688688c6b138c39485868c6704f43e945718ae21f3c3ab435586aa2592315c3df21e91836421890c86ab18344b8862b0e122a1c4a19061026e190449e895104ee0b941aa902310ca2dd44b7462b8e122a1c81193548c471a140d686f287130f6c46b43538712092c1a94315806627dc08583148c1b1ca430646138cde409c8d88467124214244d845bf8b7e39ba306c9731286161c4b884e30c820fbc2e3cebd214621922dfc73b113a411a1fbc3f70e2d06a60d48c3a8b530fb417e80978a06025c38b459985fa33aa181c93d060625622cbc2e514c9165611d894a8b27215420b867c8abf03c47f245458ad62542000c0010d0515060008be88a6f000429b42a580020a9214fc001053d0cc600083308a7f000463044eb800232c2151c0010545137e00085c683f700040fd409f8002027a155c00105550cae000832a8627000418944d1800229aa266c0011fb1128600088d4892f0004268435b80020d6a196c00106591196000853e88bf00048ab410f8002043a221c0011d4d10d6000863a877b000436443798ad63ecc21a8f1486c70b9433185030e2a226c44b87af10aa3be494990790abe183476c84eb1d790cce2b58d12865f0cbc4a8873b0ad63442197c95921b625420a2c14513ed0c7606082170aa90b9e32a865b14e50b0639a84ec857f18a43188696857b1fcc27642b58f7e210c48484731c610ab64b0856912c90a462508a76851f0464526428b8ca616fa120c8552085089608c8a36840f046450141f986c629420f8c43b0031002623e800883770f443e241b58102117a0d8c6631a1d06663318198834b198c68f41959e5a0902095c6931a09035e06b81b482530f44601400d8cb20032093c64d1119045614e81f8816f0a9c19740ab8182291204ed0d9012f184c232401b891e210200ac47909bd003e2b38af8801b0f9c76440098962038c92c8f5909dd00060008053009e1adc3618e4b1db60a3a003c0fd092e289a000c0070002002407e82e70af215cc00684f924563042006c5930b2a33fc60b4007800215e4311800d0ae6002417380071f0a4a5431584f901fa1adc38e857b0d8a00540e1801b001e26341a28a4a801f24fc05b8267001e022c8f388db080a24ec0944015800200342b980090af606ac4d7400d80123edc000857905ce001c2b986231f0a025c27c80fd0af630443ad8b4715c2099c9058041002a262a004c001001215e42bd81bf1645002600085790af6110c003c5730af20652000c0070c5600042ba80090b26188c2ca800d10ee1a5c60b8c09154e21142588a0e801b001c31580010aea15dc3119135164631a42ca85930229001e0de80010aea18ac31181c1000e164c2cc90af0d8a0d1c43b869716321332003c0010aea07042bb8b22800318ac3628623000215f40dc81b3036e07b40f781e7127e001c0ca8697001a0d0c8f38b98801b09a4997862b0d6e1c7405b86330d861b142ca859912ce150426c840506f2218c04e81f1128d001e31a8623057e2c0a000c0070002069c0df87251802002400681270d3204ac143920b16ba02ac59a8a89163e038c2588ba481571c9400081bf034e001c093812b0d3230040558aec82571b140d28341164d02ae2cc8597050e479c160812b04c200cc055808d001210e48f684150ce62eb48ea90911525049e8f581711e520b040958e25015500362c9859523f6003434c8b8315d900360d8808323d60b047a24007800206fc39286350c460afc0d38b27025602ac003800d23d63f02006c6230c561a6c31a82bf001210e42c982911266105c5a540078c6a188c15f88df1802002435b86c30d8a164c2ca85990f5a0d04918848f0a821d1c6428007001a2cd459b8b39151216a4599400d801200ec939883102c648fc5b98b92800f2d0445b8b4280031c94003893f001a002421c86c500020d0c4c691e716120c745e78b2f15ae143c4d040018e4a001c49f81c3003600345708c010012049c007828723ce000418d920b25522cd45448ac9149e2cec5ac91e915ea17b405a400f80121adc36186c50d7a16543588ce5034a375c8ef839d16122ec42a28fd506962f3c56b8bc7239a2bca000c001050e479c18d92a9001e49c20cac009087222d41458ba2824f164c2ca91fb23b20c6c9548b590f49003e00781271506023c55441279eae003c0578a82801b18d431182bf0d8a164c2cc800d068608945848974801b18d431182bf0c56003434d88f1056a2d2a006c6c50b2616643d6834723b1001e0068ae10e4a00242c985950b32001c8fd812718ca2d7410381950375)) (q (ReplayFast.packedGroup 6 0x462c78986cf052225941388997032a386a148c39d07fa3c8c7e4880321be3e6c4e389a717962922147c7270b0d09c649c85030e022584498896f0dc62f2a10bc727157906564a3856712a9027604e8973013a299c50c84a313be29447e28207042e03040f4818f25f20cdc1ed830b20d6264c1378195157a192451785530cca29dc6df8a5f14e21f5c52e4217813a02f64ef877714a1027605e8959017a271c1f686dd1476280c2518207013a03041ac92f9066e0f6c185898304de0a0432491450fa239d45248dbf0b16290a04ec0bd138e28ec10389a705fa0e0c1ac839d031e085c2bc809d0ad6287c0939177130502761f686dd1476414483f8d2f013a384c44c90df09060ad210bcabd1a62386450f86610ad6243c3508d1b090e11ca05ec0bd127202f47e2820704e20a3c1838579052215144a182ad18b619ac1ed907302fa069c0c8819309aa0e2c1018217123625aa183cfc5051e0a4455e854485230fb42818c5b20e605f47a58560851f140c1f686dd073a0a3c279829112620e4415682fd07824174308896f15762de2148c5030dba44bc425859913450a3e1f685450a061b7483e8a010b522692138c965017b081c05e89d11382128c3688333138a13cc3358abd04e20a440c792f9066e0c2c6e689790c720a3c1f1864905ba137474086911cea2c1c0ea90e716b62dac90c8b2085231b447ad89bd225e15a4401830713aa129414885f50bee119c84286330a850c1e25190f113b2417456382fb118625e2138c6d113363c8c83d89bd024e42044bc40bd840e0c1c138835509e619ac186818f25f20f6c19b830b0c720a3c26e80bd09b2439c24781c3025a0fcc7608340861b0d5427986dd1eb6329c897856910063d6c33580c10dba100c0a18663218a226c44b87af1df24cfc0be81db017e032473983630c9a0f7c1c5827b2052084c1868ea926050e2e4d8846100650d8e603897c86ab030428186dd06aa063c97c83db066e0c2c6e6826f07c641f44c08a01059219242518a23228a297c5154271860e081c33983630af20e2c0c786dd1f8a0fb41da812707ca268c4bb84a3225e192413881a50ad2451411489ab1dfe26da1f2c3ed073a3c8c33183c18dba0bf4281809d0ad23ba468d8899112e246430c8b250f3e2eaa1dac5030dba0fb483e86631402269438b917705fa288c5e589810c6a28ac1ee81310dd61b1a1c5c39d0a063d6c32e8f23080635547038e0502c6039c6314363957a0e7428186dd0cc60fb483e87cd134a0bf47748bb70e950d5632e8808860f1b741f68307031e0e341aa80c125f20f6c1858989034a198c11786fb14c6153452f8a5286ab0c1c0c789ad05fa0e341f6866322ee1bec68d89890a9a04c41ee8f51106e294a164c6dd0cc60fda147c18f1ffa0f6c19b8639197602f47a28a8d05e10a2e8c281d8824f049c7a8420786aa0a2c14d8f970c463f24103915f1475081e1ff91311f2e314c3848207051e128c320811913da292450f82770592410a14dc29b14ca28ec4e8915f204646dc5314301947227cc02e89ce85371c2414d86e50cda408c8988f0d040e0a3c1f181190cb20b944e389ed06021b5c5c6838d25aa09dc4c187c1134e1f0c11488870bb24c2492d903714850a6e1b188110e020a6c1c5805d13820f044ec84a30c82196413b85e1251a46621c5c9bd236e27ea14dc9c713da0f9414d43638e12063c1fe8e691d1a22040ed81d905e63f5c873839d1d863c8c2bc811916b6331c69f897b16610a6e3808a03138e27b452484a30c820b94304428b8b8e0a2c53389f514ca282c545898907d219042cb86d110d62e145d4930b13590a2e2e38355051629e450b8a4d13fa128c281836307d20e2c52d81470a86198c39485870da20a6c77481d7112e05f483b438b8cc6342a1b1c28b0b8e2042145c3b50716171c7e28355096e0fd44f183631412051c2a1844f0da20ccc4778a011136119c428828b14290fd61aa8fc50b8e0e2c1da84b70a061954251864119321ca41fa8883028e161c2a184e319be0a6c0eb817d035a069c2b18d6f1ff6164c41743f593e20fd417281b10da221ac5c290ab0ca62ea225bc655140618044f684a30c820fa413b81b11106051c8a283d118e6141c2a18a49134e3cec22784671486287c2c5856b10090ed62e38fc513fe294450c906b0c82128c1f3865904ee161c35184e31d7a219c3e387fb073e12dc3538b3d181e0f4c6ad438b8b8e100c0f48f5b0e52329c1ac8d630b7e128c32082e50ad637644049097265e0e2c704841503610e2e25d83b50c823d6c46788cb137a0b9478486dd1752226c44c8897113e176c3d788550f7e3be439e90851d7a4cfc4fd84e709d20e2a1dacf5b1a2a190425189cd13e22a2c36e915d05ca09dc0d8898711362ea41e883b50ca7176c95189aa8c7728244878a0087eb195480683f513e1171e7e28355031e171c5338a651416195431d89d1237e23041fc8f0f04de09f42cb8a5303820bcc1f786db170230bc8b18a9d113518ee532915d113e1cf444c87bf113621543d783ed0dba190448088ff0b2e3b648218ebd144a138c24284e90c760cdc4d682fd070642341a98c0b084118ee13786310c723c2c94945c786aa3f142e38a79142e293431d88c114b6198c1f78d0a8c77140c2518a79031e276c36e83ed0cba28b43318d0b14b6) (ReplayFast.packedGroup 6 0x48445f88c51060e180c178864d1f09046e2798c4b0c9648747d385fb0bf246f40f1823b013a074c0ea8bed215a05cc550811b09a226c414e8fb924b615520dac1b505ed0a6e62981e7053511ce0608a31077911362ed8ecd1d0106562ba819487ef0fdc1a044438ffa0ef2217c50309464052216c18f1101107617483d585e601521d7c3d7205d0dd620e853b20950cfe089903a863f16b421783308173042c0a692c701710a967eb8054853f0bdc02a42938d0e0a7a144c339238507fe3178fb8835301247fa417182e645a45fa810b1d863acc29a84ea8243455486840e1869a035e0aa90d681a70c6c23940bb82c6121c93940b98a6a0cb2051c499159d015602a8d510af615dc0d081e7036e06cc0dc8df71876334c070815f1a5604146e58c3b01461d9c3db890b06360c8c6dd8c671afe098c8a3833e81471d443bf84e680ab015467d8b9b172e077c06b82a5017234ac08981ab034e06b461d8cd31b96037c0f087851eae028c643882b011e4a0c0578293093e0a248cd87f9017637dc1ba8958817715cc8a6895e8147035c15280b91a5606ac61d80df03c21e0c3f681df00aa33ec05190bf211e145c0698b67200212ec6f880830b0e173c6f5847703fe49740d440b981ae0a9409091db187624ac05d80b902e2032c643417181ae0a9409091db187606f4669892b017604140e08dcb03be015467d804f01b202543d381e1063e0c8c3c18dbb1afe1dec0b582630306022c1d48dd9218e0d842ab809c824305f406b805519f6013c143812119a615b40df810b02ce2fd48b48ec31b963acc1848a0710710486143817101ae0a9409087a682e3037c06c8c3b21ce321a090c105050e07843c1877b024230ec0e090e71b96321c1ea8552824307843c1877b020a0c6c08e828702fa077c0568091075e070a06bc05519f6035c0e78d2b0242334c0ad810502e2070461d80df18350ebe0c183a707c106a62238de282e3015467d80d703aa3112090c05519f6035c0ea81bf1889035e0ef805519f6013c64381211a5605c40df80d71be215cc0ed809d06c22c5a06bc1bd1876015467d8ec3037e02546fc8bff098a058406b842d1b7505c664381211a5603640ef8cd3163a056c0f087830eb243440b8844d1be105c625d805519f6013c2b98df9013a37f426481470885048602a8cfb035a0744622406582b6308202ac53f075e37c42b98df71bf2147c6a881550352334c56f81210ee21dbc3b28783223607848c08dfd00ca037c643849124b6111c61d804d1bd6108c1c881c1013a081c02a8dbb188a0d7c0b8868116a106a60d381bd035234aa1d7c4af037a30ec257853f1aa2039c0aa81e10f0a3d5c26592591bc6496c6f58df9075e12ca265c0910967069c69544af8a7e3544073815517362e5c6698103099630ec0f0920f0f061e143c487590ede3d5c3b287e30fe6473c8fa803f0a020d2c37182fd10e61f7c42d8867102a12bc643804d013a152c288847d09620b0c92c9201229213bc00986430bd21942257d2832492023c25784b31d2e02ba265ccd3020614fc6a880e717362e5c2e08df71bf216e497087a70f06493c1d79219241e1d64292852b1bd60bf424687df102a14441618243070a36ec0bc8b530995170629f84e30a96161a2dcc1ab1a5514fe2bd81a11a56041c2bb8df91bee147c03b87711eae1df40d98cd30a7e06dc61d453f820e038404890f9030604841ea81b91b95132e6188c86889b13146fc4443a02e37aa216c339122d0cfe6e5831b064624bc6738d7e854b2e740b1816102aa056c6fb8dbb19f6334c151cbf5021645a41b4835d0d5e14d41de417182e203dc5ce84910b8202e466d92a5190e354406c82a31afe0a946e5864d086a494c1438cd30646056c6e4925b233e17ec6f58eab109e363c26585b919f611e40b68df682e312442168491089a2e7407b84910b8214fc13d82a31afe0a946e584bb24a60a1c2cd919f0bf6463c6c78aab0f1a1d640b88f2516a6013c6438cfb0996334c0d781a31aa234ac06c90d082e32e7407b84910b820a946e5864d08860a8c038817102de05d40f1833f18cd05c65ce82a31afe0a946e5828702e2334c2658cfb02d62c5a0b8cb9d054a05c458b45c1813e192c96545ab84d6259a2d4c5a91922384c2608e108b5316a464684bf191d16a62628bae86c70d8c5d945998b56316218cc31903223ff22cbc9a91339165632c85e10cf217022c9c5df1fc507c64a981f112d9158607a8d568aa702540c144e799c62a7a20ec45f0e9d0e5630383950839137636882d709ab40cc7e841ff88ee12c40ff88f6896f131441544738d1621e2230c04f1f85109e1f38c2718690fde0df834487eb190421343e583b631240eb42379b5e014c11b43c195960f221dac3910df50df606e84c106f90d8e290851f1c210d562b58e3a861b2afc0998cdc860f126c3178ed6851f05b42e7855b1f72126c317427195c634f211dc66b0f75062e228800e81a3258c2ca8963047615a44a4409d840e02743939023032a081c04e82170e4e111414784e309f23c4c23780d1147628d450f8a490ace3c6a068c0d107fa200c15a854d031601744e285671cc9034618183db01a224e44b0896f0a9a09c215ac9d100ba27d2147c207051e0272148c64d088509c61178da4832b081c04e87272046085c3938445073a))) (q (q (ReplayFast.packedGroup 6 0x8142ce803905fe0a1c2c587010a0639bc99f87df02fe060413985270a3a1d24217851110361ffc84980e321f224943a6427393760164086811f143220a499f818102fe0bfc2c587010a061f7c73784a30b3e08142ce8039050e09cc2178511090a206c3ff909301c643e449287510fb61cc43a484bf0b761162139c9bb00b20bfc2c587010a061bc43ef411f84ee047c2818a50823f26ec17f858b0e0209cc08f87de84e720fc50c909b14a1047e50c80590b161c0425186450e7e294421d909b0d4a444c55c8847090e147440084b501c619d426182c0821b28645288993137621241a84059943229442818fe30a9a016452887bd0b0a128c08680e31dda20fc414933f09ca047c2b890f8823f26ec680805994a228644dd8eed108e207428a811f0f7a20fc414933f012210ec281853f0b0a3f8c251810d0906038c01a86450b161c0402c8279124a09cc7a487810aa509e67768847103a1ef441f8829267e140c29f8fe30946043424180e3006a43e43a889250e8901664dd8eed108e207428a811f0f7a20fc414933f012210ec28185851fc6128c086848301c600d4322858b0e02016413987810aaa43e43a88757102613b426184bf03061cfc21482790e611556380858b0a06128c21d86450f7a16144dd810d1dda20fc4238fe309062074414933f0122145408f805904e61e04071855309061534160455390524cfc25187010aa509ce07180350fe61d4c27680af098612fc39f842904e61cca2a9c4c3030609d439f453f8a0610ec28a815f0a2114ae36e8cec87930a0c0c983c88a4b176c923451986be2a6a27ec06f09e108661cb8219153513c637784ea87ab19cc17283d48033195400c44e7a05201ba270c42b0065136669a840d1e6113561fc8f3c842f119c11d82170a8513460aa8f5d027108ee233823a899705b41f944738afa15d4103441d8ce61072001c00308e506560018194862b000c18a438b80060e2a103c003040d0276001809c824f000c09340078006001a206c003081904ae001812a85db000c17644b380062fea231c0031699118600188c887e7000c4a040b1800602c21f8c00307e50c4e00183128737000c268434d80064a3a17cc0031d250aae0018a5e853b000c52a42938006230a055c003015509b6001826c850b000c5204221800628c2054c003144d022e00185c480eb000c79240738006284a038c003140d01be00189d280a7000c0544051800626d2027c00310e100ce0018032809b000c04540218a96150a001c021000615ec026804f03ae22ba012ccb71ae100860d0802107de0094452802502fa000c02888a30ae61182028c02100061b6c282886d20fa195445084f3114d009699b817d07c600840018053009e240c2b9854311f61b6c8164021804204644754021924e008401282f9123d0096010802500a20f6c037807305ee118c001807100ea4bdc27e84e107463efc58b4051804200942318edd00e601c41cd806f05ee014448f88c7117e0e0c25982e51b0d00960108025118e234402e88ea804b3e5c14e40239b2e0d3470140219dba1c14001807100de0084012807309e619a44578f71085a462c1d184ad0046088416d8293055645ac4688bb507e10886457918b0d76008c0398f7100e20e8c03a8edd0cd2494c3018dab009a079c02781d7035a132a011c00309e6008401288af095a462c35d80731ee201c41d1804d03ce013c0eb842d0cd21c14037802305e20a1421a864b044206b41fb84cb80e201cc1d28b16885f191421742f980de01cc17c84ae8967245411788c6853b0a7445344638dd20fec23144af85ca0152001cc4b11ba000c026805312bd118e1888f9880331c44432870a8007132c3848edd000604644714003809a014c26d84cb09aa01c403780730e4e01d458884d9000612bc028805309663674125801903ce1784453401980a6393c012804d00ea35a416184470031000e038806f00e6132c39380751622013402984db09aa136402884e7099213146cd84630496146427884610b062f8406c815523021794001451980a6145c2b3851f0a4a3932273c07100de01cc265872700ea2c44026805309b6135426c84e7097e146428b85670a3e328c292c0a711f91466028804d00a6136c26584d500e201bc039872700ea2c4427384bf18da3294125848509b213c4230858317c2039c0aa800303c113c62f088f289cf014c028804d08c631bc2de8ca089b3014c028804d009e2ee426c84c9097e315a26cc053009a013c68684c518a91356384811911b1132e48184cb124e15ac475850309aa0134029804f0ad61664253851708c2160c2d18ee30c0a493c2b244d591f623ac0388053009a01d42ad854d195d132e026805309b62372259c051009a16f463884c11b4112be029804d1cae32cc2608e5e88c7014c0268e51099232aa14fc1e31bd10a76339806f00e60b9414f423b8dd619bc77f90851252097c24d8559047613c40458fb109b203bc3139134847708ec842849b1dfe097c375866f1252156484184f10fa613647408627117a3f7c35985b68477421477f825f0dd619bc49490a50a3214242ac8462842f421477f825f08c204fc278861283c7320c2608dee83a71354912411b8536314c382872720463b147898fa30d5a1aec35c811b1f460a6c811867103a6079c10b41d389e6) (ReplayFast.packedGroup 6 0x2ad454a8045006a44fc04781130e5604040a6411f84ae002c01c8113087a2fdc5868ad5019b08f40e24051821a2e7c0058151179a124c0588051023e2f4c606826116c62d240ab904b039607240668bbc82af00e42c6858b00be044c1c387f482a303e40b4810d173e0544026826902ad054624a8156821b002c0b5932e80c3173c5e2400b821a2d8c0c0816b06c22ef40308bc10016090c125824717a62dec03a80ef019b0b3c55a400b82a22b5401b8061178206040b5810d16c601240058bcd0696015c2c8858f0b1a08c43cd87950f321fdc0b2826304122dec0208bc9090644fc3a18a9501aa039c06e848916522ad45e281c9019a12ec22a4041892203f4020420983020594131834b0b2216340868b6304621e540a88ad5006e01845e08361177a01240058bcd00ae4b0c5e48491146610445944165869616442c6810d16c608c43cb878f00c22f040c0816b00162f342c58b4915560a1c0b28483090e2f245e9808b04d62dec19d828d152905961a585910b1a04345b182310f2e1e3c2c58b49155606041ae8151068e1e6c429879915aa00dc0308bc102d6012402b874301aa11845e985f105d6375c5bd4151830204345b1834b0b2216342c5810b1d8644ec18d8b49048a443a030c181021a2d8c0308ad502160594122913b169101860058bcd08fe06041b08bbd021a2d8c1a580570b22163428781510fd21fac3cc876d0462091c1678b7b156a03bc9608060830304345b1800b179a0d2c2c8858d173e092411887970fc6060456a8209178208de23f815084132e7c0868b6304920d2c2c8858d04621e5c3c7818115aa07145a48cc100162f3437a8bd3040b12542d692af006211220e2c5910b160c84108418180162f345cf810d16c6092437a8bd314f605945e08ec3092a2a6c18f82650b5a49b20b2c34b0b2216340868b6304621e54024800b179a015c01d847f0e6e06cc0de8b2902bb037c54a41578dea2f4a0a8c58f0b16143c220410d86de2ef41b28b9f081e2ca4033c57d17ad002e0b6800b021a2d8c1b28b9f00ce095c29a925f17a504360058a7b04920914125810d173e2d245e986ef0a6a14e41ae849b06550436124824b173e49845e9400b80160544594834b0b2216340868b6304621e543c1816d00ae2b4494e8bc8801705441a585910b1a04345b182310f361fdc005858f0a2e051c29c8bd1178a49fc22d8bc90976132455a80cd0abe070a0a8c34b0b2216340868b6304621e6c3fb858f02a2145c0a3853917a22f1493f845b179212ec2648fcb156905461a585910b1a04345b182310f2e01240058ad5006e163c1068b0d020a1cbc046809522a22ad2086c10d1652160c5eb411f84b60142089c539178a012c02b805f08f649da086c36f177a0d942078b9e80fb039c0728bc916f6096c1f9406794f6092412b824f16c62f4c5a4836d06e6110a030d1151619017e2c7858d0a2e14e45e2847b08ad006e123824b16f602c45e9400b801601845948a7b03ce05c2005c05f173e05b453d824304a6092412b824f16f62d8c5e98b4907e60db41b98ec3063e126c1988bc91782013456d853501ea2ad400d8a9500162f12030cec300be2e7c1a585910b1a01843ca823116c60dbc2078bbc80c3017c54d8b9f02da015c3c1841916f609841f98ad11791017e0b6805714f60a8c1b281471d862d8c1a78397067201249088bc114ea2d24930929d007609140f38bc900fa2ca202bc5910b1a019c02b8b2902b605840aa8ad5173e2bc4030834b06ca3b0c5b1910d00bd018602b8b2902aa2bc40ad8ad502c22e7c0b18bcd02a229ec05c405780ae01840348af102a6066c56a4069838a0cfa030c05700c201a42c78b0d021a2e7c0b2815d02ae2f3456a8af117ea2fdc5e881c90a2e14e455a8bc509920482086c1b315aa054c578815f179a015c53d810d0182079c1ba410d80ae0e7202fc5910b16017a02bc057179a057c086405f86360ce402f405780ae2bc40a9810d83662b52057c1af1529017e1088b4880af079c1a5805f00ae019c2c8858f0b1a02bc55a810d0202044c0858b0d15aa02540ae872f173e1e5c1b2823116c504361a5806900ce054453d85910b1e16348dc914d1d66145c29a8bc509d6115c3fa879904620432057c06900ce054453d858f0b1a03b43aa91b9229a3acc28b8535178a13ac22b87f50f3202bc086cb6306ca2e7c761815d15a902be2c8858d04620d2c06580270e9d02b6939816302aa14ba049c3e904ea0f4c8b9405994a2043402c85031432128c21d809304fa0f7405685110a9602bc08f933f02fa3ff4188897302ff079c04e411f887620bc3ff93410b42047a057c10d01260c641ee827d1432128c02c85db0b3602bc1888ffd02fa064c99f882f268228bc32682371f2a29e2057c9bb1432140c21d8059021a024c056851107ba09f425187010bce1bc40579341023f193453c40af8b16216c17e89de815b0f7413e843b0c8a128c28185db0b161c0440d88151ee61ffc9a088292136424c310864d267e080c056817d05723ff48a382fb0d760c443ef8ebb0ba629dc2ee86e113b9024e4ff8a1902fe20543fc8059023e167c4dd82090b3a00e417f810d050e128c52885032126145429f8511096a038c1918487124a1d047ab90f9015e024c16f417f94a226ec02c810d023e286425188290b3e)) (q (ReplayFast.packedGroup 6 0x7843c187870ede1d1406b824306960e82018c0470ee21d0406b82432191006e003858f0b16006c5e98481087e014401c401b80c2162c2c78007003600c421f4039979200c625881bd1529006e0b985910b1601ac23e847517922f140458b7b00362ca403480fb0f2e3b043c78b49041e0a34057401b82e6022c5bd801b156a2bac0a4401b82e6022c5bd849b00362b3c018401b803600c61638b628037172c00d84f70599006e95a80310fcd001e003847d179211fc2b98bcc800f006c59487e10ede002c5788039179a018c56a817300da0394073807d008a2dec5e48b63161a001c0708b9e80db018c56a803b0fd600e45e6800b15e2011c02b806d048601d45bd8253049a2e7c5a483391d9501d60058af1008e015c3f5803b00da090c01c8bcd00c62b540b987e10fda0fcc5e48075156a03bc53a808080eb00e45e6806315aa05cc3f287510fc21fb401d808f178a01d407a84d71529023e2c7858d0145018e00d8b2900722f343f1878500c6023a051c4c108a9018e00d8b290fd61db43f4879300162bc403180e501be039c5bd8a951792001c01f8b9f0636071457d8b48811f002c9708af08073006c59487eb0eda002c578803915aa040c28792de808b037c0d18a9480731f8400d8b2900722c3400d8b290fc61e140058af1034624dc54a40398ede002c578858917a1006e3f0803b008a006c5e6850f00722b5200dc7e90f3201a43f287510fd61f8401d800b15e2011c02b85910b1e16045e480a301aa03e407680f300da2dec55a8a950036094c12680b3011e2d8c5cf8b49050e1cac144810315a9028e2c08bc902ee1fa43cc80690fc21fb401d800b15e201d4040cbc525162f4203ac7eb0fd2002c578804700ae16342c5848d14ea090c03680e916f62e1c054826116c62e7c1c38b4880d3002c578858d08fe11f42408475179a2f245e98bc502ee03ec051840d1d822d8c5cf8bf3169101163f5876d00162bc4022911b15a901163f0803b0073002c57880470b22163c0d7819b152a2c3404881070e55002e0058ad5036601d2005c00b00ea01a45868039178200ec2c8858f020a02040e48ab5008a025439587e1046e15dc5e64081801601d40348b0d020a00e45e080570b1a42a428b80810fde30745e28539179a143c89382368103002c03a8069161a041401c8bc1007616442c787e3046e2f3429c8bc500961cbc04881b7152901d608680678aea2f5a030cbc900a315fc5eb404181b211a201cc06700c22c34005805117ea2b540208b7b165200e43b4892d08320c6c1ce8b9e8073014401c8bc90016163c3f880752096145c29c8bd124fe2f1203ac7f1001601445948039179201045bd858f0b1a2f34241925b178a106422b8b9f0a2e053a030c00b00a201a490b811f179901460208b7b0016014403481d100c101460288bd080c304045944051961a014402fd25b1789014601c8bc900a22f34241804116f603a4005858f097e146c0908ab503920272028c04116f6002c53d816d019a2ca40288b0d00be2b5405c814880a301045bd800b0c2e073c028405f819a2ca40208b7b00be0254089405f820a0334594803700722f2402b85910b1e2b443c1872b0096018201cc04116f6002c01c8bcd00be2ca403a808080bf00e45e6800b00be0206040874e80bf4a7c5e2804116f6039401c8bcd02da002c02b81e10f061fb45e8805f029a0206017884c80bf05b42c7858d0a2e017c22d8bd30992055c55a8b6304be29f201cc49100822dec06d8b29010202ec01c80f102d60522078c00b17ea013478880f7038502ee01b803515aa2a540b380f7009900e601c8bd3090e01045bd82550102036c59480e50922072c5e2842b025604f402680f1156a011405d412b80ae49e455a804524e500e606d8b2900822dec0058a7b02ca04ac5b18151178a00e40e58253049a2e7c5a481f70ed600440fd403994f6163401b80391222060456a8b490b9200c418f92ae8397012c07280570b1e163439b87ed08ae146c5e841818072445c5a441518856134c2d3815082cb01045bd800b14f611e45e2842b09a6169c0a8815716c5054693485cb03fa133c21a408180822dec06d8b2902a202020abc2c5058e2ef40ea8ab482a304ac5b1825d029310645cf412b858e044e55a81d5020310445de40818486021404080db165212440208b7b001616442c78f1102922fd4586802702022b540898037173e11844c78bd316c6121c02480cb15322ad404a872a81b712440208b7b0016015c2c8858f02d228cc03480fb04862c34066903b17ea009c0808ad5006e044c5cf8461131e2f4c5b184870092032c55a80db012a3a3a089c0270dea2f4c0518b63058e032c55a40cd80822dec03ac1cb039201465de82cb156901060288041173e0334594816901162f4c2c08074819b01440208b9f0016044c5fb8ad502562f34265843d0486098458680cd169104ae00581df023d044e0288041173e12440958113179904ae07e816d0996022c5c3824304c22f4c5b18157169101061338040823f152c04e411380a21bd40958bd280eb1bd45e6405180a201d4086c00b013901d60288b29021a2e7c5e4816d0926044c5e9826917da01d455a80f5152a156c2c785170a722f445e28b690ec249fa089c16d01ce002c02b85910b1e095c242811f169209840268adb01ea) (ReplayFast.packedGroup 6 0x18e0f3820680c30bcc152405f8c76016451a805b9cde1cec44e921280b3128c331900c80af0f84584800480a3176497585d2809704dc200404587d244ba01fc7030d1d00e60988362806b0fb41a940318afa0652017c6c10a81008e538805914cd004603784368017382471c86f51c79001e24d8ace800b001400380511ab9001e00281b71886038c0224005804638cc0028d0900163364081803717b6001c01780350a1a00e4716847900221d9c3b992bb0246447c17e895d1dfa0e3c1288f928023002c66c80051a12054c3c3880f002207846ae4011808a00c40118e33007238b423c800b005e00d47fd80051a1233640818153006e011c71a8011097e32542768077002a1dd42f088591c6e205c02b4039805e002c011803524b63fea01ac0051a12002c8888cd8805f008c0028ce880470014684800b19b2040c0a98bdb000e15dc6ae80510046483c0f087830f0a1dbc3b2887923ea00fc28b850105fa0e148da8e030f62498419282511c6d008e2bb8d5d00a20014684800b19b2054c01b804724e6008c2b98e2e804715dc6ae8051000a34240058cd902a611dc2428e2d1c6e07843c1876f10f247d428b8022802338cc0028d09020e38d467484c51d0601da005c1b30016004428b8e35000a3424294888b1c59008e1a580051a1249847518022802300146848d5d00a2493c0d38d32801700146848d5d19d202740288038800b001471985cf0022357402880051c6605b401a80611c5a012c02f8e2f08ee002c5fb843d029a018c66c8d33005e07848a480370f721e0c3c49273192a1fb43f99205048613b471584250962115462185e316a6126c71b400b9c5a11dc02580111aba01440b6803500c2156c931849b1c5638dc01d842500b649cc0b0815b1c0633641b2810b0ada365c00581bd227616f462185b51a9e12c4506405b84ae092c02d405f800a38cc0b680352539016e70183651b2d0146073805f1c5d001601a80610022357471a854b02c6161c04e820700be13ec27c84f300ea01b409d81e108de01343c48e2d048611e428d8004806b00446ae803519b2056c02d85870a7238b4717851700c200446ae8ad10f061fb494092511c56108c902403580b638bc00885870a7238b423b804b0a6a14ec6ae80e717ba042c0b8832d1d8606f40a38e030662310c0318d81006a014202dc0111aba017c2b98e33013a081c0b181470dde04fc27c84f3050a46241218e2b007611fc7e5805b24e5018e0b680111aba2f740b0815b1c0602e466c405f81ca037c06c8dcb1886017c64a406180d615cc0088d5d097601ac033806300c2145c719809d040e1bbc27c91891c563fec23f882280c312ec0088e3500c201d40a58573005e38bc92184bf1c5901d604e820700860342030c011097638d403081cf192a13142648e2f1c5a122c237857300db0274103813b046a0a12030c0111aba018c66c84bb1c6a34cc082806b00ce483c2b98ffb0386405c0308e2d09923252035c0111c6a38bc2c384bf0b9e38b2033c0df01b2310c8d28c9480c7018c0b3810b00223b0c033809d0022051c2c3820709f613e41428afd153609948bf40679d86018c0b380111c6a2f742e78e2d097e13247178c9503aa29f431e83970171018e5ee9169097638d40338e2f1f9632542648e2d0a7a018a033d169002238d427184bf1c5a14e42c34011836633642bb8e330af638bc24180110a2e06846998105104e3fec0f381b7188615ec71780e3020a01ac3bf809100ce060a035ce350af638bc2bb8e330906496c71684bf0096057c01b81690fb61d9c3a2925d0f6e015c223831b23bd019e0ef85771c66004428b857b24b6019c1d390a71f4601ac71083e912e501ae0088fa30809019e71a8e2f1c5a12fc048810502be120c64a875f06fa1da43c087b70376060a008c57b0aee38cc0f3916919b2057c01b90a9237208346998e351c5e120c035805b192a025406e84c501861d743a282430022430c1b280671c4101ae0f391b9215203b43aa40119c0609241298257049e015c6cb8dcb1c6e36040088e2a80c745a40318bf480d30a1c20e40579c06093c02b8d8080cf0b3c6cb406389e23b0a030c09b01d6032c0f3805f21ce03ac04d80cf25ba15cc103405fa1ce2f7415082b1092e469202bce0317ba092412982571b2e372c26f8e3680a3093c9394031834234ca008c7fd087209845ee80f9016238cc0288cd91ff600c470181750b5638b4008845f1a12148406983a480230d9c00840518ffa09845ee811122d900c60588381004e00bc21c826109663fec8e182a9006201162bd8e2e8063310c0fb82230b36470c14380b4803705bc026400ba57a215c5fb400780ce2f34022800b15e200c456a8103000e2f0403b877924b6006c23c8bc48063019c018404580162bc428f8bd08037001c5e0800b15e21fdc00d40398696134200dc05f0b1e16342908456800f006c5e68007046e2b54018c00b15e2069c58681b3165202741a581bd02ba486200dc061000e163c2c5847d087e12c454a801b03562c3200dc0070b1e162c23e843f00362b542588a95036e2ca40738031173e002c57887a724320e1416140318b1e162c003847d087e12c454a8031036e2ca2018c58f0b16001c23e843f09622a5400d8ad50076039c0bc800b15e2011c02b81ab161a00c43b2892d0636)))) (q (q (q (ReplayFast.packedGroup 6 0x43ac5bf40179be637b465a8ddd1a4e433401b84ed09de13142588c81186e07540e080171ba500de40688131eae1e2c09a81e1186e056c0de8cce8027026406981e7002a033433980df002637cc6f68d271bce12fc23b84ed1016204c3ac878b19720784640815b03aa333c6e981bf002f102c6e2401381a6079c00a809d0132037c0a380cd0b0e19cc065816303c21e0c3c4877b0fe6004c6f78d291bd2120c27681e303aa375400b818707d228f200bd06b0976017a009c0d303ce005404c80df02c607843c487f3019a19cc0098d251a46120c25f84ec8027034c0b181e10f121fcc3c1877b0f0e00540f3809d019a161c3398013090613b425f801d03aa373c105840b1b6237041b281bf0382362c6658c33006e04144bd87a71ab602440d4811909ba060a009c75901a600540f3809d028e161c0658de508f2010428d8c7f044a07546e883e90ef61fb40c3856b08a6004c00b818281bf039c58980db96b607540e08bba8133034c00a81e7013a051c2c380cd0ce6032c6a68d4b1a92346424180991a8a496c6a384bf0a36089406d84ed16262d6c0ea81c11a863c5c6a083a901d6279206dd25b1a8e35246a6880f10161f6c3ac877b257e32e4009801718ba060c0ea83e91a85026668c8d490132037c0de80db1849037e2418cbf140a26642878a3b024a209c3b48567057902660a38b1316b607540e081bd1a863c5c6a08cbf0752143c51d89eb0ad227ba00ac0d303ce033433980dd013a0d2c07081d7013235346a58d4919c2147c0ac848302721dd43f980150a86496c07480df037a2d6c277401581a6079c06680dd013a0d2c07081d703b202646708d4b02b2353428f81390ef21f3c3ba87f10fe61dc43be8d191a92120c585810707c6161c33980cb1412089406f925b1a8e12fc57b801509da15bc009905d16b6060c0e083ab1a81037e07481bd16b6037a04cc67301c603940768b5b037a0262076d21909a234a428f8d268133039c65a8ddb01323332072d25b01ca2d6c8d280eb8cd63a0419340e5a432134469485291a45038e67c8cf519ee039c241816303c21e243f984ef09da12ec25f91a519e6496c5b540e18ce6069c0d681ab031e0adc5ad80e101ca0c6c5848287057232f410280e903c21e0c3c2876f1eae038c67a8c1f240233c2071c4d123ea038a074cd4b19c232fc04c8d4481cb2d6c15b80e519c204cc65f40e583c21e243f980e519f233d467b848309de13b45b584bf24b633ca072c13309a2038e667851f19a103866e38d411b8a33bc28f84d081bf2dac61192191a9230942588d4481b7024400440d38196034c06d80dd8aea015206dc0771be612f44ac40d381a6015206bcc390962377a069c0cd01a613cc065857d0aea027410b802d0a6225bc1f786d112b2250c3358f01094a22644b588430c961a6c2ed8e8121763f44254844f12623ee4255834c81a7032c02a8965065e41aa068c9650a8a25ca00ec29f18fa0072066c47300a9032e033805481871b7c0c540bb87be001200fd06f003d02e63898a78816b0fb41c686fa816313340eb40af823a0eba04fc2ff10e9020e4448c7880eb0f6c0cd8074807300e45d98d030a3633f203ac30b0ab901c61ef82f080a7085c233823b22ca136c2a191530139006e33f86890869000600d800115c60c2c0088d3507963ad434f8c5f01821c1c0d3834324c214dc7dc8aaf248a026c61490108003000418580a30182006c0d392f70796014c9489211088a01c414e853b03ae4bb2029c30b014642b2000c30b0686028c00880c1000219a443e8075074644b463a821d0c9a014c34b8e9d0c0501d6185834301464bdc63a83a280030c2c1a380010ac2070a000c30b068e0d0c0518011018200042638eb518ea0bc408a808323260e8c430829d266a161a000c0110b0e3784185834306be027c46087070182028c04485070a121ae400888ed0faa14dc1e183e30702155c0088707032612b4223834d0002175c4af8075129e42d44a6409f86160d0c47683c30702028c008831b003605e41d1811706963b4c26d80d1061902261ad92448037161c008c30b0ae6006c00880fd014602241a184f9013d022609682848023006c0088579011202bc7988eb5162e13ec27c809b080d02be2bc801b162e15cc24c84fb013f026c04e401b8af20c2c27c8463014602c41e58f3109b22dda008c57906163fe419b80af1e62126400880fb09b2157400d834080230cdc05785791e6209f431886291ff21264383818f1b9a00449a883f1013e070a00dc26500350226393918b011215cc374809c8113462c374830b0aba066c09683cb228e02bc1e392f70c521364798808916ee118a029c30b01820a4402982130d9640a2059c70709e20c2c1e58eb50a3208040c9806e8113022424c849120ca3ae41a040b18336244c1318342815f0c2c07e92910147099c546401186160d041fc83fd1ea200440e68b17006709848564011831e0cdc14082830c7218c431488d7025a0c2c1fe83f91ea223341a080c10e0e02bc1798fab17fa028c34b85ad03ae00cc0a68465002102be0f38b16814703f48d6409b872e0e64026408f91c2118481b408b85da4c4a040c58d0cb61b641d8885c80fb0d640f44077855a25ca03ac95b03e22512036c415000900b6013802d0dde0512035c4510566241a033c72708e5) (ReplayFast.packedGroup 6 0x155c1ce807b016e2fb494380d8801331040048e0a81b30e74791802307de3822066ca5d139a1b740c79163019a22644c387bf25ee03744d5882114b1033616e89cd07d60e3486e88f911ea29743318f09034a226c44c889f04561ebc421873d1ce6108406c80cd146903760c786671ffa0f74734812705221aec18b883325de08e2051c3e707de27fa025c3ef14f1010e006897280731bb42e8400d80720cf4021885512e219640068db512d5003601c833d08e6015403080430f5e25c432c864f0096176c2048ed10cda3ce40da822907c603d400682d3127a09bc8448fdf1ee9012e01c804310aa25c476c86411285010e033800b0f9600e44b8870500a224f402589510802018419e922500aa24c484b8fa91d3e030418483df0146013423180fd040e03740534039808624f401c918a80870e9c021830281b7496c377854309261522066c5511c61032e1ff800a81671114028408f862e3d42037c27d0e0e13c4059821300dd01e6060835b06be139a035c2ef1e99018e10b80d280bb075438d404b8016019c025404f89e6014a01ec513150a1eca01bc027032e053200fc2b51475002e0338fb5003e1c840708f131f2e3ce4072800b03ce081c2a5857317ce013c01e8037138500f6027822f007a279c02e8a1c807b257c11f803c809f27ec4eb805d148d00de0338f971396030c01b403d9b4e367c25f8da2803f019c78989710017019c7da80a700c6014400f806701ca3ed4053806b1e72033406d808f03de07b47d482f305ee2dbc5c3804f055e09a401e800b12d224d42d886e900f1007e06d819d003d023e033909d000a07bc41c8c6700ce3ed40538f3901960bdc7d48ecf0432099c49a800a803f019c79c80db00a207bc0cf800518ce20e400f871f126a023a06dc0671f6a029c103407981821ad47d48b871e520dda00fc01f16a901ae853820680a3019c216897100a23dfc78e89390cda4d4a028c067085a25c4033842d12c2036c1fd893900723b144a88965094e159c035896f00a224c41c180a712b20e747cd40518cda00e40338ec50e0a03041ed84a12602142c028810f1fbe01e2035c66500d613944a140db80ce00e4390403b81b6027201cc6e70dd203841fe8039013a029c4b880e107fa1ba4033803901be1b9400083e31e4625bc49c893112ca0bf43808505268d00e601d80e107fa1ba437390a901be1b9407584f309f21604237803907b6004201cc39d06fe00e2075c1a103de00ec03386bb1ffa038c0dc83ca81c734d417a82be8077068407083fd00ce1aec7fe803a81c31ba407680e1073a4d442638f4481c31ba437280ed1d2a1aec07280e101c6019c075908b05e600041bf8e0919260b3c6c940eb80ce03aa076c06701da01ec075c0eb0e4503b603386bb01ca038407186e90dca412461540eb833e4112000c3db000103a61fe8f3d08e60182072c0672471038e8158ff30799037e06f80e1831e019c44040df8dce258206ec53712bd036e0f380671e3a11140dc81b701960bcc07c801e81af269c4cf805d1335034e11d809c819b019c25740cb80ce015419e806701963c7c37483028197019c43e844512b225844a18939019625441c6854d10fa24e4334902312de20f437e852512d5032e033887d1272250c7d390230c961c62047c08f1f523b3c47080ca811f01541e78c450826358c704817501964d4404740cb8bfa33fc71e4099995a27ea04ac4ff09e1000e001850905f10246331801a810719b40338f1c80d319cc239405f8a9602d2020c67308e601a201dc2f3118a015201bc6e9060100be17486551136227c42a873d1dca2d14385401d84ee006e1e986d11dd2225c3e383b3060a40d408482d711361ebc881871110fe0e543ce905305ba42e444a8891012a0e4c06c81e10f061e143ac877b0f1e43440c280931166062432382110529005e1f48334802b09d417f916f07720f8c48e4013802615e402a401381ba005406981e7019a19cc0658587013a051c00981a7035a06ac0e881cf16b6006c00b925b09b60074510802f14463532017ca232365006e5dd8d48802f005c6a68c2518ba49346a24017a19a005c409878b03c2058c0ad8cce802f13b4277808301ae13142058c768027034c00a81e7013a033433980990026496c00b8163003634945d38ad109061e2401b87f3184613ba00dc0d3002a079c04e81470282004c84a8099019a19cc92d80170276006c5c88ddb005e13ac0978ccd0a1e0eb44bd80db18fd00be1b8836916ad006e069801503ce02740a381410026425404c80cd0ce6496c00b81630276161c073848303c21e143c48f570fe613b425d803700760754020805f00361bb4238401b8976051c0a0909509d60a2c04892eb225210c42e5801b06ee0efc0174091828e050484a84eb051632ec66291bf005e0f8432691950b9a218202fc36506d213ac8ef92371ef611ba020cb89026a2a42017c13b028e0ddc017828b07c20a1c8ed8c2f081e30b201dc0e70ce607843c487f309da12ec09d814701fe076c1b0836f007644a411a89668077039c403860f24e600ec690403781ce19cc0f087890fe613b425d925b0276051c0e081bd234a076c1b0837106d60dbc66080370c1e00ec63d84c51bbd00ee07381e10f1200ec93981f3009231aa01bc48f25d644a42198ad9046a1b3402683bd1952)) (q (ReplayFast.packedGroup 6 0x34404f8f231ea2043c17d86bb0cc6035477486fb012e226451d89ad13a21efc421854d1cce20849718a530452298c2ed80ee81ab0f8c79e932c812f198c79186d11dd222643df88430df2176c04b89c7134e0394733852d0452035204bc097000e1512072c9c7134e399c4108229263502f600684d50179034613e808f1e46034432a800d1e7a079c1f1811f0df5034613e808f00a202f2050c739134d027e13e808fa37e003203bc07713e100461ed80108103063c00640778ad227d2032c06907a9010e7aa87b2801b010c368916300ca01dc49e800d010224c4060829d1e32027a040c043011e019403b893d0622225c77c8ffd128625940be808080ef01dc04fc89712ca3be44ac933f1285020699f895880ef250c03b89591132206444d8f73001a010c36880650dfe02844b28503042e25bc2c68e1d1fe2020404f82fb12d61924498862b12550286021832f12c901de4a184a312c90036021866312b2250c02186d1001a259403b8738811f45dc4954085801a01da032c93912b201944b080e50c1a2262032c959010a01944b5893900860fb44a18965094a023c197408592b224e4032896b00861b741f68eeb010a24c417e88990b1624644b240858606003420384c7008224aa032c93900860fb436e88ad1152019449580d10caa3bac17492f10c86226c44f89311752215439e8ee5090a01a41c687630bde015421083cf010a03a407380a1183249ca068c939060601940688931018224ac00680430dba0e3420381a5112a08a49a483cf01a6040482a83c5079203d40c884e08043196c1c6889910861efc44d885107da1b741ab85c30262113c0108e3081cb3c2402140d1925614ac021408f809e25ba032c0650606193c13e8707001a24e402183ed0dba0c64047894301e62594068912f12b10196181893900ca08744a180430dba0fb4775889f0e7a24c417e83830caa346c45688a9006a039421040358c821b741f68eeb11321efc44d88550caa105c0aa867d17521214274803524e5019602189390dba0fb477588990f6a0c0c10e893105fa0e0c32a80650c9e488416d92e504060c92032c3dd06050096032802480c3018401240518ce60142014c6730051013e0278024824b1e4401240b7816e0092066c0cd0049001e003802480030004012406b80d60092091c67323d9048669c802480230044012408b8116009208ec2bf0049045e8d18024822b07fc012411384e2009202fc05f0049044655e8024821f049c012410d863a0092085cd2d0049042669a8024820f4c4c01241058ce61c32081c23500490406556802481ff427c01240fd9e62009207dc5f5004903e62d7802481ef462c01240f58baa0092079c39b004903c6222802481df3ac401240ed91560092075c293004903a6339822c81cb19cc19e40e3850a0092070d2ad0049037e90e802481bb3e1401240d99f4e009206acf7b0049034e2f98024819f17ec01240c58bf2009205cc68d004902ce3358024815319a401240998cce0092046c64d0049021e3258024810b19cc2ff407f89e6009203dc697004901be34f802480cb13cc0c782bf262a001a030d2f9066e00040f280e280bf19ac183405d87b201ba025c06720d500de0338ec48067002c1ff817e80571bbc18a402988e60012012c4730052009401588c112e100ae4fe803314f20fa401586d114ca29348978a16806700947cb8970804b00cc4ed8037017200ac1c68e1b26a244b41ce907300ea0f6c10380a9004900de014804b006600dc53c404b92e200cc53c8a2d0cc202e44ed802b07da0e3402f8e3b1c36081c0e3839d25ee0182019c02901662042015ca65005628b42b58a7912e2002c1fe83ff102100ae014802b14f225c4019803793b6079c069820705ce017a019ca65005629e44b88029149a140c10b8a730db223044fe804b028e11cc0308f01112e322c4dc8a1701b6129481b8a6c805300a44ed803314f2002c1ff89708067296c019856914c900ce52d86db14ca1c3c44b8ef9142e2b74526402b853625c2014c02912e200ac0748a788057296c5328569142e0b24526402986962042013c099149100264dd89a7135a13d44d14007831e079c04e85730aea00042168037000e049c335805d165a075c873809d0ae619ac2ba8307073a00242ad85171e4635641878026801302742b9866b0aea0c1c1ce808502e631d462f80130d3e2c047dc8227104a112c6098f231a0e38541618e0a800f079c04e85730aea00dc000839d031e19cc01991a503aa001c043808500fe05cc06781c3005600a404683dd088e08e410f90ad0012004a019c39d03ae3b0c2e7895f132a34c470d8d5919ae38540328c92800f079c04e85730aea00dc000818f234a075403d8517000e033c06a839d1e46009e6988d59249e341a003c1e7013a063c2ba8573006e469403d855703aa00041ce8673005600a4013808d018a111c98b804d0386090c1ee803300261a7c0038d170013304c58a8419001100ce2238b95073a3aec5f680331d6211ac5c5846d18262d7c187927280f700045f892110ab6033c571802705e24c5c1ee81c2806f079c0c781db03b205b403d9211051e00dc067407b83ce00040c78f3d03b6439c14581d902da1ea421681430a7614d405b807b0d6a0f340528d3480f71c1c03d83bc816f19ac064838a80f7) (ReplayFast.packedGroup 6 0x260328027007e00d40138041002e267c4d583e9135a15a4004401780820b94032801700a20fa402a8a5300421b6c3208ba90bb623848798a6080ab079c1f48021193223bc32083df1136226444b87ff10aa206477c867b267e176c0be88e10972295a028c9f1016227d2020c03505ca019400b8041133e27d40f383ef00aa27a4031802113f6022432086d91751010600b803505ca0fa402089ad00a2269402ac56b00cd01460f38063004226dc3208050808301841f4803500ca009c0348041003e4bec1aa880880830194172805507be079c28b82190612051c091861b03ae069c0c680b9008201e2030c1e707d20b9403280630042190404486d1175100d6032803509aa005c030907b13e9018603080ab1446032c17f83d10331032e00b803500ca135405589f10163326401040ab80c2005c032803509aa009c83d89e90ad600dc033c5bf0041018600b8065006a13541728027004219042518c9900ce028c030406793e20f4413b917a80c3079c031804700a31b6441a404793f60f440d84035806a0c6c0328027002e023c83d89bc806b1954172915d07da0e0c17e92211132227c68d87b50e7a011c1948421006a008201fc05d011d009e0288026805f185430e82ff07a20fa462683b28033288c0f58a2e802f006400b89a7143e00fc51a90df0daa01844f68051005e2942030c3d105fe03943558a50805f00fc51a8a3b0cae3e7c47488e500c200ba01fc03f13da014452880611182260c97889c680c3014452884d50042271c34a9042807f195c1e882ff007629441728b650fb2109c62389c680770bfc1e88a3b0ad6066200bc019134e046c52881e7007e28d40318a49002e260c047803a802f4bc400b89c7118227b2017c98307ae0fbc017403f8236294451d90df004219547cf88971df215a47c3403b93da0bfc1e882e50a8e2d9436c89c7042e292200cca3b003201744f6803b143e046c52883e903ce00fc4328893235e3c0451a8063149100fe01084a30c82079c08d8a5100ba27b43818061228a00fc524889b00c646bc51a406180ba09dc4f6403f8042190432a914510de2924521866f206e1134470401980ba27b401d8a1f023629441f48655130631cc174864304ea1c4454580192206219420d841f0c3e19f201dc05d0076260c6398a3b00ba27b413a8643094e45ec0728a50807701744f6803b01ca271c528915d007e226a01dca3b061212ec02e89ed094e00ec52883e91e2a226c42a80610702223c521826d10760082030c30900ba27b46d58a430b1618fc969405da5f2019201fc241004100de46080a280671964019802703d100ce013802114ce00cc0be89ff07ce1a8c5284033804e00344ff802107ce00cc2c5858d14e229dc01b886b137500de376804b07aa29fc7e3403385ca09dc53384a303ce1c0c320839f15021f743d587cb1036200416a9225017e26ec1848a5103b6075c1b0806507be36ac25c8a70804f00cc01086e700ce00dc81180b1004e27ec272803f0196003201fc58d0c8202c42ca849f0bc226f401f886507e900860108a190016003402880e513c1004600880608083051c57440299ff20032010c0211382035c0208a090db6282c2b480ab13c248cc44b87c7244a268c1ef83091132210c0148a030f6601741c08fef1421017644d88511132010450480211382017408b8885142900a61ef802881af25fc05589e101230fa413a8090815700844e0800d1ff213544d1917712fd0176421881f03ea1e8c08b85bd1429010602089a3015600844e0800d118221ac4f04041815601041ef8064808300844e080ab00822784032802981ce00a2020c70911820f6c06b805d008225fa055c00d0042270450188c113c2051c06d86d101de0fa483d8ee91346226c4288277003625fc054903707be284446d821900d601342ab80fb0a86127450a40218e121bfc1a586dd07da03a45048a0b0042280495884a71136329c04b87af12fe03c468e86a90a56285450889a30dd6021c05540f18e120d2c653809700c900861f680e9141203bc36e800d1dd2079c0318a15045e0082077c6550cb6198450a804f140103a65058569244e2264421890d1405039e1f483cf193a1b4447792f506122264508884311c24c447f740e58016046c01d40d783260a0c1e040d59612019478b800681a3439c0e140b9868a0a9c1a140b1807627a2054c63704fe09ec27e409f811a0424744809e8087010c2a686d50a0202a437b85db1ed2226c44c88971ee6206477c8e1f0a222b745308439269e021c81b810d043616ca054c6d51ea9010e36a8042814f2d3c557806e8113176c47087a0810702e4778403b804e00ce05380330019009e00680830cb202240288fc900ce032c01d80650a96009c369886b05ca178413b91b701ae01544e28105094e238437b89d510de221a044c051001a032c00f403b819600ea005c0a90e0a002c03380f1001a03dc09283ff02361ab435d86b90dca079c0198be70ae648445f8808902260bc4046807b099a472492f8dab02da05cc79180b10b5206ac0d686771c0232246ff8cd51aa612dc61e40bd83ce003204fc08d0241025e04b92f90019025e0478e690019023e06880bd04fa025c0478a0b1406140c4d186d10dfe270417e83ed20ba28547a890c50d6a1aec44c80ed0a46284204bc0bd0da2))) (q (q (ReplayFast.packedGroup 6 0x12a42998312808f43ec4f4402980120034018803d06360f3c78b8b09011a0374006831b00620f3c78b80290cee0f4419989ec805f0024001800d006200f418d86db005e0f3c78b8b09011a03740148505014641f433b4029805227d2017c047005e010687d89f4805f00242b48047000600f4020808d01ba243c33189e9005e4032020c04700060102023c00900060034018803d004b46fc1fc818f004a03f40528d84806300240188007001900c618d80311e460e7402a80ab1c1100f62ed8905000100ae5ac8ab109a22aca00ec01d04320132014c3d1135900460048010801f06f40e08342800700a404b800100061b4400789ad13124d3c840400f80021b44007802907de025c001800d237e230401e826f0cc6458c44d88990f5e207c421802b017e34dc16c8e7305c60b8402489771162261c7388bef0ad2153c056402b87f2063c6c24029800600ac4cf80470722000436888cf11960fbc3318bef22c60ed40b18899113e210c39e80291585011e004800d00062c2404683cf0056267c1c880010da2233c46589f5001e023c01084a307de198c8b183b51136226444f854b0f5e210c39e8ac30bb6121c02c89f90b16177c32285ed008e217407f826f04520d2415d82db08420b44303928480b300043688b090042198c4f68739066601dc33b86ef028e150c537845d00e6330c2a482148057003c0018059135a00ac00086d107d2017401080630001017600086d107d215a42b589ab0cee085c4d389b70042407c281905d0946225c1d5907680570024000800300b21b444d683e9001e00340f3805d05f601942b4856b135626940a380b300fe085c4d389b70cc6024480f8277076e25dc44d817d14de1ebc077802101b602fc25284a921720b644d982db045203847078aa1019e3b2c015406580020fa400086d10042018e89789a680bb151c000405991760002025c001025227c201ec3cf01a900a62438dbc8007000c01e898900b200a4001803d1312016451d808100950166000809113e900f6004800100061b4451d83df012e007c4fa83090432236c1f480eb14c2014c774889b11323dcc40c8843007a294c00e804d01f6298c7f8802080a7198c000404f80120004330865b144a013c531404b8012000436880c1003e274404b830b07b602e44c48663034a02d4117854d14c60aac066403983ce03ba016c3ef00010056000807d06f22022001c00d000637340518015005a15d400780211106128c27f8023007100b6004807f03ce050c2ba800f1106182c8d4814708ba012c0ee4003801200340f383e3002a15d42bc800f0042220c305802d06123fe43778147094613fc35f85070a86008c01c805308ba012c077808302fa06b40c681a700060d1c1018563000220bc39d8f73113a3c04534404b8012051c06380b7009a026c119403980120c24000801b143e1b448b1808d07be03ac054889b268228a2011c0010da241f200ec00907be02a4035401b8002198c4c0801d13d100560068001001e00847fc801500b228d200ac00906120004368912f0ad227c4331901f04ee006c44d8987158a03ac52b400f8aea15f404e400180f6003c07280790232032c004830b00020f6c03a80110161003e03d8009001e01c43778061011e008c043803900d20084251800d028e036c025806301ae09d43248015018244cc076820300ce0a5c2c6865f2319005601c80690096018c13a80d7001e01c4006814703ce0184010805d07c20bfc00a82df0f9205f43da81d7015e0342025c00900c2003c0388023007201a4006814701b6140c047903700ba0e4417f922507761f241018e1d10be034c0334039801e01c4460800c804702f400480610a06003c038811900460084044800100d200e4032807f009e161c033854b0b2500e621d86450946162c28189230bd6206c3fc91aa801f145c01c801300161b54032854b00c20084714800f011100e628b80e90096021436a8061004238a401c8088810b0024005808503ce044201cc009010e003c032807f01b2037c2c38269018a118a007c0090186003c033844f0132034c01c40e7a1be140c51a401987de039a005c00b003100de00580368147002c05140cd8016033203ec00b00f9008e005802281e3002c2cb40ef80160f92074c00b03f1039e005931881cb002c0f440d780164aca065c00b0eed02e600590728163002c97640ab801626fa047c00b1f8902260058a7080f7002c52840798016277a038c00b14b901a600589fe80cf002c53b4065801628ba031c00b132501860058a6680bb002c4dd40558016100a020c31b00ad002e004800a8027004c249800900fe02cc94440138012002c03f921117e2152c2bb857500be00842ad80550082297436a805d13fe0024005807f0166004c63a808d01ba176c0e989bb00e2236a009c00b0026041c69d405d8012002c04b8d3b05e2004a02ac009001601440f489df00021dda028c6d11ebe0024791838d018227444e6901315ba275441680870b49010601080090da20104529850307de198c8b186fb076a226c44c89ab1ee6206442180c11c3e1bdc52b85db01f101060048042807f15a489040358c4a18b403d40338166439c81c810a804f07047248c4f09623982004c0090019005e1ef88da8013002400b805d0065005e013800900ca26ec047886b13fd) (ReplayFast.packedGroup 4 0xf3c00c802d134a007400d4019800215ac86d873b113a00dc38a40058006008400080190ad6009c0024019804a000c4d280bb005d0056004800d000e006400a402f918200b400d402981c615cc00481e7013a1bbc0a381030531005e004807f03ce04442ab8011002606b40df8039018e03240268221014d002e0058a3b00420024529804300c1002e00180210002004c368800d005200b48978017001500a6012800d000600840738001134e28d4008856913da0fa483f88971df23e1a00bc00903ce01fc088805f0ab5004e014802f02e605e41c480170002004c4f680911305004e017817302f200a41c48017004200042ac8013006228944fa8093131100c601785590026002c010805b000100a60128021005e156400086d11356269c01f89ac802f0094010802f0ab200043688029012e005c4d589a7135a267c2b48044805f000c0128009005e000436881ed0b0e01fc01089a5135a15ac33080a0805f00a40f6812d073205ec006402983da0274012854b005203c479186d11ebd00a60b9817907121564010854b0002014403e402580020024001800d006200f401280030052010401780030052003401a804701460de401d89ec806b00240f38031007a02cc03f811101be037408a806f006a04742a586cd1daa023481c887b0096)) (q (ReplayFast.packedGroup 2 0x79c00185870aae152c01080010a2e004c00289ad009e28941f78011016a1bec00f89f507021bbc0a3830901260dec00780db07ee2624015825917d6027a002c025001a002c0018001000a269c50f801107de15ac03e8023182a0252002c025001600340f380030b0e155c00980151182051c02980db000a) (q (ReplayFast.packedGroup 1 0x161c2ab80130166022c0198b2d09520084558800100ad001e00488c1000d00060f380030b0e00b42a58001002e198c03686fa800b0094004800b001a) (ReplayFast.packedGroup 0 0x480010016003403f801300510006004800b001a079c0018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29827 : (runProg 6 (evenMask 217) (s29827,get4 s29827 0) p29827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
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
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h58 h60 h62 h64 h78 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29827 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z5661 u62 62) u102 102) u126 126),Z859,Z859⟩,⟨(R (R Z1600 u87 87) u96 96),Z6654,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2715,(R Z7694 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z5954,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),Z6977,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2891⟩,⟨⟨Z387,(R (R (R Z4643 u62 62) u109 109) u126 126),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z6232 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z7243,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z619,(R (R Z5146 u62 62) u126 126),Z619,Z619⟩,⟨Z1394,Z6457,Z1394,Z1394⟩,⟨(R u112 Z2498 112),(R Z7530 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z913,(R Z5716 u106 106),Z913,Z913⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6763 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7740 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4080 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1105,Z6010,Z1105,Z1105⟩,⟨(R u53 Z1877 53),Z7016,(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2911⟩,⟨⟨Z456,(R (R Z4729 u62 62) u126 126),Z456,Z456⟩,⟨Z1302,Z6301,Z1302,Z1302⟩,⟨Z2198,Z7335,Z2198,Z2198⟩,(R Z3260 u111 111)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5353 u102 102) u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1444 u124 124),Z6494,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2581 u58 58),(R Z7620 u111 111),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u87 87),(R Z5775 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1736,(R Z6838 u64 64),Z1736,Z1736⟩,⟨(R u53 Z2756 53),(R Z7800 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u23 Z291 23),(R (R Z4361 u62 62) u126 126),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1127,(R Z6090 u111 111),Z1127,Z1127⟩,⟨Z1984,Z7071,Z1984,Z1984⟩,(R u121 Z2941 121)⟩,⟨⟨Z531,(R (R Z4993 u15 15) u102 102),Z531,Z531⟩,⟨Z1336,Z6350,Z1336,Z1336⟩,⟨(R Z2236 u111 111),Z7424,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3351⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z5452 u62 62) u102 102) u126 126),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1485,Z6537,Z1485,Z1485⟩,⟨Z2635,Z7645,Z2635,Z2635⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3809,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5826 u62 62) u109 109) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z6940,Z1802,Z1802⟩,⟨(R u53 Z2820 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4567 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z6150,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z2029 u111 111),Z7190,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5027 u15 15) u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1373,Z6406,Z1373,Z1373⟩,⟨(R Z2318 u46 46),Z7459,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3390⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z5530 u62 62) u102 102) u126 126),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6578,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u60 Z2671 60),Z7665,(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R (R (R Z5678 u62 62) u102 102) u126 126),Z879,Z879⟩,⟨(R u32 Z1608 32),(R Z6670 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2722 53),(R Z7704 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3863,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1084,Z5970,Z1084,Z1084⟩,⟨(R u68 Z1848 68),Z6982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2896⟩,⟨⟨(R u1 Z404 1),(R (R Z4685 u62 62) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),Z6246,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R Z7256 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3211⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5170 u62 62) u109 109) u126 126),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),Z6464,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2507,Z7570,Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5741 u62 62) u126 126),Z917,Z917⟩,⟨Z1680,(R Z6792 u64 64),Z1680,Z1680⟩,⟨(R u117 Z2741 117),Z7746,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4113 u15 15) u62 62) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,Z6030,Z1114,Z1114⟩,⟨(R u117 Z1909 117),(R Z7024 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z466 u14 14),(R Z4917 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1312 u58 58),Z6309,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2207,(R Z7340 u111 111),Z2207,Z2207⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨(R u78 Z686 78),(R Z5381 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,Z6506,Z1450,Z1450⟩,⟨Z2600,(R Z7632 u64 64),Z2600,Z2600⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3783,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z6858,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2763 53),(R (R Z7816 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z322,Z4368,Z322,Z322⟩,⟨(R u23 Z1136 23),Z6110,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1995,Z7109,Z1995,Z1995⟩,(R u121 Z2945 121)⟩,⟨⟨Z540,(R Z5003 u15 15),Z540,Z540⟩,⟨Z1340,Z6361,Z1340,Z1340⟩,⟨(R Z2241 u111 111),Z7428,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3357⟩,⟨⟨Z736,(R Z5472 u106 106),Z736,Z736⟩,⟨Z1497,Z6545,Z1497,Z1497⟩,⟨Z2648,Z7650,Z2648,Z2648⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R (R Z5855 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,(R Z6958 u64 64),Z1813,Z1813⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1197 32),(R Z6168 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z7220,Z2046,Z2046⟩,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z577 68),(R Z5042 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1377,Z6422,Z1377,Z1377⟩,⟨Z2413,(R Z7471 u111 111),Z2413,Z2413⟩,Z3417⟩,⟨⟨(R u112 Z791 112),(R (R Z5540 u62 62) u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 Z1557 32),Z6602,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2679,(R Z7670 u111 111),Z2679,Z2679⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,(R (R (R Z5696 u62 62) u102 102) u126 126),Z888,Z888⟩,⟨(R u32 Z1614 32),(R Z6686 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2726 53),(R Z7715 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z5984,Z1093,Z1093⟩,⟨(R u68 Z1857 68),(R Z6989 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2903⟩,⟨⟨(R u65 Z422 65),(R (R Z4701 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z6258,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7280 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z631 78),(R (R Z5188 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6472,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7586,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5755 u106 106),Z941,Z941⟩,⟨(R u65 Z1698 65),Z6821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),Z7761,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4181 u62 62) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1118,Z6050,Z1118,Z1118⟩,⟨Z1937,(R Z7030 u64 64),Z1937,Z1937⟩,(R u121 Z2932 121)⟩,⟨⟨Z493,(R (R (R Z4950 u15 15) u62 62) u126 126),Z493,Z493⟩,⟨Z1322,Z6318,Z1322,Z1322⟩,⟨Z2213,(R Z7352 u64 64),Z2213,Z2213⟩,Z3321⟩,⟨⟨(R u78 Z690 78),Z5404,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1464,Z6514,Z1464,Z1464⟩,⟨Z2608,Z7636,Z2608,Z2608⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z6883 u64 64),Z1782,Z1782⟩,⟨Z2806,Z7821,Z2806,Z2806⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4416 u62 62) u126 126),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u23 Z1150 23),Z6122,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2007,(R Z7115 u111 111),Z2007,Z2007⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z546,(R (R (R Z5010 u15 15) u62 62) u126 126),Z546,Z546⟩,⟨Z1358,Z6374,Z1358,Z1358⟩,⟨(R u60 Z2256 60),(R Z7433 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3375⟩,⟨⟨Z743,(R (R (R Z5486 u62 62) u109 109) u126 126),Z743,Z743⟩,⟨(R u32 Z1501 32),(R Z6557 u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2660,Z7654,Z2660,Z2660⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5862 u62 62) u126 126),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1817,(R Z6968 u111 111),Z1817,Z1817⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),Z4600,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6193,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u112 Z2061 112),Z7230,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5052 u15 15) u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1386,Z6442,Z1386,Z1386⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z7487 u64 64) u111 111),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3424⟩,⟨⟨Z811,(R (R Z5557 u62 62) u126 126),Z811,Z811⟩,⟨(R u23 Z1564 23),Z6622,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2689,(R Z7677 u64 64),Z2689,Z2689⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R (R (R Z5707 u62 62) u102 102) u126 126),Z901,Z901⟩,⟨(R u32 Z1623 32),Z6716,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2731 53),(R Z7726 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3883,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1100,Z5994,Z1100,Z1100⟩,⟨(R u68 Z1863 68),Z7009,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2907⟩,⟨⟨(R u65 Z431 65),(R (R Z4713 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z6282 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,Z7295,Z2193,Z2193⟩,Z3244⟩,⟨⟨(R Z651 u109 109),(R Z5319 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1423,(R Z6490 u64 64),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5764 u106 106) u109 109),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1712,(R Z6826 u111 111),Z1712,Z1712⟩,⟨(R u117 Z2751 117),(R Z7790 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4275 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1123,Z6070,Z1123,Z1123⟩,⟨(R Z1949 u46 46),Z7038,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4964 u15 15) u62 62) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1328,(R Z6338 u111 111),Z1328,Z1328⟩,⟨Z2224,(R Z7410 u64 64),Z2224,Z2224⟩,Z3331⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5413 u62 62) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1472,(R Z6530 u64 64),Z1472,Z1472⟩,⟨Z2613,Z7641,Z2613,Z2613⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3803,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R Z5809 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z6914 u111 111),Z1790,Z1790⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7831 u64 64) u111 111),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4516 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u23 Z1155 23),Z6134,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2024 u111 111),(R Z7136 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,(R Z6390 u111 111),Z1367,Z1367⟩,⟨(R u112 Z2275 112),(R Z7443 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3382⟩,⟨⟨(R Z754 u111 111),(R (R Z5501 u62 62) u126 126),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1531,(R Z6566 u64 64),Z1531,Z1531⟩,⟨Z2665,(R Z7659 u64 64),Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),(R (R Z5871 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),Z6973,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4615 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1234 u96 96),Z6210,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2073 112),(R Z7235 u111 111),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R u68 Z592 68),(R (R Z5100 u62 62) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z6451,Z1390,Z1390⟩,⟨(R u112 (R u110 Z2494 110) 112),Z7501,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3430⟩,⟨⟨(R u65 Z843 65),(R (R Z5575 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,Z6634,Z1591,Z1591⟩,⟨Z2704,(R (R Z7686 u64 64) u111 111),Z2704,Z2704⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R (R Z5670 u62 62) u102 102) u106 106) u126 126),Z864,Z864⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6662 u111 111),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2716 u124 124),(R Z7696 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5958,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),(R Z6979 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2892⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4644 u62 62) u109 109) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),Z6234,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),(R Z7245 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z5155 u62 62) u106 106) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),Z6458,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2499 112),Z7533,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,(R (R Z5723 u62 62) u126 126),Z914,Z914⟩,⟨Z1659,Z6767,Z1659,Z1659⟩,⟨(R u117 Z2738 117),Z7742,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4088 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,(R Z6018 u111 111),Z1108,Z1108⟩,⟨(R u53 Z1879 53),Z7017,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4730 u62 62) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1305,Z6302,Z1305,Z1305⟩,⟨Z2200,Z7336,Z2200,Z2200⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5361 u62 62) u102 102) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6497,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2582 u58 58),(R Z7622 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R (R Z5777 u62 62) u106 106) u126 126),Z970,Z970⟩,⟨Z1738,(R Z6847 u64 64),Z1738,Z1738⟩,⟨(R u53 Z2757 53),Z7801,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4362 u62 62) u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1128,Z6094,Z1128,Z1128⟩,⟨Z1985,Z7077,Z1985,Z1985⟩,(R u121 Z2942 121)⟩,⟨⟨Z532,(R (R (R (R Z5000 u15 15) u62 62) u102 102) u126 126),Z532,Z532⟩,⟨Z1337,Z6354,Z1337,Z1337⟩,⟨(R Z2237 u111 111),Z7425,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3352⟩,⟨⟨(R u78 Z699 78),Z5460,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1487,Z6538,Z1487,Z1487⟩,⟨Z2639,Z7646,Z2639,Z2639⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5830 u62 62) u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,(R Z6943 u111 111),Z1803,Z1803⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7842 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4572 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z6158 u111 111),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2030,Z7191,Z2030,Z2030⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z564 4),(R Z5028 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1374,Z6409,Z1374,Z1374⟩,⟨(R Z2320 u46 46),(R Z7460 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3412⟩,⟨⟨(R u78 Z785 78),(R Z5531 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,⟨Z2673,(R Z7666 u64 64),Z2673,Z2673⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R (R (R (R Z5685 u62 62) u102 102) u109 109) u126 126),Z882,Z882⟩,⟨(R u32 Z1609 32),(R Z6678 u111 111),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2723 53),(R Z7711 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3864,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,Z5974,Z1087,Z1087⟩,⟨(R u68 Z1851 68),Z6984,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2898⟩,⟨⟨(R u65 Z415 65),(R (R Z4686 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z6250,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7271 u64 64),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3230⟩,⟨⟨(R u78 Z626 78),(R (R Z5181 u62 62) u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1400 32),Z6466,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7571,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z922 23),(R (R Z5745 u62 62) u126 126),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u65 Z1689 65),(R Z6805 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),(R Z7747 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,(R (R (R Z4114 u15 15) u62 62) u126 126),Z225,Z225⟩,⟨Z1115,Z6034,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z7025,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4919 u15 15) u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,Z6310,Z1316,Z1316⟩,⟨Z2208,(R Z7342 u64 64),Z2208,Z2208⟩,Z3317⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5388 u62 62) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1453,Z6509,Z1453,Z1453⟩,⟨Z2601,Z7633,Z2601,Z2601⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z5782 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6861,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2780 117),(R Z7817 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4413 u62 62) u126 126),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u23 Z1137 23),Z6114,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1998,Z7111,Z1998,Z1998⟩,(R u121 Z2981 121)⟩,⟨⟨Z541,(R (R Z5004 u15 15) u109 109),Z541,Z541⟩,⟨Z1341,Z6362,Z1341,Z1341⟩,⟨Z2242,Z7429,Z2242,Z2242⟩,Z3359⟩,⟨⟨Z737,Z5477,Z737,Z737⟩,⟨Z1498,Z6546,Z1498,Z1498⟩,⟨Z2649,(R Z7651 u64 64),Z2649,Z2649⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),Z5856,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,Z6959,Z1814,Z1814⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1198,Z6170,Z1198,Z1198⟩,⟨(R Z2052 u48 48),(R Z7224 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5045 u15 15) u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1379,Z6426,Z1379,Z1379⟩,⟨Z2415,(R Z7476 u111 111),Z2415,Z2415⟩,Z3418⟩,⟨⟨(R u112 Z793 112),(R Z5542 u106 106),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6606,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u60 Z2680 60),(R Z7672 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R Z5698 u102 102),Z895,Z895⟩,⟨(R u32 Z1617 32),(R Z6702 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2727 53),(R Z7720 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3880,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1096,Z5986,Z1096,Z1096⟩,⟨(R u68 Z1859 68),(R Z6991 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2904⟩,⟨⟨(R u65 Z424 65),(R (R Z4702 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7282 u64 64),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z633 78),(R (R Z5192 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6474,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,(R Z5756 u106 106),Z945,Z945⟩,⟨(R u65 Z1700 65),Z6822,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),(R Z7762 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,(R (R Z4182 u62 62) u126 126),Z251,Z251⟩,⟨Z1119,Z6058,Z1119,Z1119⟩,⟨Z1940,(R Z7034 u111 111),Z1940,Z1940⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z514 u15 15),(R Z4951 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1325,Z6322,Z1325,Z1325⟩,⟨Z2217,(R Z7361 u64 64),Z2217,Z2217⟩,Z3323⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5406 u62 62) u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1469,Z6515,Z1469,Z1469⟩,⟨Z2609,Z7637,Z2609,Z2609⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5794 u62 62) u109 109) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R Z6900 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2807 53),(R Z7822 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4480 u102 102),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u23 Z1151 23),Z6126,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2009,(R Z7117 u64 64),Z2009,Z2009⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u4 Z548 4),(R Z5011 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z6377,Z1363,Z1363⟩,⟨(R u60 Z2258 60),Z7434,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3376⟩,⟨⟨Z745,Z5494,Z745,Z745⟩,⟨(R u32 Z1502 32),Z6561,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2661,Z7655,Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R (R Z5864 u62 62) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1818,(R Z6970 u64 64),Z1818,Z1818⟩,Z2859⟩,⟨⟨(R u68 Z371 68),Z4608,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6194,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u112 Z2064 112),Z7231,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5056 u15 15) u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1387,(R Z6446 u64 64),Z1387,Z1387⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7488 u64 64),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R Z5562 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R Z6626 u64 64),Z1566,Z1566⟩,⟨Z2693,(R Z7679 u111 111),Z2693,Z2693⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z905,(R Z5708 u106 106),Z905,Z905⟩,⟨(R (R u32 Z1628 32) u64 64),Z6725,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2732 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1102,Z5998,Z1102,Z1102⟩,⟨(R u68 Z1864 68),Z7010,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2908⟩,⟨⟨Z436,(R (R Z4714 u62 62) u126 126),Z436,Z436⟩,⟨Z1288,Z6286,Z1288,Z1288⟩,⟨Z2194,Z7296,Z2194,Z2194⟩,Z3246⟩,⟨⟨(R u78 Z679 78),(R (R Z5325 u62 62) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1441 u96 96),(R Z6491 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2560,Z7612,Z2560,Z2560⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3757,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z966 u87 87),(R (R (R (R Z5766 u62 62) u106 106) u109 109) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1729,(R Z6828 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2752 117),(R (R Z7795 u64 64) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4305 u62 62) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1124,Z6074,Z1124,Z1124⟩,⟨Z1977,Z7042,Z1977,Z1977⟩,(R u121 Z2938 121)⟩,⟨⟨Z525,(R Z4965 u15 15),Z525,Z525⟩,⟨Z1329,Z6342,Z1329,Z1329⟩,⟨Z2225,Z7412,Z2225,Z2225⟩,Z3337⟩,⟨⟨(R u78 Z695 78),(R (R Z5417 u62 62) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1473,(R Z6531 u64 64),Z1473,Z1473⟩,⟨Z2621,(R Z7642 u64 64),Z2621,Z2621⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3805,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R (R Z5812 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1791,(R Z6916 u64 64),Z1791,Z1791⟩,⟨(R u53 Z2817 53),(R Z7832 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4538,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,Z6138,Z1182,Z1182⟩,⟨(R Z2025 u111 111),(R Z7162 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z5020 u15 15) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1368,Z6394,Z1368,Z1368⟩,⟨(R (R Z2292 u106 106) u124 124),Z7445,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3384⟩,⟨⟨(R Z755 u111 111),(R (R Z5504 u62 62) u126 126),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u78 Z1532 78),(R Z6567 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2666,Z7661,Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z5914,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),Z6974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R Z4616 u62 62) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z6214,Z1235,Z1235⟩,⟨(R u112 Z2076 112),(R Z7237 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z595,Z5101,Z595,Z595⟩,⟨Z1391,Z6453,Z1391,Z1391⟩,⟨(R u112 (R u110 Z2495 110) 112),Z7502,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3441⟩,⟨⟨(R u65 Z845 65),(R (R Z5579 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1592,(R Z6642 u111 111),Z1592,Z1592⟩,⟨Z2705,(R Z7687 u64 64),Z2705,Z2705⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z5671 u102 102) u106 106),Z873,Z873⟩,⟨(R (R Z1603 u87 87) u96 96),Z6666,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2717 u124 124),Z7699,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),Z5962,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1837 4),Z6980,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2894⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z6242,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z7246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5156 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1396,Z6459,Z1396,Z1396⟩,⟨(R u112 Z2500 112),(R Z7538 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R (R Z5730 u62 62) u109 109) u126 126),Z915,Z915⟩,⟨(R u1 Z1663 1),Z6781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),Z7743,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4092 u15 15) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1110,Z6022,Z1110,Z1110⟩,⟨(R u53 Z1881 53),Z7020,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4731 u62 62) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1310 u58 58),Z6305,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2202,Z7337,Z2202,Z2202⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z684 78),(R (R Z5371 u62 62) u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6498,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2585 u58 58),(R Z7626 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z5778 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1741,(R Z6855 u64 64),Z1741,Z1741⟩,⟨(R u53 Z2759 53),(R Z7805 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z309,(R (R Z4363 u62 62) u126 126),Z309,Z309⟩,⟨(R u23 Z1134 23),(R Z6098 u64 64),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1986,(R Z7081 u64 64),Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨Z535,(R (R Z5001 u15 15) u102 102),Z535,Z535⟩,⟨Z1338,Z6357,Z1338,Z1338⟩,⟨(R Z2238 u111 111),Z7426,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3353⟩,⟨⟨Z732,(R (R Z5462 u62 62) u126 126),Z732,Z732⟩,⟨Z1495,Z6541,Z1495,Z1495⟩,⟨Z2645,Z7647,Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5833 u62 62) u109 109) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,(R Z6945 u64 64),Z1805,Z1805⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7847 u64 64) u111 111),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z6162,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2033,Z7197,Z2033,Z2033⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5034 u15 15) u62 62) u109 109) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1375,Z6410,Z1375,Z1375⟩,⟨Z2321,(R Z7467 u64 64),Z2321,Z2321⟩,Z3413⟩,⟨⟨(R u78 Z786 78),Z5533,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1554 32),(R Z6590 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u60 Z2674 60),Z7667,(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z885,(R Z5693 u102 102),Z885,Z885⟩,⟨(R u32 Z1611 32),Z6682,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2724 53),Z7712,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1088,Z5978,Z1088,Z1088⟩,⟨(R u68 Z1853 68),Z6985,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2899⟩,⟨⟨(R u65 Z418 65),(R (R Z4687 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z6253,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z7272,Z2140,Z2140⟩,Z3231⟩,⟨⟨(R u78 Z627 78),(R (R Z5185 u62 62) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z6469,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7576,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z930 23),(R (R Z5748 u62 62) u126 126),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u65 Z1692 65),Z6818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),(R Z7753 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z228,(R (R (R Z4115 u15 15) u62 62) u126 126),Z228,Z228⟩,⟨Z1116,Z6042,Z1116,Z1116⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z7026 u64 64),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z478 78),(R Z4920 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,Z6313,Z1317,Z1317⟩,⟨Z2210,Z7344,Z2210,Z2210⟩,Z3318⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z5395 u62 62) u109 109) u126 126),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1455,Z6510,Z1455,Z1455⟩,⟨Z2602,Z7634,Z2602,Z2602⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6873 u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2783 117),Z7818,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z329,(R (R Z4414 u62 62) u126 126),Z329,Z329⟩,⟨(R u23 Z1143 23),Z6118,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2000,Z7112,Z2000,Z2000⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z543,(R Z5006 u15 15),Z543,Z543⟩,⟨Z1349,Z6366,Z1349,Z1349⟩,⟨(R u60 Z2245 60),(R Z7431 u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3372⟩,⟨⟨Z739,(R (R Z5479 u62 62) u126 126),Z739,Z739⟩,⟨Z1499,Z6549,Z1499,Z1499⟩,⟨Z2658,Z7652,Z2658,Z2658⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1018,(R (R Z5858 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1815,Z6964,Z1815,Z1815⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z365 68),(R Z4586 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,Z6174,Z1221,Z1221⟩,⟨(R Z2055 u48 48),Z7227,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z581 68),(R Z5046 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1381,Z6430,Z1381,Z1381⟩,⟨Z2418,(R Z7478 u64 64),Z2418,Z2418⟩,Z3420⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1560 32),Z6610,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u60 Z2681 60),Z7673,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5700 u62 62) u102 102) u126 126),Z897,Z897⟩,⟨(R u32 Z1618 32),(R (R Z6708 u64 64) u111 111),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2728 53),(R Z7722 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3881,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1097,Z5989,Z1097,Z1097⟩,⟨(R u68 Z1860 68),(R Z7000 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2905⟩,⟨⟨(R u65 Z427 65),(R (R Z4704 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z6266,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7290 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3235 u64 64)⟩,⟨⟨Z637,Z5316,Z637,Z637⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6486,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7595,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3750,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z952,(R (R (R Z5759 u62 62) u106 106) u126 126),Z952,Z952⟩,⟨(R u65 Z1703 65),Z6823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2748 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4186,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1121,Z6061,Z1121,Z1121⟩,⟨(R Z1945 u46 46),(R (R Z7035 u64 64) u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z515 u15 15),(R Z4952 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,Z6326,Z1326,Z1326⟩,⟨Z2219,(R Z7387 u64 64),Z2219,Z2219⟩,Z3325⟩,⟨⟨(R u78 Z692 78),Z5408,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1470,Z6526,Z1470,Z1470⟩,⟨Z2610,Z7638,Z2610,Z2610⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3800,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),Z5802,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z6910,Z1788,Z1788⟩,⟨(R u53 Z2808 53),(R Z7824 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4498 u102 102),Z334,Z334⟩,⟨(R u23 Z1153 23),Z6129,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2010,Z7118,Z2010,Z2010⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u4 Z551 4),(R (R Z5012 u15 15) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,Z6378,Z1364,Z1364⟩,⟨(R Z2264 u48 48),Z7435,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3378⟩,⟨⟨Z748,(R (R Z5497 u62 62) u126 126),Z748,Z748⟩,⟨Z1505,Z6562,Z1505,Z1505⟩,⟨Z2662,(R Z7657 u111 111),Z2662,Z2662⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z5865,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z6971,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2865⟩,⟨⟨(R u68 Z372 68),(R (R Z4613 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6202,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u112 Z2065 112),Z7232,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u68 Z589 68),(R Z5076 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1388,Z6449,Z1388,Z1388⟩,⟨(R u112 (R u110 Z2492 110) 112),Z7490,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3427⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5564 u62 62) u109 109) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u23 Z1568 23),(R Z6627 u64 64),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2698,Z7680,Z2698,Z2698⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z5713 u106 106),Z908,Z908⟩,⟨(R (R u32 Z1629 32) u64 64),Z6740,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2735 53),Z7733,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,Z6002,Z1103,Z1103⟩,⟨Z1871,(R Z7013 u111 111),Z1871,Z1871⟩,Z2909⟩,⟨⟨Z440,(R (R Z4715 u62 62) u126 126),Z440,Z440⟩,⟨Z1299,Z6294,Z1299,Z1299⟩,⟨Z2195,Z7332,Z2195,Z2195⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z680 78),Z5326,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6492 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2573,(R Z7615 u111 111),Z2573,Z2573⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R (R Z5767 u106 106) u109 109),Z967,Z967⟩,⟨Z1734,Z6829,Z1734,Z1734⟩,⟨Z2753,(R Z7796 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4306 u62 62) u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1125,Z6078,Z1125,Z1125⟩,⟨Z1981,Z7048,Z1981,Z1981⟩,(R u121 Z2939 121)⟩,⟨⟨Z526,(R (R (R Z4977 u15 15) u62 62) u126 126),Z526,Z526⟩,⟨Z1330,(R Z6345 u64 64),Z1330,Z1330⟩,⟨Z2230,(R Z7422 u64 64),Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5429 u62 62) u126 126),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1476,Z6533,Z1476,Z1476⟩,⟨Z2623,Z7643,Z2623,Z2623⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3806,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1004 68),(R (R Z5816 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1796,Z6934,Z1796,Z1796⟩,⟨(R u53 Z2818 53),(R Z7834 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4548 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z6142,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z2027 u111 111),(R (R Z7171 u64 64) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z5021 u15 15) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1370,(R Z6398 u64 64),Z1370,Z1370⟩,⟨Z2310,(R Z7452 u64 64),Z2310,Z2310⟩,Z3385⟩,⟨⟨(R Z756 u111 111),Z5505,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1534 78),(R Z6568 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2667,Z7662,Z2667,Z2667⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),Z5947,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),Z6975,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4636 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z6222 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u102 102),Z7241,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z599,(R (R Z5113 u62 62) u126 126),Z599,Z599⟩,⟨Z1392,Z6454,Z1392,Z1392⟩,⟨(R u112 (R u110 Z2496 110) 112),Z7506,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3443⟩,⟨⟨(R u65 Z849 65),(R (R Z5582 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,Z6646,Z1595,Z1595⟩,⟨(R Z2713 u124 124),Z7688,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z875,(R Z5675 u102 102),Z875,Z875⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6669 u64 64),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2718 u124 124),Z7700,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z5966,Z1076,Z1076⟩,⟨(R u4 Z1838 4),(R Z6981 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2895⟩,⟨⟨(R u1 Z398 1),Z4676,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z6245,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),(R Z7247 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5163 u62 62) u126 126),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u60 Z1398 60),Z6462,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z7567,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,Z5738,Z916,Z916⟩,⟨(R u1 Z1672 1),Z6787,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2740 117),(R Z7745 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4108 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R Z6026 u64 64),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z7021 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2927 57)⟩,⟨⟨Z464,(R (R Z4732 u62 62) u126 126),Z464,Z464⟩,⟨(R Z1311 u58 58),Z6306,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2206,Z7338,Z2206,Z2206⟩,(R u112 Z3298 112)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1447,Z6502,Z1447,Z1447⟩,⟨Z2598,(R (R Z7631 u64 64) u111 111),Z2598,Z2598⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z5779 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6857,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2760 53),Z7806,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z316,(R (R Z4364 u62 62) u126 126),Z316,Z316⟩,⟨(R u23 Z1135 23),(R Z6100 u64 64),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1992,Z7107,Z1992,Z1992⟩,(R u121 Z2944 121)⟩,⟨⟨Z538,(R (R Z5002 u15 15) u106 106),Z538,Z538⟩,⟨Z1339,Z6358,Z1339,Z1339⟩,⟨(R Z2240 u111 111),Z7427,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3355⟩,⟨⟨Z734,(R (R (R Z5471 u62 62) u106 106) u126 126),Z734,Z734⟩,⟨Z1496,Z6542,Z1496,Z1496⟩,⟨Z2646,(R Z7649 u111 111),Z2646,Z2646⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5837 u62 62) u109 109) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z6953,Z1808,Z1808⟩,⟨(R u117 Z2833 117),(R (R Z7852 u64 64) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1196 32),(R Z6166 u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2042,(R Z7201 u64 64),Z2042,Z2042⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5035 u15 15) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1376,Z6418,Z1376,Z1376⟩,⟨Z2412,Z7468,Z2412,Z2412⟩,Z3415⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z5538,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6594,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u60 Z2677 60),Z7668,(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5694 u102 102),Z887,Z887⟩,⟨(R u32 Z1612 32),(R Z6685 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2725 53),Z7713,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z5982,Z1090,Z1090⟩,⟨(R u68 Z1854 68),Z6986,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2900⟩,⟨⟨(R u65 Z421 65),(R (R Z4688 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6254,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z7275 u111 111),Z2151,Z2151⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z628 78),Z5186,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u60 Z1403 60),Z6470,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z935 23),(R (R Z5752 u62 62) u126 126),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u65 Z1694 65),Z6820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),(R Z7758 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4116 u15 15) u62 62) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1117,Z6046,Z1117,Z1117⟩,⟨Z1928,(R Z7028 u111 111),Z1928,Z1928⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z490 u106 106),(R Z4937 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,Z6314,Z1319,Z1319⟩,⟨Z2212,(R Z7350 u111 111),Z2212,Z2212⟩,Z3319⟩,⟨⟨(R u78 Z689 78),Z5403,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1459,Z6513,Z1459,Z1459⟩,⟨Z2607,Z7635,Z2607,Z2607⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z5785 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z6882 u64 64) u111 111),Z1765,Z1765⟩,⟨(R u117 Z2786 117),(R Z7820 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4415 u62 62) u126 126),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1146 23),Z6121,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2004,Z7113,Z2004,Z2004⟩,Z2999⟩,⟨⟨Z544,(R Z5007 u15 15),Z544,Z544⟩,⟨Z1352,Z6370,Z1352,Z1352⟩,⟨(R u60 Z2250 60),Z7432,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3373⟩,⟨⟨Z742,(R Z5484 u109 109),Z742,Z742⟩,⟨Z1500,Z6550,Z1500,Z1500⟩,⟨Z2659,Z7653,Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3832,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,Z5859,Z1023,Z1023⟩,⟨Z1816,Z6965,Z1816,Z1816⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z366 68),Z4599,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,Z6182,Z1224,Z1224⟩,⟨(R Z2056 u48 48),Z7228,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5049 u15 15) u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1384,(R Z6438 u111 111),Z1384,Z1384⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7482 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3422⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5550 u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z6618 u111 111),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u60 Z2684 60),(R Z7675 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R (R (R Z5703 u62 62) u102 102) u126 126),Z899,Z899⟩,⟨(R u32 Z1620 32),(R Z6710 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2729 53),(R Z7724 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3882,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1098,Z5990,Z1098,Z1098⟩,⟨(R u68 Z1862 68),(R Z7008 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2906⟩,⟨⟨(R u65 Z428 65),Z4708,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z6270,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R (R Z7291 u64 64) u111 111),Z2189,Z2189⟩,Z3237⟩,⟨⟨Z639,(R Z5317 u106 106),Z639,Z639⟩,⟨Z1422,(R Z6489 u64 64),Z1422,Z1422⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3754,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R Z5760 u106 106),Z958,Z958⟩,⟨Z1706,Z6824,Z1706,Z1706⟩,⟨(R u117 Z2750 117),(R Z7768 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4188,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1122,Z6062,Z1122,Z1122⟩,⟨(R Z1948 u46 46),(R Z7036 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2936 121)⟩,⟨⟨Z517,(R Z4962 u15 15),Z517,Z517⟩,⟨Z1327,Z6330,Z1327,Z1327⟩,⟨Z2223,(R Z7397 u64 64),Z2223,Z2223⟩,Z3327⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5410 u62 62) u126 126),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1471,(R Z6529 u64 64),Z1471,Z1471⟩,⟨Z2611,(R Z7640 u111 111),Z2611,Z2611⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3801,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R Z5805 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z6911,Z1789,Z1789⟩,⟨(R u53 Z2809 53),(R Z7830 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4514 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1154 23),Z6130,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2013,(R Z7127 u64 64),Z2013,Z2013⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1366,Z6379,Z1366,Z1366⟩,⟨(R u112 Z2273 112),Z7438,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3380⟩,⟨⟨(R Z753 u111 111),Z5499,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1511 32),(R Z6565 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2663,Z7658,Z2663,Z2663⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5868 u62 62) u126 126),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1825 4),Z6972,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2878⟩,⟨⟨(R u68 Z373 68),(R (R Z4614 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6206,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2066,Z7233,Z2066,Z2066⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u68 Z590 68),(R (R Z5086 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,Z6450,Z1389,Z1389⟩,⟨(R u112 (R u110 Z2493 110) 112),Z7495,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3428⟩,⟨⟨(R u65 Z840 65),Z5572,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u23 Z1571 23),Z6630,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2699,(R Z7681 u64 64),Z2699,Z2699⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,(R (R (R Z5715 u62 62) u106 106) u126 126),Z911,Z911⟩,⟨(R (R u32 Z1630 32) u64 64),Z6752,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2736 53),Z7739,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,Z6006,Z1104,Z1104⟩,⟨(R u53 Z1874 53),(R Z7015 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2910⟩,⟨⟨Z450,(R (R Z4716 u62 62) u126 126),Z450,Z450⟩,⟨Z1300,Z6298,Z1300,Z1300⟩,⟨Z2196,Z7334,Z2196,Z2196⟩,Z3259⟩,⟨⟨(R u78 Z681 78),(R (R Z5338 u62 62) u126 126),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6493,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2576,(R Z7617 u64 64),Z2576,Z2576⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u87 87),(R Z5774 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1735,Z6831,Z1735,Z1735⟩,⟨(R u53 Z2754 53),Z7797,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,(R (R Z4308 u62 62) u126 126),Z281,Z281⟩,⟨Z1126,Z6082,Z1126,Z1126⟩,⟨Z1982,Z7070,Z1982,Z1982⟩,(R u121 Z2940 121)⟩,⟨⟨Z529,(R Z4978 u15 15),Z529,Z529⟩,⟨Z1335,(R Z6346 u64 64),Z1335,Z1335⟩,⟨Z2235,Z7423,Z2235,Z2235⟩,Z3341⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z5430,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1478,Z6534,Z1478,Z1478⟩,⟨Z2634,Z7644,Z2634,Z2634⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3808,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R Z5823 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,Z6939,Z1799,Z1799⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7840 u111 111),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4556 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u23 Z1186 23),Z6146,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R Z2028 u111 111),(R Z7172 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z561 4),(R Z5023 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1372,Z6402,Z1372,Z1372⟩,⟨(R Z2316 u46 46),Z7455,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3386⟩,⟨⟨Z758,(R (R Z5508 u62 62) u126 126),Z758,Z758⟩,⟨(R u78 Z1543 78),Z6570,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u60 Z2668 60),(R Z7664 u111 111),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3629⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z5950 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z6976,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2890⟩,⟨⟨Z384,(R (R (R Z4641 u62 62) u109 109) u126 126),Z384,Z384⟩,⟨(R u57 Z1242 57),Z6226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z7242,Z2083,Z2083⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z618,(R (R (R Z5136 u62 62) u102 102) u126 126),Z618,Z618⟩,⟨Z1393,Z6456,Z1393,Z1393⟩,⟨(R u112 Z2497 112),(R Z7511 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3445⟩,⟨⟨(R u65 Z851 65),(R (R Z5586 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1598,(R Z6650 u64 64),Z1598,Z1598⟩,⟨(R Z2714 u124 124),Z7691,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29827 ok29827)
