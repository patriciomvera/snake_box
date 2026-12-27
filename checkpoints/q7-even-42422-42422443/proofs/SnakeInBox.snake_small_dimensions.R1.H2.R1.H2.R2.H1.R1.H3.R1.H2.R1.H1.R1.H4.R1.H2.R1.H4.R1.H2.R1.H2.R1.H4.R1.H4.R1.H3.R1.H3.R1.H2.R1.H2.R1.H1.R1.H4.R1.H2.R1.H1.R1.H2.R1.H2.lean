import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38984 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522869) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 1144034160575987719) (lf 15369412773) (lf 15369412773)) (node (lf 14027399367) (lf 8855446079352376918102) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 1153011674090078222) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885787659) (lf 3359079) (lf 2885787659) (lf 2885787659)) (node (lf 130854635749518) (lf 1026919677798547508) (lf 130854635749518) (lf 130854635749518)) (node (lf 12544308436063486623764) (lf 1022439170599796748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974947) (lf 140751448227862) (lf 974947) (lf 974947))) (node (node (lf 12282175639) (lf 1080962875541815348) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 140752723378208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248886969) (lf 140750106181670) (lf 17248886969) (lf 17248886969))) (node (node (lf 846764701211852940) (lf 131950455947340) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705591) (lf 131948912214092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 124808529952830) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 120960776110168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1135032458745249797) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 9371954915616207143002) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1153030365788028942) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187983) (lf 3457393) (lf 1187983) (lf 1187983)) (node (lf 3557187603) (lf 9371954894725486215220) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 1044959917650018318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 120960238960666) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 1026920779524898870) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 981886979388571706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604059) (lf 1022418281623388198) (lf 8523604059) (lf 8523604059)) (node (lf 2056411) (lf 990896383437815856) (lf 2056411) (lf 2056411))) (node (node (lf 10403111055) (lf 123154362794068) (lf 10403111055) (lf 10403111055)) (node (lf 175926021586976) (lf 1035951066443415628) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 140752723689542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 1044956072580546622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3440975) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 1135039055815114757) (lf 11879653541) (lf 11879653541)) (node (lf 12322920488879004368910) (lf 9371981940512506298464) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1974511) (lf 7231862348601457147924) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 9371783759039157452854) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022405086409916438) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 882808891795603488) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 102263507550266) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 8265105217603160948794) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315872) (lf 124808529838128) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9335178535360133824700) (lf 882808893406216248) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 139647037456468) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1080981565829988436) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243941) (lf 127558113624163) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 1044956073117417542) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384583) (lf 3440987) (lf 1384583) (lf 1384583)) (node (lf 15906152589) (lf 9297978767246163886132) (lf 15906152589) (lf 15906152589)) (node (lf 5839151123) (lf 1022395190134030348) (lf 5839151123) (lf 5839151123)) (node (lf 141303419347121) (lf 6789122477532624715798) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220629) (lf 819754097153851444) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 1135007169977679926) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002698) (lf 1022424877887946778) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783927) (lf 1153043561135718432) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094669) (lf 5637767173) (lf 10403094669) (lf 10403094669)) (node (lf 1126003273486450842) (lf 9371954898024021098554) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890896033) (lf 138003474743352) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249067261) (lf 882809993186279486) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 1144031961552699399) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1135032458745249876) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145189) (lf 1153022669072302092) (lf 16175145189) (lf 16175145189)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3473719) (lf 286731) (lf 286731)) (node (lf 10846928731713944436742) (lf 1035951068658057312) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270277) (lf 9298185951520720978006) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 1153018271159943182) (lf 1941707) (lf 1941707))) (node (node (lf 5033385995) (lf 3211625) (lf 5033385995) (lf 5033385995)) (node (lf 1369155862660448272) (lf 9298122882434240004148) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1153043560464629782) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 1144013270325116980) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 8486529194683838267446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 1022418281489170468) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760913526968) (lf 999913477626380326) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990895282450497676) (lf 138547525812300) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 1008923970718318668) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 1022425980218163268) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178761) (lf 140752388063326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 1495237412451287052) (lf 9371972930014716657754) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16980484325) (lf 1153040261392826382) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 3391859) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 9298239976024551850036) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 999920073890840602) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 1080963975187660854) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 1080966172667117626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 1022425978204897318) (lf 15101321435) (lf 15101321435)) (node (lf 1711436586065756268) (lf 990900781484392496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966546575) (lf 126450682986501) (lf 14966546575) (lf 14966546575)) (node (lf 5570617411) (lf 1080989262411497548) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 124809469624414) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 990900782826569796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 1144046255673950320) (lf 15637815465) (lf 15637815465)) (node (lf 123159329702032) (lf 8855473108646722584676) (lf 123159329702032) (lf 123159329702032)) (node (lf 1974385) (lf 990893083023835156) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 1008906378532192310) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 1022418280549646358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 936853186835628064) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 981886979388424197) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 9298122885732774887482) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 140749300326448) (lf 123710025212113) (lf 123710025212113)) (node (lf 14093884496544902398014) (lf 140750106329144) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319065) (lf 1008923973335646294) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 1026940568519524436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243881) (lf 1044959923018727518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 999917878491463768) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3318163) (lf 1384581) (lf 1384581)) (node (lf 129754989985932) (lf 8412553066105004310580) (lf 129754989985932) (lf 129754989985932)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1153012774138593302) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 98961684070407) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 8412679167994082541622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825607806998102042) (lf 1022407286104293408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001705) (lf 7231952429390097743908) (lf 17249001705) (lf 17249001705))) (node (node (lf 14832328845) (lf 117653516156933) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021045) (lf 9371972912422530613306) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345441441) (lf 124807321976894) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 140750240579646) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1144040757645852756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145129) (lf 1153029266142167052) (lf 16175145129) (lf 16175145129)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1135030260460388448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638143177) (lf 9371981935014948159574) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 114361826918414) (lf 1859787) (lf 1859787))) (node (node (lf 909811796654784651) (lf 3359083) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686377) (lf 8486484157588052852788) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 1153018271965249562) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 100060658843653) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 8855473083357955145782) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1022425978070679588) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153055660596461752) (lf 846777896827027504) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819112091) (lf 139647037456460) (lf 12819112091) (lf 12819112091)) (node (lf 17114325175) (lf 1135024762163740748) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280612) (lf 1022439174357893188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 990900782423916606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3375437) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 1495254455082844172) (lf 9298239996915272777818) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7584211047) (lf 1153049057485979662) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 837769591886659638) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 124807187431444) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566549) (lf 846773497706709024) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 1144014369366392837) (lf 14564139161) (lf 14564139161)) (node (lf 3825655833) (lf 981886979388637242) (lf 3825655833) (lf 3825655833)) (node (lf 140202699612375) (lf 1044959919260631078) (lf 140202699612375) (lf 140202699612375)) (node (lf 208915598835820) (lf 140751448440880) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14966841495) (lf 131950321729620) (lf 14966841495) (lf 14966841495)) (node (lf 13624729795) (lf 1135033558256894028) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 17181573243) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 990910678431367236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598023) (lf 3473751) (lf 598023) (lf 598023)) (node (lf 3959775243) (lf 1144052852743716988) (lf 3959775243) (lf 3959775243)) (node (lf 1080987069898621072) (lf 9372026978707803340900) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792662138928) (lf 140750106034196) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1135007169977614390) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 124808529625110) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 990900780410650656) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1035930177937129530) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 8486484160886587736122) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 124807187726392) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358887647) (lf 990899682509619256) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 1026930679425286276) (lf 1144034160575987796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960214593576) (lf 140754334580840) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359011) (lf 1044957173300133982) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646737) (lf 3490145) (lf 1646737) (lf 1646737)) (node (lf 12819243151) (lf 963869282075770932) (lf 12819243151) (lf 12819243151)) (node (lf 981902380672499858) (lf 1022418279878557708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8892402629997261095088) (lf 114361826983958) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 981883680853491717) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 124807187529760) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577667257) (lf 140750106165284) (lf 16577667257) (lf 16577667257))) (node (node (lf 14832378005) (lf 119855827861580) (lf 14832378005) (lf 14832378005)) (node (lf 1548469) (lf 9298239979323086733370) (lf 1548469) (lf 1548469)) (node (lf 9445746397716005191840) (lf 124809066807384) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224686305) (lf 140750643232836) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10773348921001831055364) (lf 1080983766262743130) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 1153002877996924942) (lf 893003) (lf 893003)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 1035953267547095140) (lf 12282290339) (lf 12282290339)) (node (lf 6107537483) (lf 8412724223781565628506) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 990896381156114446) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8412724202890844700724) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 124808529559566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 120958896783386) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 100064618512438) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 1044959919126413348) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 855787295105073200) (lf 1007707) (lf 1007707))) (node (node (lf 14966595735) (lf 119852807913477) (lf 14966595735) (lf 14966595735)) (node (lf 4228259873) (lf 1080983764853276748) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 124808530018374) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 140751448555582) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3490125) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 1135033558995271782) (lf 11342766245) (lf 11342766245)) (node (lf 1504253957554880526) (lf 9298185957018279116896) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 909415) (lf 1153003977911222292) (lf 909415) (lf 909415))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 8412553067204515938358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 124809334915092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 846777895753285664) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707979) (lf 102259682131973) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107974313) (lf 1080966172667183162) (lf 101717107974313) (lf 101717107974313)) (node (lf 1144037465621479638) (lf 124807187660848) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131228) (lf 140752253747248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581619568790) (lf 138547525812308) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1613893) (lf 1144052852273938508) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1044959922616074328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 120960239321158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3277145) (lf 598057) (lf 598057)) (node (lf 12685025421) (lf 8264961099116549947444) (lf 12685025421) (lf 12685025421)) (node (lf 5704933443) (lf 9372081023002843512934) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363505) (lf 120960238911508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 9060384773) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1008906378532257846) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272265) (lf 1044959918186889238) (lf 15101272265) (lf 15101272265)) (node (lf 2023639) (lf 990910676015448096) (lf 2023639) (lf 2023639))) (node (node (lf 10805797013) (lf 1135009369605242938) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 8412724206189379584058) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961617) (lf 124808529903672) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445881521099734106302) (lf 140751448506424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2885984291) (lf 1135024762768031830) (lf 2885984291) (lf 2885984291)) (node (lf 6912811079) (lf 1135030259721961556) (lf 6912811079) (lf 6912811079)) (node (lf 132506789404873) (lf 1153011673955860492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 1153043564893814872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379454317793767374980) (lf 3424613) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 104465417158798) (lf 1135006070465986612) (lf 104465417158798) (lf 104465417158798)) (node (lf 48933972254741) (lf 1022425976460066828) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 936857584211116054) (lf 974965) (lf 974965))) (node (node (lf 10256632912558071889926) (lf 1026919680147488820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 8855419040162426601526) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 124808529707040) (lf 122610245001371) (lf 122610245001371)) (node (lf 16443580633) (lf 1153018272770555942) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684796045) (lf 126450682920965) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 119852807913548) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 17181728956) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 14765654204) (lf 3195139) (lf 3195139))) (node (node (lf 15369281699) (lf 1135026961187028999) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 9298140915524447191126) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1153006176531857422) (lf 909355) (lf 909355)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 1144034161180262490) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 9298167937122211463254) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 1153012773601722382) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3424615) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1080962874132299828) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1044959917515800588) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 999920073622405142) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 1135006070465789957) (lf 14429659287) (lf 14429659287)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 140754333990944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248755897) (lf 936853187238281254) (lf 17248755897) (lf 17248755897))) (node (node (lf 990879889287708812) (lf 138546787221509) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819325111) (lf 138546787287116) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 1022435875420307518) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 140751985410136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 8486529214475047567450) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 120960238862350) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171595) (lf 3482023) (lf 1171595) (lf 1171595)) (node (lf 3959873587) (lf 9371972909123995729972) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 140752723230734) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 999913476821073946) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 1035927978779656246) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 1008908577555447866) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 124807187578918) (lf 8523604055) (lf 8523604055)) (node (lf 2056379) (lf 1153025970023153712) (lf 2056379) (lf 2056379))) (node (node (lf 12819062935) (lf 125353251864660) (lf 12819062935) (lf 12819062935)) (node (lf 1441185969377509408) (lf 1080987063388209228) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 140752253861950) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3457359) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1135039056419192944) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 9298240000213807661152) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 6789194534027151147028) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363446580124630417428) (lf 100061195894838) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348821) (lf 1022407285433204758) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 114361827065888) (lf 16980549813) (lf 16980549813))) (node (node (lf 1532059) (lf 102263641767994) (lf 1532059) (lf 1532059)) (node (lf 12416622761) (lf 8412679170193105797178) (lf 12416622761) (lf 12416622761)) (node (lf 193520556818464) (lf 1022435874480783408) (lf 193520556818464) (lf 193520556818464)) (node (lf 2089087) (lf 114361827262520) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 981902372551442437) (lf 6509830169) (lf 6509830169)) (node (lf 55530505183301) (lf 1135024762163740756) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 127558584336488) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244315) (lf 140752253927494) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646727) (lf 3473755) (lf 1646727) (lf 1646727)) (node (lf 103365905514636) (lf 9371765743541136310324) (lf 103365905514636) (lf 103365905514636)) (node (lf 6107586627) (lf 1022398488668962828) (lf 6107586627) (lf 6107586627)) (node (lf 132507057660081) (lf 7969714098252183502870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801122323) (lf 98965106819124) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 1144014369366638646) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002650) (lf 124808529657882) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781975) (lf 936845490522554404) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845205) (lf 8926167116) (lf 12684845205) (lf 12684845205)) (node (lf 1126004372998078618) (lf 8486529196882861523002) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474209) (lf 1044959920468590648) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002353) (lf 114361961513022) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 1144039658134208596) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 114361826902028) (lf 15638241481) (lf 15638241481)) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 1080987064797626464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 936849887092736014) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 1450153) (lf 9371909858729212428340) (lf 1450153) (lf 1450153)) (node (lf 52232775721043) (lf 1022407284896333838) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 6789122479731647971354) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 1144013269854748679) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 8855464076158700388406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980386013) (lf 124807187562532) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913395896) (lf 140751448358950) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 990895282853150860) (lf 139646433067013) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325179) (lf 1026938369496236108) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 124808530001988) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211529) (lf 140753059151976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1144039658134208519) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 8855473103149164445786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 999920073085534222) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 3424627) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 9372026952319524274228) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1022408384810631188) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 140752253567002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 1135007169977434117) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 1135009369000869946) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 124808529756198) (lf 140202833862871) (lf 140202833862871)) (node (lf 208915598884980) (lf 1153030368069730352) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14966841499) (lf 126452763508820) (lf 14966841499) (lf 14966841499)) (node (lf 13356277955) (lf 1135032458745249868) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 127558584238184) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 120960239304772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 1144046255204073479) (lf 15637881001) (lf 15637881001)) (node (lf 131955422724240) (lf 9298194966416557129828) (lf 131955422724240) (lf 131955422724240)) (node (lf 1657386792662171752) (lf 114361826967572) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 1026920777310109750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 124807187447830) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 990896382364074016) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 981886982408585274) (lf 14698111115) (lf 14698111115)) (node (lf 34638576115755) (lf 9371909862027747311674) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490653) (lf 140752723509296) (lf 141302345490653) (lf 141302345490653)) (node (lf 14093884496544365527102) (lf 936853188446240824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1319057) (lf 1026938371710943318) (lf 1319057) (lf 1319057)) (node (lf 125907571876035) (lf 1035947767908483156) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227529) (lf 140752723886174) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 140751985573976) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3375457) (lf 1646725) (lf 1646725)) (node (lf 129754989887628) (lf 9297996781644673400884) (lf 129754989887628) (lf 129754989887628)) (node (lf 14430134419) (lf 1022407284762116108) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 990888685111476246) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 83418980840614172431630340) (lf 98965106884660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 8486466144289054965814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350227) (lf 1022408385615937568) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001689) (lf 882808892064038948) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832607387) (lf 117656670355532) (lf 14832607387) (lf 14832607387)) (node (lf 1548475) (lf 8855473085556978401338) (lf 1548475) (lf 1548475)) (node (lf 141302345375905) (lf 124807724630084) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358904033) (lf 114362364166212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 55528894275619) (lf 1026940570868416602) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 1135039055815114836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 120960238845964) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 12282306727) (lf 1144037459580928096) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443769540) (lf 9298239994716249522262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1126030764565872842) (lf 120958896685070) (lf 1126030764565872842) (lf 1126030764565872842))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8855419039062914973748) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 124807187382286) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 7231952423892539605018) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 100064484229174) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 9298194941127789690934) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338139) (lf 124808529739812) (lf 6510338139) (lf 6510338139)) (node (lf 2056315) (lf 936849889374437424) (lf 2056315) (lf 2056315))) (node (node (lf 14966595739) (lf 117653516222469) (lf 14966595739) (lf 14966595739)) (node (lf 2089151) (lf 1144031961552699468) (lf 2089151) (lf 2089151)) (node (lf 107598382910851810972958756) (lf 1044959921273897028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326217) (lf 972891881472720958) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3391821) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 5033746447) (lf 9372026973210245202010) (lf 5033746447) (lf 5033746447)) (node (lf 8523751535) (lf 5903633724897170210836) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 7896044233139708969014) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1022424877485293588) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 936845490254118944) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1144014369836744758) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 1008908577555513402) (lf 3825639465) (lf 3825639465)) (node (lf 14967070935) (lf 140752723427366) (lf 14967070935) (lf 14967070935)) (node (lf 141304224653533) (lf 1153040263674527792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966841487) (lf 131950455947348) (lf 14966841487) (lf 14966841487)) (node (lf 14161600707) (lf 1144040757645852748) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 17181925584) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 1044956072983199812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3178841) (lf 204817) (lf 204817)) (node (lf 1342104577679573002) (lf 1144052852273938439) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1728595) (lf 9372081021903331885156) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921200) (lf 8191210134026410508308) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1144014369366573110) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509721) (lf 1022435872735952918) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 972891879459455008) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1080966174076698682) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 8855419042361449857082) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490641) (lf 1022421581366280248) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 8191246182614638837816) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100813465) (lf 1080981567239487574) (lf 15100813465) (lf 15100813465)) (node (lf 125357547602052) (lf 1026943867054456916) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404901) (lf 936826797213990924) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457315) (lf 140752388227166) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1384601) (lf 3514795) (lf 1384601) (lf 1384601)) (node (lf 16040583345) (lf 981883680853688372) (lf 16040583345) (lf 16040583345)) (node (lf 48933972369477) (lf 124807187365900) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107209818288) (lf 120958896750614) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 981883683873701940) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 8265123229802647207990) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1022421579755667488) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985321) (lf 140751448342564) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684894349) (lf 123154362794060) (lf 12684894349) (lf 12684894349)) (node (lf 16980091061) (lf 9372026955618059157562) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005126304) (lf 15235514556) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248952545) (lf 120959568150598) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274414891845003001860) (lf 1080983766396960858) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 8412697199984778100822) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 5903633721598635327502) (lf 892971) (lf 892971)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 745547) (lf 8486511200076538052698) (lf 745547) (lf 745547)) (node (lf 7584194637) (lf 1153025967741452302) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187981) (lf 3375473) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 8486511179185817124916) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 1022435872199081998) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023651) (lf 140750106083354) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 963870384875814966) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620447) (lf 140752723410980) (lf 8523620447) (lf 8523620447)) (node (lf 1007675) (lf 114361827196976) (lf 1007675) (lf 1007675))) (node (node (lf 12819112079) (lf 119855693643860) (lf 12819112079) (lf 12819112079)) (node (lf 3825606689) (lf 1135026961187029068) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 990910678028714046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3539277) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 1144040757645852677) (lf 11879653543) (lf 11879653543)) (node (lf 1504262753647902734) (lf 9371972933313251541088) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1040495) (lf 6789122476433113088020) (lf 1040495) (lf 1040495))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8486340043499488362550) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 990893083829141536) (lf 2072821) (lf 2072821))) (node (node (lf 1270046982567772170) (lf 102259682131975) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101717107974297) (lf 1135009369000935482) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 1022421580829409328) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 1153043562209460272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581619568782) (lf 139646433132549) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 46734412128323) (lf 981902372551442516) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076843046387410583718) (lf 140752723837016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 999913479773864006) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906349233) (lf 8412535051706494795828) (lf 15906349233) (lf 15906349233)) (node (lf 5704933395) (lf 9372081028500401651824) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 999913476418420756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 8926167047) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1026920777310175286) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272217) (lf 140754333909014) (lf 15101272217) (lf 15101272217)) (node (lf 2023607) (lf 999920074293493792) (lf 2023607) (lf 2023607))) (node (node (lf 10805797005) (lf 1135009369739460666) (lf 10805797005) (lf 10805797005)) (node (lf 1126004373065261234) (lf 8486511182484352008250) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474265) (lf 120958627897400) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099733975230) (lf 990910677626060856) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2886000675) (lf 1135024762902249558) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 1144037459110920276) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404841) (lf 936845488911941644) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 140752388325470) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3457381) (lf 1138699) (lf 1138699)) (node (lf 130854635831462) (lf 1144013269854945332) (lf 130854635831462) (lf 130854635831462)) (node (lf 64327135043605) (lf 124808529543180) (lf 64327135043605) (lf 64327135043605)) (node (lf 958563) (lf 990900779739562006) (lf 958563) (lf 958563))) (node (node (lf 10256777027746147745798) (lf 1035926877187244037) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65425170178103) (lf 9298140897932261146678) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224371956933029675210) (lf 1022435873407041568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16443580601) (lf 936849888703348774) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832279693) (lf 126452897726540) (lf 14832279693) (lf 14832279693)) (node (lf 4228341815) (lf 123151745450060) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 17181925564) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 122059750867038) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436579) (lf 1135026961925505114) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 9371927891819419615318) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 936836692953006094) (lf 811083) (lf 811083)) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9371954913417183887446) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 936845489046159374) (lf 1941731) (lf 1941731))) (node (node (lf 2885804043) (lf 3457383) (lf 2885804043) (lf 2885804043)) (node (lf 7583703081) (lf 1135006070466052148) (lf 7583703081) (lf 7583703081)) (node (lf 12544308434414017740820) (lf 1022398488803180558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 1044956069896192022) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 1135006071070359604) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 9298167919530025418806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218715) (lf 1022408385884373028) (lf 139103322218715) (lf 139103322218715)) (node (lf 15638143161) (lf 8191246172719034187814) (lf 15638143161) (lf 15638143161))) (node (node (lf 990895282853200020) (lf 138547391594572) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325111) (lf 139646433132620) (lf 12819325111) (lf 12819325111)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 122060556173406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1135032459483644004) (lf 2751782949) (lf 2751782949)) (node (lf 119860392116362) (lf 8855464095949909688410) (lf 119860392116362) (lf 119860392116362)) (node (lf 16980517101) (lf 999913476015767566) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 9298194940028278063156) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881943) (lf 140754333843470) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 1044949473094860826) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1035927978913873974) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 1026922976333365306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195735) (lf 1022421580158320678) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 990899681972748336) (lf 2072701) (lf 2072701))) (node (node (lf 14966546583) (lf 125351037140999) (lf 14966546583) (lf 14966546583)) (node (lf 175925618933792) (lf 1135030259721961548) (lf 175925618933792) (lf 175925618933792)) (node (lf 65428391796839) (lf 124809066971224) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244303) (lf 1153043563148984382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3490127) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 1135039056553410672) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353681) (lf 9372026976508780085344) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958119) (lf 936845489448812564) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 963870381587398710) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348809) (lf 1022408384944848918) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 120958896832544) (lf 16443547829) (lf 16443547829))) (node (node (lf 1794203) (lf 963872580610506757) (lf 1794203) (lf 1794203)) (node (lf 12416622745) (lf 8486466146488078221370) (lf 12416622745) (lf 12416622745)) (node (lf 193520556769312) (lf 124809335144496) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529118) (lf 972880885953790008) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830161) (lf 981902375437156438) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 1144031961552699476) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 17181728988) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277083) (lf 1153043563685855302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187973) (lf 3490139) (lf 1187973) (lf 1187973)) (node (lf 129754989985956) (lf 837768491838160948) (lf 129754989985956) (lf 129754989985956)) (node (lf 6107586579) (lf 1022399588180606988) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314385) (lf 990879889018322966) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801155093) (lf 98961684070405) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 8043744286519220420662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844702937114) (lf 124809334964250) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577781943) (lf 990888686051000356) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832328853) (lf 5637767175) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 8855464078357723643962) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441489) (lf 140752723574840) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002337) (lf 120959031279678) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013854883) (lf 1008926172224684122) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1080990361923141716) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 140750105968652) (lf 15638241449) (lf 15638241449)) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1080987064931844192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 8855473100950141190230) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 1153022669206519822) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 8265123228703135580212) (lf 1450129) (lf 1450129)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 1153011674895384602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 837769595174993974) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 9298185933928534933558) (lf 105015777091763) (lf 105015777091763)) (node (lf 138553499295962) (lf 1022421580024102948) (lf 138553499295962) (lf 138553499295962)) (node (lf 1108019664322756792) (lf 999920074696146982) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10805797015) (lf 139646903238732) (lf 10805797015) (lf 10805797015)) (node (lf 1564855) (lf 1035945568885194828) (lf 1564855) (lf 1564855)) (node (lf 57731139018789) (lf 1022435875822960708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 990899682912272446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3293511) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 1495254455082893324) (lf 9298194960918998990938) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2072813) (lf 140752253468686) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 3473779) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9372080995515052818484) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1022413882368851988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 6493992592248802672672) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 1135007170581987382) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 1144016568389828666) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 1022435873809694758) (lf 15101321431) (lf 15101321431)) (node (lf 208915598884972) (lf 120960239140912) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12819030159) (lf 126452897726548) (lf 12819030159) (lf 12819030159)) (node (lf 13624713411) (lf 1144039658134208588) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 17181573219) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 999913479639646276) (lf 3227925) (lf 3227925)))) (node (node (node (lf 139271) (lf 3490133) (lf 139271) (lf 139271)) (node (lf 8560118009301034123428) (lf 1144046255808168048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131956429430928) (lf 9371981942711529554020) (lf 131956429430928) (lf 131956429430928)) (node (lf 13577312605488510992432) (lf 972880883537870868) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741415444) (lf 1035927976699068470) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691792317210438467608) (lf 1022424877619511318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 1153025968949411872) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 1008908580172857402) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 8265123232001670463546) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 140749300523056) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457101795695841518534718) (lf 990896383974686776) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843361) (lf 1026938371845161046) (lf 1843361) (lf 1843361)) (node (lf 109964384813188) (lf 1080983764853276756) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282128667113555558440) (lf 140754334498910) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244321) (lf 122060556337246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3408225) (lf 1253521) (lf 1253521)) (node (lf 12819243175) (lf 9371783757939645825076) (lf 12819243175) (lf 12819243175)) (node (lf 14698569923) (lf 1022408384273760268) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014928) (lf 1153018271696814102) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645284720644) (lf 963869282075574277) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 8855401025763917086774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350219) (lf 1022413883174158368) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249001657) (lf 114361827098660) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805747853) (lf 117653516156935) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 9298194943326812946490) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191888) (lf 124807858847814) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050865) (lf 972885284268736580) (lf 17249050865) (lf 17249050865))) (node (node (lf 55528894308389) (lf 1035947767908483077) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575462789254) (lf 1144046255204073556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 140751448145932) (lf 909421) (lf 909421)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1144037459715145824) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 140750105985038) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 3457387) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 9298140896832749518900) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1022424877082640398) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 8191183115727181119514) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 100064618446902) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 9371981917422762115126) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 1022435873675477028) (lf 69825498701915) (lf 69825498701915)) (node (lf 1024123) (lf 990893084902883376) (lf 1024123) (lf 1024123))) (node (node (lf 10805764239) (lf 117656670355540) (lf 10805764239) (lf 10805764239)) (node (lf 4228325425) (lf 1008926169741606988) (lf 4228325425) (lf 4228325425)) (node (lf 107598678058756990325784612) (lf 140752723673156) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178765) (lf 120960239255614) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3440973) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 1135033558256893957) (lf 7046832169) (lf 7046832169)) (node (lf 6375923727) (lf 9372081016405773746266) (lf 6375923727) (lf 6375923727)) (node (lf 925807) (lf 6789077440436839301140) (lf 925807) (lf 925807))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 8043618185729653817398) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 124808529608724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 990888685782564896) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1144014369366392839) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1026922976333430842) (lf 3825639449) (lf 3825639449)) (node (lf 17114587355) (lf 140754334040102) (lf 17114587355) (lf 17114587355)) (node (lf 141304224653501) (lf 999920075367235632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900466610318) (lf 138546787287045) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14161633475) (lf 1135039055815114828) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 124809335472216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 140752253911108) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3211609) (lf 335889) (lf 335889)) (node (lf 12685025445) (lf 1144052852877934716) (lf 12685025445) (lf 12685025445)) (node (lf 5839167571) (lf 9298240003512342544486) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 990899680093700116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 963870381587464246) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 124809334931478) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 120960239009824) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 1080966174210916410) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 9298140900131284402234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025113761) (lf 1022424879901212728) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358756543) (lf 120960239206456) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15100813457) (lf 1080981567373705302) (lf 15100813457) (lf 15100813457)) (node (lf 125357748953220) (lf 1035951066443415636) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257893) (lf 1152999579327774732) (lf 15638257893) (lf 15638257893)) (node (lf 3178789) (lf 140753059315816) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646745) (lf 3375461) (lf 1646745) (lf 1646745)) (node (lf 16040468623) (lf 1008905279020564532) (lf 16040468623) (lf 16040468623)) (node (lf 46734814781461) (lf 1022421578413490188) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464106941382832) (lf 140750106050582) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796951) (lf 8412697182392592056374) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245066955) (lf 1022424878290599968) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985305) (lf 140752253648932) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832377997) (lf 125351037075461) (lf 14832377997) (lf 14832377997)) (node (lf 16980091061) (lf 9372080998813587701818) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397715736690848) (lf 124809469460574) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1157564759124345056) (lf 140750777450566) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10773348927599102173188) (lf 1135026961187028997) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5973286983) (lf 8486484176279750525014) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 990874390923231246) (lf 909411) (lf 909411)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1080989263820882020) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521091) (lf 8855446081551400173658) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 936856484162600974) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 8855446060660679245876) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 124809334865934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 1153029267081691162) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 981884783385329718) (lf 3825475609) (lf 3825475609)) (node (lf 135801968320663) (lf 102260219150394) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087639) (lf 140754334023716) (lf 6376087639) (lf 6376087639)) (node (lf 2072827) (lf 120958896963632) (lf 2072827) (lf 2072827))) (node (node (lf 14966595727) (lf 119855827861588) (lf 14966595727) (lf 14966595727)) (node (lf 175926021652528) (lf 1144034160575987788) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 124809335324742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 8191327250706466537534) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3359055) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 1504262754990112782) (lf 8855473106447699329120) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16175194343) (lf 7969714097152671875092) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 8855274924974350483510) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 140754333892628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 1153022670414479392) (lf 2007269) (lf 2007269))) (node (node (lf 1270064574753816586) (lf 102263641702458) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639157) (lf 1144016568389894202) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1022424879364341808) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513900345000124) (lf 1153049059767681072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619536014) (lf 139646903238740) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 55530505150531) (lf 1008923970718318676) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 140754334449752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 140751448621126) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3359067) (lf 1187975) (lf 1187975)) (node (lf 15906250893) (lf 8486322028001467220020) (lf 15906250893) (lf 15906250893)) (node (lf 6107619411) (lf 15235252347) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 140751448211476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 119855827861509) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1035927976699134006) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1022413882771505178) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 1044956070567280672) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894363) (lf 1144016568860000314) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029082) (lf 8855446063959214129210) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890961569) (lf 124809335210040) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099197104318) (lf 140752253812792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3422904355) (lf 1144031961552699397) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821732469624815622) (lf 1035953265466703956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1153018271025725452) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 140753059414120) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3506533) (lf 1006739467) (lf 1006739467)) (node (lf 130853696225422) (lf 981883680853753908) (lf 130853696225422) (lf 130853696225422)) (node (lf 12544308436063486623812) (lf 1022435872064864268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958547) (lf 120960238927894) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 1035926879268028468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 9371927874227233570870) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 124809335013408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443449529) (lf 114361827115046) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607381) (lf 131948912148485) (lf 14832607381) (lf 14832607381)) (node (lf 8523341883) (lf 125351037141068) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1022424880303865918) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 127557309005928) (lf 3293443) (lf 3293443))) (node (node (lf 12148088997) (lf 1144034160575987717) (lf 12148088997) (lf 12148088997)) (node (lf 7047159881) (lf 8412724221582542372950) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 990879888481452046) (lf 811051) (lf 811051)) (lf 3473717))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1035951066443415557) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 990888684574605326) (lf 2056429) (lf 2056429))) (node (node (lf 2885902347) (lf 3178857) (lf 2885902347) (lf 2885902347)) (node (lf 7583703057) (lf 1144013269855010868) (lf 7583703057) (lf 7583703057)) (node (lf 12544308436063486509076) (lf 1022399588314824718) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811091) (lf 140752253534230) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 1144013269854748677) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 9371954895824997842998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 1022413883442593828) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913527000) (lf 1153030367398641702) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 990895282853200012) (lf 138546787221511) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564859) (lf 981902372551442508) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 140754334236734) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 17181671612) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 1144039658134208517) (lf 3288670247) (lf 3288670247)) (node (lf 1495254455082893380) (lf 9298185953719744233562) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1974509) (lf 140751448162318) (lf 1974509) (lf 1974509))) (node (node (lf 1140973581) (lf 3359091) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 9371981916323250487348) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1022405086275698708) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 140751448260634) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 1080963975053443126) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 1035930175722324026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 1022424878693253158) (lf 140202833862875) (lf 140202833862875)) (node (lf 1711436586065756268) (lf 1153029268558086192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062927) (lf 125353386082388) (lf 12819062927) (lf 12819062927)) (node (lf 4765294659) (lf 1144037459110920268) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 15235514576) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260687) (lf 936857587298123844) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1144046255204073477) (lf 12416589993) (lf 12416589993)) (node (lf 131956429430984) (lf 9372081019704308629600) (lf 131956429430984) (lf 131956429430984)) (node (lf 2089199) (lf 1153018271562596372) (lf 2089199) (lf 2089199))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 981884780365316150) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287332377) (lf 1022413882503069718) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 140750106132512) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 8855401027962940342330) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025212121) (lf 1044959919931719728) (lf 123710025212121) (lf 123710025212121)) (node (lf 14093884496544902529086) (lf 120958897029176) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 981902375571374166) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 1008926169741606996) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 17181925596) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293467) (lf 120960776274008) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1253509) (lf 3539291) (lf 1253509) (lf 1253509)) (node (lf 129754184581260) (lf 8264979113515059462196) (lf 129754184581260) (lf 129754184581260)) (node (lf 14698602707) (lf 1022401787203895308) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 936839992024809494) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182836929063844724740) (lf 98964972666932) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 8265105215404137693238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 1044959918455324698) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577650871) (lf 1153018272636338212) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684845197) (lf 9060384844) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 9298185936127558189114) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 140754334187576) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067249) (lf 999903583498125374) (lf 17249067249) (lf 17249067249))) (node (node (lf 1017911383462019235) (lf 1008926172358901850) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 963880284776317062) (lf 1135033558256894036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175145161) (lf 990899679556829196) (lf 16175145161) (lf 16175145161)) (lf 3260711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764806) (lf 1135030260326170720) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638077641) (lf 9298194958719975735382) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 882808890587643918) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 1974449) (lf 8412697181293080428596) (lf 1974449) (lf 1974449)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 936845489851465754) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 837769595309211702) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 9371972910223507357750) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1022424878559035428) (lf 1826911) (lf 1826911)) (node (lf 1153056760108089528) (lf 140752253665318) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805797007) (lf 139646433067015) (lf 10805797007) (lf 10805797007)) (node (lf 17114325175) (lf 1080981565829988428) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280644) (lf 124809335308356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 8191237178713918963774) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 1080990361923141637) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 9371981937213971415130) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1153043559927758862) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3506547) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 837769591349788726) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 1022418280415428628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 1153011675298037792) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 1135007170716205110) (lf 14563942553) (lf 14563942553)) (node (lf 3825655849) (lf 963872580610719802) (lf 3825655849) (lf 3825655849)) (node (lf 17114603743) (lf 124809335062566) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756268) (lf 999913478297468976) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966513807) (lf 131948912214021) (lf 14966513807) (lf 14966513807)) (node (lf 14161584323) (lf 1080990361923141708) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 17181728976) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 1044949475913433156) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204807) (lf 3424599) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 1144052852273938437) (lf 3959775267) (lf 3959775267)) (node (lf 1080987069898621072) (lf 9298240002412830916708) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792662171696) (lf 120958896734228) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447603) (lf 1080963973643862070) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210304249880) (lf 1022425977131155478) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798679) (lf 990899680899006496) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 1035930177802911802) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 8412697184591615311930) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 140754334122032) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358953183) (lf 1153025970560024632) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15100813465) (lf 1035945570965700694) (lf 15100813465) (lf 15100813465)) (node (lf 1026930679425286276) (lf 1135026961187029076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960348811304) (lf 140753059471464) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277089) (lf 17181671632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3473761) (lf 1384593) (lf 1384593)) (node (lf 11879637135) (lf 98961684267060) (lf 11879637135) (lf 11879637135)) (node (lf 14698569875) (lf 1022413881831981068) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014896) (lf 936849887629606934) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516071190675) (lf 963869285364187188) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 9298122883533751631926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350171) (lf 1022418281220735008) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577798361) (lf 120958896865316) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684894357) (lf 117656804573260) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 9371981919621785370682) (lf 16980091067) (lf 16980091067)) (node (lf 8302034753247350751392) (lf 15235416252) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17249050849) (lf 120959433932868) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773132748219717271556) (lf 1035947770123173978) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575395639430) (lf 1144052852273938516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 140752253452300) (lf 893027) (lf 893027)) (lf 3260715)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 1035953265466703877) (lf 127005875314855) (lf 127005875314855)) (node (lf 630859) (lf 9372081014206750490710) (lf 630859) (lf 630859)) (node (lf 7584194661) (lf 936853185627668494) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940491) (lf 3506539) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 9371927873127721943092) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1022425976594284558) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 114361827016730) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 100064484294710) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 9298239977124063477814) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 124809335046180) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507))) (node (node (lf 12819112087) (lf 117656804573268) (lf 12819112087) (lf 12819112087)) (node (lf 4228325409) (lf 1026940568519524428) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 140754334285892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 999913479236993086) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3457357) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 1135033558861054054) (lf 7046897705) (lf 7046897705)) (node (lf 1504262754990112838) (lf 8855464099248444571744) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 8523735143) (lf 7969669061156398088212) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 8264979114614571089974) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1022435872601735188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 1153018272367902752) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 1144014369970962486) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 1035930175722389562) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587351) (lf 1022418282294476848) (lf 17114587351) (lf 17114587351)) (node (lf 141304224522429) (lf 1044956071641022512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999887088542466190) (lf 138547391594580) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8338874188302428700867) (lf 1144046255204073548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022439175700070488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 1153043563551637572) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3227993) (lf 598033) (lf 598033)) (node (lf 11879620749) (lf 819754093328646196) (lf 11879620749) (lf 11879620749)) (node (lf 6107603027) (lf 9372026979807314968678) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363537) (lf 1153029266679037972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 9060319237) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 981884780365381686) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 1022439171270885398) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 140751448309792) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 1135009369000722437) (lf 14698373275) (lf 14698373275)) (node (lf 11585104749883086422042) (lf 9371927876426256826426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345490593) (lf 1022425979412856888) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106334) (lf 999913478834339896) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2617548835) (lf 1135024762163740677) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1080987063388209236) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 936836692818788364) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 140752254074968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646761) (lf 3391845) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 1080962874132234292) (lf 12819161231) (lf 12819161231)) (node (lf 64327403610181) (lf 1022424876948422668) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818463007429755056) (lf 936853186164539414) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 1026919677798285319) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 8486484158687564480566) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066907) (lf 1022425977802244128) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985273) (lf 990888686185218086) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832607393) (lf 125353386082380) (lf 14832607393) (lf 14832607393)) (node (lf 2072765) (lf 117653516222540) (lf 2072765) (lf 2072765)) (node (lf 9445746396616225063072) (lf 127558584074344) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162371) (lf 118761215983704) (lf 3162371) (lf 3162371))) (node (node (lf 12148056227) (lf 1135026961791287386) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 8855419057754612645974) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 1153003977508569102) (lf 909387) (lf 909387)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 1080989263955099748) (lf 15503646887) (lf 15503646887)) (node (lf 6107521035) (lf 9298167939321234718810) (lf 6107521035) (lf 6107521035)) (node (lf 7315693645) (lf 1153029266276384782) (lf 7315693645) (lf 7315693645))) (node (node (lf 1215980696489771014) (lf 3441009) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3557187619) (lf 9298167918430513791028) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748119) (lf 1022439170734014478) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 936857584479551514) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 1008906381149601846) (lf 5972959257) (lf 5972959257)) (node (lf 7010591510958326464662) (lf 963872580610654266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 1022413883576811558) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089211) (lf 140750106263600) (lf 2089211) (lf 2089211))) (node (node (lf 14966841505) (lf 123154228576340) (lf 14966841505) (lf 14966841505)) (node (lf 175926021652512) (lf 1026943867054456908) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003056068993060733092) (lf 1022439174492110918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 999920076306759742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3408207) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 1144040758250029158) (lf 15637749927) (lf 15637749927)) (node (lf 1504262754990080014) (lf 9298194964217533874272) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 17114734831) (lf 990879888884105236) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 9297996782744185028662) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1022401787874983958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 855787294031331360) (lf 2007221) (lf 2007221))) (node (node (lf 1269907) (lf 102260219002885) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 8043744288718243676218) (lf 12416639145) (lf 12416639145)) (node (lf 193520556818520) (lf 1022425978875985968) (lf 193520556818520) (lf 193520556818520)) (node (lf 9445872513899808129212) (lf 855787295641944120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581216882830) (lf 139646433132551) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 55531042021443) (lf 1026938369496236116) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 124809469722718) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 990910678565584966) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3391835) (lf 1253511) (lf 1253511)) (node (lf 12684927117) (lf 8855256909476329340980) (lf 12684927117) (lf 12684927117)) (node (lf 5839151171) (lf 124809066274904) (lf 5839151171) (lf 5839151171)) (node (lf 141303419347153) (lf 140752253517844) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 138547525812229) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1080963973643927606) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 124807187480602) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 140752253616160) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378011) (lf 1144016568994218042) (lf 14832378011) (lf 14832378011)) (node (lf 1126004373065261210) (lf 9298167921729048674362) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345474257) (lf 120958628094008) (lf 141302345474257) (lf 141302345474257)) (node (lf 9408965512754617893054) (lf 1153043562746331192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87650737709102135901454371) (lf 1144031962022789206) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118210990497987) (lf 1080989262411497556) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257833) (lf 7231952416195958210572) (lf 15638257833) (lf 15638257833)) (lf 3326245))) (node (node (node (lf 1812045835) (lf 3539301) (lf 1812045835) (lf 1812045835)) (node (lf 130854635831438) (lf 1008905279020630068) (lf 130854635831438) (lf 130854635831438)) (node (lf 12544182333624451366932) (lf 124809334849548) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958515) (lf 999913476552638486) (lf 958515) (lf 958515))) (node (node (lf 10256777044238889312262) (lf 1035926879402246196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 30239992635415) (lf 8412724203990356328502) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1044959918857977888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248887001) (lf 120958896881702) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832607373) (lf 131950321729612) (lf 14832607373) (lf 14832607373)) (node (lf 8523341879) (lf 126450682986572) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 1022425979815510078) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 17181573308) (lf 3326211) (lf 3326211))) (node (node (lf 15369314469) (lf 1144034161046044762) (lf 15369314469) (lf 15369314469)) (node (lf 13490512069) (lf 8486511197877514797142) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 1153009475066789902) (lf 614443) (lf 614443)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p38984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361a884c13100f1441e14791058c8209fa81bcff70d6240da881c46707660f9a880c22d03dd438e39084ff09fa183c87150ffa1ae184a87ec14321f70dac1af50b78e3e191c85b4817902e209443350f98e3e1b743218758a1ef1c6c1c09038a1eb093c0f7474b8e3214543a5484f916a213a879c873108943c6098824721df030403c50ed904a205a875c8a3110943a60a281b8a0f71c6c1c0907a8e970df43a548c9919220343a3c7170e8e1a141a850e7a04622ea872c64d050609ea871c69d0ebd438638d837b20f5437e22e851109c1437645f886ca1b722ec41ec8cb107941fe2bd907ea1b31b2431b8744a1af18443528500a1ab0f6c2d54fe78e460d847f382b5056e42a23dfc8b70f7d434e3e790d1a0ce016a867c10100f11e1e3198786912b18cc3a24601912a1802866c63f0ead432e320827aa1931b7c3ab50a78e461aa415a82b7214e140a850c7232141431e3918507029a428627e86a906c51e063c088bca11f1c6420c8621211d1e1e38c88710f0e42821aec14306b91e1e42e87450f0e19e439750c591962172850c71909ca138c2fb90a0a1871c5c3a550c18c761d2a3aec63f0eb942fe45e88bf1039406e80d883ca0731b343a448718e2a232446687870f0222ec42f90388f071e0c438435d8e460abc1c2835ca17b1c8c1c38362897b1b9c0848328896f12f434e84b68e4f1c5c393908321771c5c36486370e8d16be2bd85aea1731884398c6b10e6142de1c48758a16b0e3c3ac48918f0e224430050b38a5a15d2432c78310c942463919090a1631884857c5210e2e42b439388bb0f0e21744648feca15b148420d863b0e2e19e433e8745089a1382855c8bf10bd42a621190a7884200aa852c745089b113442f50a39106233a850c6830e89427e2c185850055427623385330a05426e36585230e8942664618837914620da84bc64d212b22f445f889ca1273fbc44d509186de1d02847c8cd0f02217c464878711761c9c33e84e0a11b18cc845c7170e8d42262bf86c10c521672838c72320e1421e2bf862b20a1421637381090645420e83688c8a1031aa425f4883916a220a449c8930c0141fe1ed85ae90a322144518850a0fb180443188a3112941ee1518350a0f3115424c507788ce1b9c2998109097d1d1638b8744a0eb1384216907390ba232c418507182860d8a837c85d20db232c45d506b8c8a0882834c0d101e9419e44c878ea0cb0eac1f45063807208e40f0820285df0c4c1a342e585ca1a5c17750618f56417e45c87caa0bb119c27e40d781ae0354355505b85520d6a7f1c2a706453d163728fe29c9b1a7c35484b4857b393415e8f44a0b300dc0948078a09b16c4202904ca0af1afc17443cf8afe160c1e75055847608e4132505387620f9a828c7230c254136024904c9d5b08d41188eaca09f012411e8078a09b088401483eaa097199422850498c8a09f2823c04b080a01e2822c34720871afc176504182da05cc17647d791721f5a81fc239009207841104829916e20a281ec7870e5f22ec397503b8e2a203440a87870f0622ec432903989c6139433e90378be21cba81ac26b02d20d82819c71d0c521b0439d5031881e01e2817d02f0e5e22ec3c3880d114e0d442fe868ca05f17bc2f9868d06a222ac45a8810a05b01b426e4897907218043c18896a05711542618498a0531b6426a84b4a04f05440aa802aa04b119c390850308420fa2811c8cb10194086806853ea037232c435444d8f022332223c44700e21132804c109037d3fae20b842c9fcb3f94281480f919223343c387811176203c395867f200d2f96196839e975f042425c482398ae208c45d88bd0f0e1e0441e885d119221b45f28baf1fd6146c38b84171fee30ac0a2863b0e96150c21e8379038202740dd48239046315462b871720121c9c3108bae98930aa417648238d76208a588c5790c3e0f1c24382c10b2d208e1bb862d0e3a315c28d87170e82208c42f8781119a31242f6874b06f20df45888b6a989318b438e83770e761d04411885d0f0e21d4418850918562ebc20c8be5203631242bf8427077216842cd81ff0e021bfc2f1842d0e2e18b438e83770a361d04411885f0f02233441f885d0f0e21ac2848c2b175e10645f28a331462024c134853f0a860a3426181c100f23034081813302ca18ec3a5843d06f202740da501f8372407613881b6a03715e41e386b5085e165c80cc09303d209aa80bc71d0c5a0ddc35d873aa02b130c29f50138afe166a808c7b711661e92805c6e70d552c4638b8b1102860d727f5c50f1fd630ac7f6c7170c76106c3a2868309c13fae28787170a6630343658fea90471c5c2848c2b0a2a3fb480547858f0a208a807c4090e0d40367f7886aa01714246158baf08321382804c6b117c9401e39685f306a140160fe8078a0071c5c8014ffd8e2e3ff43c388bb1ff6203c3c088cd20071d243a586790bda1ca27fdc3530cfe3fea800c8cd1fff22fc4074ffd8e2e203446483530d0a1d227fdc3550be61ca27fcc71710ba217c3c387811176233439385ed0e89224e45f88929fef1c647fac45709c13fce1d583ff0d7a0f427f8c81b1fdf232c4644fed88ae2f92588c2af16221b347f5c63b0e893fa63c188d29fcf140435483609fcb11b4237802a9fc71604322821f0b793f86370875e9fbf145c20b83db086d) (ReplayFast.packedGroup 6 0x1d6e38f875a8eb31c7c3ac47578e3e1d5a3afc71f0ebd3f8638f8fe089ff1c8427f44fd8e4213f21b1c72306c5140e390850289f71c8427d45018e42140239ec71d0e79079e2c281e6876f160c1db45bd8b0216f2085c047021503d601b80f48b3b15fc2ce459f8afe167a2ddc5810b7516e62c085b88b6f16042db42038072080a1e6c03b07990f4e01d83d287a300ec1e8435b8e460d6a1afc72306bd0d8639183608b4315fc2d047418e3a1d0239fc71d0e7d1cee38e873a8e731c7439c517f8e2a45fa8b5c03922d5359e3118d66a32b189c8a350d78e42435a1e7c03b079d3fce01d8ff28eef1ddc007519387d6160c1d986aaa3231aac06f918ca31f11a4235802aa27b046c019913ca31b1844048909ea3170c840d88324876b3b1c7a4839b1e3d007e1da8425003e11c22d6c6370b593fa638b863b087a1d34422cfe91089462605b80bb04fa40fc133518787620fa28c2c6930d361c1a8c1c38304fd454e2c0821f22a545c635e857f0b3a1c241219170a3031af42f08706a2ff1c6438b8c34a2eb45d48bec04b096d45ee2c2820304cd3d7e20b843c9dc33d7c1cd8ee0981f1b243658c0e975f14b45d7516f868245ba2cdc6bd201e166a388c51b0e2145e636c84b90d2a1c2a8bbc10309ae45da8bac6d9096e45d425c51778db212dc25c840122eb0ecc1f447118a42307a387c70f0d1e1c42351c4d90d4545ce09381250e1545c6383870902620d1a8b7c33f00f145b636d85e9067e1c228b5c0610036080a8b4c04700920ca28b3c6db06820404191480d8e2a20328b2cfef10e9437619582c4917b437445e506d8e2a41b28b1c695093e1c2a397c6af0c3a1c5439751618d5e1874394c7150e51457e2c09152a2bb1b546e6490d86fe0df448650b78daa42da8adc41b1fed45666588d0b058235428abc3db1b3d455601b80390d7e31227f8cff1073d1cae38a872aa2a7175c36b8dc6a2a3175c31e866ea29f117428f84e2a0db1ca4464d06d1191210e4518842a07b147c3a2480da07a20328a6c8c722971e141ce513d88f244f28a4c2b90d55450635f9140a28f00d401c9145851e099a8a1c29b065a0c1a8a0c03700720a9c19e82eaa27f0f1c6c7513b844a34c288cc27106c5373631f87589b8f18f42dc4dbd8a6e433242ec85d119621ac29f4db3a0e6109a6cbc6d909a21c1a6b3c57f0d7a17842cd46918d2236ca5eec37d0e4d1a46348803500722f74334826690f7228c43d4d4f8c6e16aa3c6c8b30f1a016a348c6910c1a0a3c339480f80b6203c0f74d1d8d5e18742bc82eb03d216443948d0390f222d44604cdb824a01e265ed121099922a61a080788f6722dc3d946a389b601e205ec12d01791a6645f88a90d191a463518bdd2232371c34c86911ace1c2c33485d70bd2161c6a78dbd227601e482c810d068a04b40928341197a340c66d802f018e02c401f8dcd0442418c0148d1d07a208b46cb83f908f21e3e3c7805a9b9b00fc6a780b10c1a09f413d81b31b9a124429e9139223f071c88f87b6a27b44f407488550f5722e43d54dc7888a371a89ec3f9099d359e3348705227e02fc6b3913d1a9d44fe38286690bd2359c6a7913b00f204bc89ec39b1a0544ee306912ea273031c07d51378a26148428e8c04a26b148c5f8505f8a2e2fea3cbd05f0f2d44ce26d9131888a01e2897c045009209f2896c37b163544ae36486d1163544a614e82a314c1449e18488cf100f22d440351258d6e22ae45a88ab0d191fe645f87f890af22cc42b51238f921e8645b87a0a243215c88fc8b30f9944761be837f157d2146367849910a216aa88dc8b90f2d3746290852317f1368e08483249a6b04bc05ec0bd00f12f7635191190d421a6430686910cde19b43848bdd048e03046d18dd100f2413c02585b91a6a28e26d1cda31ba300e401d8dd11a3a16346cb4da381821a4434c8709048e0a0c5ee8079209e183435086990b72012c357861d0d221c24195871f0e261c8c69a8951147e0df41ce90bf0e5134d66e88d350b52368a88cc6990c1a1a442f3866d222f10343835113813609a2351c6a31af52f7634c86910e0e04c438446a397ba1a4434c86a30e12359c6d986690736353a888c51517e5371e6e387210a1927a64f589e900f1361e02d81f1101f1f5c3c546a3a2221c142eb85e71b0e1a8c889880f17bb340c0bb8dc6901f36f44078dc702fa32f423c8d9707ab00ec1ea480f9a9e1c7c3898723166a2f8c5ee8399101e42ea3c7c78f01d222643d75115899e419e02d906710b1444e88886691b654446306910f851e19ba885c04505011f6645987d89feb28a451680789b0f1a8430686910bc219bc12a859c90bf02dc03c46a38e261c7c6298721184e1c8c5b3837d0d321a4435187090bae312c36486370a42106c3a688cd117e217c7fa8be08d47361c38f8c530e462d9c1be8721184e1834885866f0b7e175c3828c4b0a421a8c0d88dcc910b05fc13346a38e3e314c36486370af61c8461387130d461a64290841b0e9a23444518843110a10dc86a83d709763022885ca2514461a643488283048e442c33480c10e0e1034884510b86561c7c629872316ce0df43908c270e26183433685bf0bae1c146258637221630e43a5910d9fe20e72885c6c90c6e15ec0e685750a1e14b43a68c0911a243ac86a4d878e3e314c3918b6706fa)) (q (ReplayFast.packedGroup 6 0x4a5e8c784b8a52b1b2485d90a311454a4e35484b8a523037c01541ef83ae07ba947c6b3151d4446605911117f94a363578726a517430c806854287070abc1c1528988aa1202943c0e7250b1eac3da52838506024c13452818ff60b1a93fc29b245d49f611890d0a4f7187c924438387060d8a93cc5790d6a22aa93bc419085d49d68688859099549ce35d8706a4e318b41b6873aa4a71b6c9295239855e0e0c91c526f843e0ca2936c6210e5949ae34185f709c149a6196829b0611499e19e925ea4cb234c4629002a4c718b439d5261855e1aaa8fcc4c123f1494e35f9252a4bf0a9c82b525d90ca496e46292598d621caa92bc6bd0b414956361873a915f1b8432388aea4a70cf438552518be61ca2927c2a7067a0b9a926c6c50d55492e22b84e2a4930f1c2cb524784020bb2922c36705520d82921c2012049416e1b3905aa3731b148dc52418e52420c3a4523f8dc61aaa91ec5fb09c148ee3108ba2a4730d8c0b5835aa46f022c015523585361acc91752338c4245da918c2010b3948be2bd86d1115548b6359872aa4571e343d2522981e601e2913c45d08ae2f02912c2a306a5488e162922190021a3290fc06d08a1487615482e8a4371b7c3af52198402485e31585a0a42b1ac48cd906f20713f9e0a68fe6a42718b41bb8740a423115423e520f85521aaa906c86511a61d22905c6af0e5148260fb8264a3fb115c8fd51f58dae47d22a0c6b10d96130c8fe8540a40f1acc7fc52058baa1c1a901c3af07993fe67fc84e10be217dc900c72921061d128ffc6b9115547ee3588d4f1ff2138446691faa3fb21b443587811fde1ca42f68744a3f717dc3a251f98b7e1c1a8fbc5bf07ae16da8fac5d523dd47ce43284e2a3e3420c39451ef8c8a16da8f6c84d118947ae1d583e6a3d3466c8a7d14f1189479e39491e5a1ce0d4a8f1c61f09861ad422a91e1878e11f421391df906e212a8eec50b0e71476e0948346a3b342ac27051d78e1e475638386bf068d474e31486c10e7147462f1859aa39f1a6446651cd90ca1fba8d6c6292359472e1e391baa393092c2f551c7848e0d1a8e2c78b23871fa410451c18932213c43051bf84561e328dec29d06a53b867708f3aa16b187c85a51bba1ea40e28dcc20105cd46de46690ab207146d61e38fb49a9f42ac3c08d4ea3670f1c26184550d6a11f28d8c0fd235f1ecc3bf51ad8d82404a8d5c50b0e7946a63048738a34f191c8d2c6d50ead468e20c888ca343191c864519f88fa4676426887ca33718843945189a0de1caa8bdc621227245de8378728a2c7210c431514f8f0614fa89cc45d2267106427051198d761c22880c2490bd543fe20d84e0a1eb11f486fc84910c14356292846709f542d61e3858e908321044278498a0eb2194270503988323fda68ec7151a3940de39090fea06b1c6483a50258e4640d2803c715205d3fee38a900696231adc5884fed851a46227f2c57f22f53f7e02f917690a315ec4284dbd888644ca6a7c715206d2ebe3908fe491971c547fd459b8afe166a45fc6cf21a922e60259024916f14847f648b58c723f7a2d6c57b0b5922ce3738bae91631a748b148af8e3e42d2456c7232231229e01f9138914715ec6a748a18e3e36f205ec2470179226638b914e911f00c487a488d8e32437a445c03122010bbe09282ee91031c5c81c43558e360d522c7c5790b1d039e01780e68b5715ec2d541f1806207c20f9c03103e507be01881ee879300cc1e44095805a025207ec03f01f903ee01f80fa81ff00fc07f40f9807e03e2075c02f01d5027e01e809e84170104105420d80820832104c04104110846020821081db00bc07641f5806207d2107c041041d03a601780e887bb010c1ee47498e2e1d22419c8bf106521de45f88768fd7232c3f5479191961e42439c8cb1101200e465880284a72264129477b91321dea413c899104d1f9e44c87e68fb722643ed479b91321e6a3d3c8990f4d2096459888a8fcb22cc3f247b791661eda3d6c8b30f5920064128800909b21cc426483990e620e2300c8a30c01077e45181de90f3228c45047fb916a1fea424c8b5109121a645a887890332064447485b9032216a417c819105d1f4643487d08feb21a444647f190d21fd23f4c8690fd11f7643487dc8ef322e43bc47c191721f023e9c8b70fa51dde45b87768fc322dc3f0468d91621a323f7c8af0d191fb6456868c8fd7229c34642538fde094a3e9c7eb04a51f463f882528f271fb412941df8fa6077a3c8c7d103bd016e3c9805a8f171e4402d47898f16016a3bfc78900b5003e3bf800e8ef71dec007477d8efa003a3bcc779001d46661e3861f0d6a10bc049826b232f07a42cb50c18e2e43021a8c71b06a10d6638d835886a71c6c1a943578e360d5a396c7150e591d3638b874c89cb1c6427244e98e3213a2270c71909c1138e38c84e289cf1c6427345918af216422cac5790b29164e2bc85928b2f15e42cb51878096461a8aec71f22b9373638f8dcc9b8f16046e346918e3a1a42881c04b220543ee39190faa1fb1c8c87e475d8e3e1d72866c71f2199432638f90c8a0d701248355069806e41a2832c04b20c9426e31d909aa13b1c8484e505d8e42417282dc72320b5414e0259052a09b08fc8264221809208821f5c04b07d50fbe02583ee87d3012c1f443e780960f9a1f6c04b07d9) (q (ReplayFast.packedGroup 6 0x1fd43c553938b02160c25083eaa72316a467b538f817619ca9c6d11b0129236e01b88daa7171a6c353838d06454e2668c8cbb0582358a9c2c57f0b022f8c5f685c117d14e064668fff06a54dfe2bf858100c601842f55231832a0c8a8abcd630736351a89acd090b1a355288bccfd1aba0e6c6a250678afe16045048a050b82283270dc0bb08a136de05d844882ab1a6c349840f222d05460aa8151213d1bee34d86a50b02011c0258a09097e1bec4e44d9f8486080a6a5c6b70b1a0b1266bc743226e44d2652cd011aca0e6c6a548f79b3e36dc2498cd691d3092c1a348db81a6023484f46fb8a46455a2d9c40f0cd24be218ec37706331b043a040eb8d8a48c206ec51f0a2a2d0206dcb3f0a322d32001c03f000637da028d0670991013e3159012800b049c253810a8007036c35f80411c06000c18b8e0d01b6010c71090691be200147148ff30d7a1be470f906301ba38c2002d0691be201047018003062e383406d804f08f2001470f404f8082380c47482c11c021af4831400581b6010c7f98e208007036c0218e2100063fcc70f40038b6637c418e80431c420c642538e29095e38bc24480db0082380c23c88db000623a402780050b0e418c700858d058238c437d8e0c809f011c29e8dff1c4e048c05f8079209e08e470682c11c01000e23c8e2f0912000c0278051057603ac3d8885b099214ec29e8dff1c4e16d605f84488b67036c35f90688b630eac1e8431d808638842008e26800b0014027805109920f2441388588633036c0208e03008638848268e31063238a42d8807500ee042c01280d1063a08822d8c3191c52010c71080411c06413471885b12712042a2d8c0db00863884013802501a20fac18ecdf1008638840208e030b661a3c35f8ff30d7a4dfc70f8e0108f216344d24319808638840208e03209a38c406d81270216034435f8ff30dfa1af46f88e1f1c1a418c06ece010582163447b40db8082380c0218e21194a328c06d8127094e100c18c810b004e03742da83ea8633011c18e8319062e1c242d8919281b74e146ff80411c06010c710938b2702010470180431c4232946518e1b004e009406d8221096601dc1f54e1b8246010470180431c423294651810b0966065c0f28e1b044208ec11e8e09072a38329c5c0411c06010c7108ca519460c7418c86ab09660ecc1f78041043e380a9c2c0431c423294651938b09664e140218e2100824e0470144b3895a12cc355538b8082380c9c580431c420c640f2938104414e2e11d823d270f38241cd8e0ca70b010470180431c424e1c8269385271304943875387863a0c5c385538582164134012870f270708f411053818b6216d43835069824241a29bfc20320c609142dc46638dda1bdc355465b8cc6196c309537d808e01140df537b82ae4de69a990a78d52429a9bbc13526eb11742745373878e4d0a8fdc4570a4247ea9b8c6cd211549c635d9270a6df18f42eb866c8f4f1e9c3e2536d8d9611747fc467788ba4d9233ac6770c0619d29b5c57b117d4da635484f706c54d9e83784e6a6cb1ca49b1d06f21fd4d8642e90fea6bf0a6c36987eaa6bb230c43c864aa14f140c21190a6a6b7119c25a503d8d9640f29acc62b04d14d5e20b8436a6ab16fc325535382ae0d8a930c72324c14d4687688d521154d3e292905ca69b0dfc845534ba11617e41a853498ba618f43365221a5520a6c9105347a4060f341d584b4a68b21ec43153438b1e4d06213933f907221f2807c3d50816403a99ec5270ead4cee20583d4a56718cc1be92b2a6730f6c84d852311a24cde4218436a66b12e440380f706114cce1dc8426a66343fc997c865118a1cb2996c2a70d554cae319861b0c954ca62df82830c994c9e34f82e6a64b0804315826490ef21dc44e53239fde422a990c2ad01e20ba298fc5c10b1d4c7636d833d1fc54c6e8498744a63304ac26e52318c5648c298bc82318794c562f4914700f14c4e37c86ef0d554c4608580dd81ba036c355530f8c8a09ea986c479018e03aa985c2ab05620d1a984c2b506c14c1e2d4820aa60b0b7407a53038d8a1682980c82f0f794bfe321875ea5fb1e2c3f88288a5f708ac020803103ae361c10587e10faa1dfc2e581f0a3ab103c206807700ea475297cc0c108a14bde03b807309b94bd607c800b04114bce0a284fca5e33974977c0c9256d4bb640d839e9b0f00c42e385c11b0d4bae03b806f089d4ba630c9096a5cf0fdc3c650bf97ca42fc972c61925c71acc39452e1854e4a9a840c6e70212420425e52df8dca191410f85b8a5bb182413252db8c5a4b663618740864f08bc018803f0226434218fc3270d3e0c7a96bc11b018e124c07e52d58a42266a969c7ad0fe54b460f18202a59f156426e52cd8d7a1672965c59907a14b2606480e8a58f446c3f152c58f6a4b0e3d580e8a583031c07487a90f66229a95fc7e10fa94af688d87a2a57718ac309528581ce4a1407d52b9819a04f407d87b70f854ade03f8095027a1efc3ca47479fde408c3a352b58d4e1a6c19252b38e364ac4300881311a21d1a958c6810d124abe84592ada0020d42955c2410405425e84b8728a5530a6c19682c4a54f1b6c19052a588ba11545e752a38a32147c60c52a18bda422a94fc68506a14a7606680f89c8300bc01980311c814a6e3c587f50ba14a6622e845517a1) (ReplayFast.packedGroup 6 0x1b0e30a8371292a2f643618b7b0e76187c5e980eb0402199c13254958c422deaa47d48f17b5524e1bb873ea8bf1b54a2f41c98396072403c5491a0460d4292ac37324a9523e1be92af0d9a1b24a46cad92917454c5ea5489a83216da938c76d24e1521e29084e4a55f17b42f992aea90b1b942de5109848e4422a41c4a90215520634c8805060d51fe20083ec8b771b8c2dd547d84561634a3dc1d703e151e636b85b6a8ef134425b54758b32080aa39c6270ce151c63018264a8df00ec05d8079003a0f42a36c6d9097d40c61249030a8d702fc228542f8fae50baa34c2ab0055519e1d593eca8cb02dc22453afa75e0b1aa31c62128c31064213545f8ece4332907c723241d517632383930eb1516e85e905128b305240a3c147213d515e20b8426a12b425432748b1896e1b6445884b4a8ab160c2c086a50d3612d4a29c40107d151462bd86311121513e62c8b1b18a651362ea92de8e7b1aec39e43198c520c62a25c8d5218551264668fff2449511e461887b0b2d4c7e30b931ea88b119c29884faa8871a3c34f82e8a88318f42db52c5818e4b12a1fc7b110b6133aa1ec7a527d150262b39408a387470c3dd543b83ae0822a1cc0830152044495c8513223d004e00c80130256103403c5437880601e2a1ac7892867446c9e754318de21bf406b542f8f96071a42cd0d110b21332a16d0d10f9e071aa15c649088d509e0139426a85310241e65427894e0f9a96bc0fd104f4c041ee43c988f20e9c96b882707914b0e26592c310a9509620583cca847102c1e85421880a0faaa0fc17b04d150760278202a83701f404f524d854e4932a0cc3ab07fe0f32a0bc40909b9447e088911f01f54f7e1258078a58b043c96293dea82b0c5ca09c23d068d50462f086230cdd45763b3915ca81f100c1f34315862a0c34355540d8dc21d6a973c04325cd502e009801900f10b7e0f182b88023004400b807885a30b7c16886aaa81310342da5407875a0f42825c40f0abe412a170c2d104050b4e07a82d305c21aaa964c117259150162068127094a1372965c40b25951e3e017878ea737189c9cd5403881a50062b28450a7ff1b341bf832d221a422a96dc37325b54ff61d783d284eb09d430953fb892603ea9fcc0c90582039a890c1c722421322106c7e904194fde0148202a7eb0444066911f01f140b6038902ca7e708940eb81f2a583043c9605061838e418407451eb87fe47aa818c0c120614fc6207844aa7df00cc1fc90d0a7db101c1e653e98106027a9f1c3971ad14f1e1cc8d38a2d734e41cd8d50a0cf023c84f48eb867a367a37dd3c70c5a1a4c1bb873b0ec21db43b793d10e8215fc2c1850907a645ac475826b25561bec0b282dd01e2419a9e4c04700924ad29cfc27104de4a9a833c1c10c224f2426086ff27c6427c0318047008a017422881b70a1e4e7c8338d76a73f15fc2c183d30b024e7c4d389ad136617046d5539f8afe4e7c9b089eaa73f4e7c4b8936188ae4d829f1c0a301214f2634d86930e1a4dfc8c693b58146427a37dc1c10d4e1a4c0c082e90e06456437d88f9827e23e237dc69b0d4a018c025805d08a212ec29c93b50df5456602380d911f3050484f48eb8afe160c1e9916b27a21a94353869302d202640bd825705da45649f188eb213e4fa406f48eb8afe160c1e9806311d623e447193c9273d4fa66588117008e427c06280e70f5e1f6c9f4913b1a4607bc68553e98afe1604880840f1add4f8e35393d10d4a16042c2804920aa088484f93d5820a037a8acc25722b21c0412b93d10d261a9c176869b0d4a35bc9e4806300ea01dc206909f0e1a037c0828346a2d74f4434d86a50d4e15fc2c2869304d209940b4809902f64f546cf93a1040645ac386807700e6427c26e810701bd4f56353869305d20cac38093d4a78f4f8c31683770d261d0439d876d27d20aec3b093d10d4e15fc2c0858302be05d40b883d304d64ef417492670e021c0c81f8d7719be32c46b58c731a4635c41fd93c701920104115811b08f244f407393850f521ebc3df90d1027a029c28a8c93033a35d29e3c6a50d4e01ec041807f18c201140ca93c6a7d7066c6be53e982ea4f9e13592ab04d14f96653811b19f54f8e1bb8cf0a7c3043c9efc0c701f14f7634d86a70336065419453db84e232529ecc58d1a154f1e06f909ea7874f0c6d5513ba78e44ec68c53d7823e045c65b53d5a77a16042c28d771a72354466f8cb11ad608d405882431b3e045c06483fb0576039c3d790d1008200fc6918ccb062e08829e9c7af01d11bee37d8a14a7a300e401a826aa79f02b49e6c07f01294aae2bf858525554f2e0ce8280a793157c70d53c7846208ac68253c5806600c468753c387f6362a407c1d7101d4f060568c7aa77f1eac07653bd805e00cc65953bb85ba367a9dcd3b91a8e089c69853b9846a08ac68f539388064e4a9dbccf9276b369429e8da8a76719a48e453b1819244f23cbc0ad00fe02543cb81c69b3f15fc2c28d9ea75f408c3fb53ad8b1a33d29d5c11101f5209e41387b8a753010c01f8ccea74f1a6c35285810b060fa425d53a58d361a9c2c0858504420e3c19153a38bfe139a9d0c57f0b0a0914101539f878e362a9ceccf508f233ea271c51108ba138a9cdc2970ce54e66032806f017603047f253978afe16048e4910119494e469c88ceaa72b)))) (q (q (ReplayFast.packedGroup 6 0x493aab8c6ed05a555be1b88a5514a255bc629922981d6080499287010bc61794146922905c955be20c861b0d6a0f1c8ef8db32a05542ea8487692ace14ec1418285050e542c2b1855f0a0e142c61a8bb906e255c4ab7837b07322c6c19e951eaae30e6c761556fa64a314cab58b1b067a0e3479f556b878e1ad42bc861b08ae293c529871b0546515c41a883b10d221244558785216a121423e86d3073e172c08b8858aa171dbc3b482832a12559c5288a551772186c1b8932518a61ad41e3950b186a55a430186092ad613dc1bc837b04f62c6cab6c219298555ae1b88a5514a20cac1cd94af0aae154c76155698c3609a4132809303d2165c20b887d107210aa27bc72106e24c9462986b50d7e295452886050c12435460b84552ad21b6c19e82a7295e0b9c355855704c213dc0c3556986e24c94629857914aa294438d8b1b0546552636995492901542e1b891df2a06542c4318263106e024c93b51df88ae04d40e68187030a024c070927723be1212ab3c76f16e955961c68d5eaac70e348425561872e3ad2aafc4791db1557605080c2aab70dec91250cf837606e405090ceaab30e34aa3533fa67e49daaabc38d1e41555623e87ef909a1fbaaa9c1450a5213f2aa8c4670d55553e292935aaa9b18e4448554b87920e7aaa4c205296a530aaa3c52d2a8b04240dc42b3856600aaaa1c89f0c990d5627385ff06a9550631a864aaa7f20e43ff553d87720384242553b90ee192aa9cc09d07ae10eaa9bc6cf115554b60a2952c8fbb1f743be54b5855652d2a9ac0d301e954ce1e3861708ae10646d984e6aa6320dc213552f8836139aa8ec4192a3954b6293850721c50ebe1d79524a9f715fc315921929f65492a95c039006a098aa94c6471fc30e3c7f05527903a0e72a12d303284a1672926d21901d649341d79424aa4b4864a1280eaaa47186c30b8baaa48f1b149235521a5be3162a8fcf470ac63ae26adc0e102fa0b1c6ad87f6aa3b41f4a81551b82c20b741315519875a1092a8bc2052285545631a864eaa2713f4a88c6a906c1452e19686b90c3615e41e3914b085e0a1c142883510d22124455858f090a11f436983fd2a1f039442c514b878e10bc8a5883aaa13050ca84550b83d20804a85550d90f2193aa85cc5329fb1ad41e394fd2a07115ca81550986d6541e1c3835eaa0b1b6425c519990f620dc8cc55038832139aa80c8770c9953fe3f58874a9fb4d142cb54fb875a184a3fcd2a90ff20e72a7cc3ad07a553de2ea94f58dae16e20fdc1fb005553ce1d683cca9e32c6c196829b073a207c3fd922f255231640f494ef8d7a17548fa94eda832167a3fcc7f9103953ae09580f4a9d3012c1f2802aa9cf183c281530f878e2ee2937c87311353d6e10f930e9abf1b949374d5b9abe356c3f54e499eb6392423c8f50a9cb115c27354e3808e01140de54e19866537e28e8c14a9bb30bc28e8c10a9b7012488554d982860d7aa6bc71908ae1a62a6ac1570a524de2a69c143070553461bf9370a3b340f422e851f23b22332a67c6270ce54c9e3479326a99b0a9c0fb910295632ac41be837b15c52ac659e837f15614686322827b265216e2295c52b2341532e320828f0c4e19bc13285bf03d25312a64c6cd1fde408c84585f921c1440e10c81e6a0a74b7c7a284052206414c28054c7a2c222ec8118fef0d5e18748f383550d0a17e484554c58c3a1abc2c850a98d520ab48548502a98714a4a60c507297152fe1cf8305038252f607b81b6a9770e7c18283070da60f22a5cd4b7204e13f427f846f084600aaa5bc46d084213eaa58c507039a14a40a284ff09fa52c4354821b296b07dc0f354b382864912a58c4210846409c01580f1030952bea5786a909f552be27f84fb0d2a11b417381f7204d52b63138264a9571da436a8758a1cb191496f821f0b7e4392a54c7291176408c1be86cd21c217e489854a78c820a3c313827b20c60992a48c8bb0bf25242a52c4d108ce22caa51c6270c2552867a292df293f10141f3549d8a0e3f9aa4dc61f0c2e2e02a4bc529291f051428151f18e1e159c33a5131a3e2422a6c3c443226117262e48d86a62b179c98a54398c32523a961c11b25850b4e09482d2a0c3045c83053318a264cc295dc57f2575464e0259192a06b106481a53518d9a4d42908c6b12421447e06694388793033488f40dd87ea0f2206dc0dd01b54ce631d9338a56317d495851bb88ae46ea8e5c6b523953f963028fe4a6e318cc9b8546f880e51ba9fcc11927f149362bf924ca7f704549fd5483822e03a2986c11526194c1e115930683bf15f40ef47918afa1e4245fc639117d51d60939482a80b0914a3a42e184860b829f3c54f280907be11281eea73318149cc431d8c520c729b5c60527cd4c160949304a5c30cf497053498c724daa453c623269116b636485ac9147043c45348a18d92228a2d8c6df1141000e01e800287ff0ffc2d8549588120f3a97fc6dd25fd486636292188d23181c348506587fe41929a8c38126a241eaa34c2ad28d1523e8f893708b37166c5eb861b16f51b0e3b190328b37166c59992712929166e30a89a1133e1b0c53f829d292e0ddc5ec861d17a6523c3b3859aa9330a3c134459b8c7e1b542f086bd2822166c3849171052e45baa4bd497292b52545ec54978d8629fc14e8b7b0c3e2f4c8198763291d) (q (ReplayFast.packedGroup 6 0x22ec4608457118620dc43d8715050a0a1c0ee90b50f3a1f463fd8ac12a022da4954829b245e07a4a778b6e8f3b0dac45d90c52a0604d4a8341dd85061064862950308ae1864358871528c610b41e383c1012601fc9e687990f3a20942e694510fa207749178ac1161e0dac9ac550192ba257c53684f716d153e634b869f0e1953c6a948af8a97f105c3005497872654b2a17c6d3200d4cd619682c68fcf52ec0e3820b0fce1f3a937c049009616f2911d42f03e1477e09a9546a33b115ca97518781624bf276ec36b1db9452e20c842c9e4355847905123826a139a86ac36729393e86323875e9f1b141c0a6934e9ea302b432785f708593b76283814d2a253a2e019802d0861392689181c69b830e541cd8eca9ac34a1c07c487f8192039a41dc0c90275207e017803309091676287952889671dcc3b484b30b39205e9a4926f0c991ffe31a864c8b8f15eca9b459d8ede316a259c76f096654243b49567155a0a7435c8bb90c36171c2a5855b0ac6141c61a87ff05e21b6c40b883b18a6513c2bd8631103e18ac2ce481f8c3616fc2f285e30c9a358444e90ab2a05167635e829d0d72167438681e906560b143fd8dc1103e0e7241dd14b216a540443a85f90c62408c1ab8c5925be17742ef8d608efb1fa43be48178db61da42838c350832158c2ad854b2a12559c14e883b18a618ac43f87010bca178c6b0881707320e54a8f816b1d15358652a8a51026a392243fc6bd0d72186c2ce870d202607a419583b9058a54c43fe483b88321ae430d83c71f191ffe3b48bb90a0e30d420c84572a12559c35c861b0e3614ec58d837b065a1ffca78839d18a620841e395308fff2c6c22b86b917721c6c14187ff18a618ac41d85d518b215ec895922103d22214132483b8d7a2c6c2ce901303d250648fa8c590af644ac91047ff850e0a14196837b2ad5171e3b48aad1772186c2e38c350ffe0bc436d883b1dba314ca27944d0c6221fc2df86ff0bc63584326487f8db654243b49567155a0a7438d887e9dbb452c31a950090771b6c17895090ed2559c14e861b0e3620ec629944f289a18c443f85bf0dfe178c3258d61913e220c9a48c1708ce149486a9187096921fe2bd862b0d7a1ae452a8a510b3a07a40fc94b90aa214943868c1706561154367922290770a7435c8a5514a2452c85a887510fe21a48118801113e20ec1ca82c5298607a46adc2b1220520ee14e861b06a217e432547ff8ed22ab458d832d2a12559c1bd8bb90c361ffc1ce8821103a21e47ff90e10bf2193a3ffc769155a2c6c19695092ace0dec2e38c3517720a7435c861b0ffe314c35e862b0c6a105c6ad919d08a61a0c22a864b182e227c26886d90a4a4cd23ffc769186a2ee42c3883b29f24ff4a4b45c78ed25424ab38bb9155a1ffc629841908ae186c52a8a510c56356c178944f0af618c42e38d610b7e17942f1864d113a42aca819039026a143c0e68e49871a433a6b0c6db0c561af414e86b914aa2944809859d077207a40ff8d61039a3704162832b072e1c3475a828d0d45370620c871b0ffa1fdc30090c5069a540a6b0c6b9102e477c12a95568b8f1da4a8495670ffe0bc4a278c530d7a106422b829d149e294c38d853b050a0a1c2e38d610e0237041cc8395039a3aea6e0c38d1e9a0e6c0e68eca9ac335841cc81cd1db935861c68fa0902f540c40b91bc8b8f15ec35c861b0b7e171c80983b9084e20d442488ab08fa1214367950e9ab71af4556829d0d722ee438d8b1b065a46746b083b920261bfc38085d51c923d1c62c912b1ab535865568b1b065a1af42bf8dc10dd21c042f18d611ea20f349019149804e00a48a44dc196361af47d9859d1b8250640f4922123ea1b4462c519d8c3616fc809859d077207a4213953f25511ffe20c86b90c360f1c3ff8b1b1f1b3e348a5c5bf0b8254823ffc3c70832115c14e86b9149e294c38d853b06f654cc196914b026a024c0e6818301c20b1c242884d0ffd20ee3b48c350d6a15e430d95092ace2c6c294883b0bfe17dc8ce483b878e1da461a95092ace2c6c29486b50c3620ec7c6d341216920ee1bd8f8d0546186c2df85c1084e3eac62c8835106220ec2b586d70c8a201c81187851d9e16e4aad839b040a09dc09a94bea33b0a8c38d90e110262044300841521aa13ec60b84531ec31b4c45544b38ed2542c25985630abe141c2858c350ed22ee430d845714aa2944a84956706e213dc62983c7233a2c6c1bd8f60a33b1ad4933924f01c207a4242919d0b2d3d865dc8c53078e1ad430d84570e362c6c151951d0bf23c6caa18c590dae540432285bf0b7216dc13694191ec1540635a861b2a0242d2aa1c5c1245e550aa8ec6350c36106422b85790d6a0f1c914951d1122212c09a8831090a49dc0708093030112ce3b784b2a95f08649705229878e106430d953089671da45dc8a5514a2542ca8495672ade30d427b8c5309660decab444f786e248a2259c3710c361afc52a8a510d6a0f1c259832b264255cca5785510c6a193c44f8869216a165c2df81e9264e1c32259ca5514a213dc145828d0d4612cc60b95492ad32c6ca6694c2aa931c6c151954889671c8435f86d908ce4d3c29290d50972052ca5b84b50c2251a425955498d6a15e452a8a5108aa552227bc3c70d6a0dc427b9568aae7108c2109469005607dc173524f8d7e) (ReplayFast.packedGroup 6 0x1f9e35886190e52231c3c288c1100e1fec1968be5073a0b1c142828701ca1f9a498c6d115a5222e3b48a7a8fbb03840c144f783ba12cc3b486b10c321ca445d90230696241c5ce87690966077456986bf05761ac430c87291176431446088490e2a115c273881f069e04dc80386c7245e1b4c4c689910fba13dc5d647dd83ba0d3c128824f0bf212cc35886190e52231c3c288c1100e230c43c887b0ed214ec4c78bb31726191426889310e1a16fc2c794c50c9a0efc3ee888a92630cac380839d0b720a1c10294ba920f4384569434b882e077425987691262289c4838379039a1ac430c87291176230c43c88c113ba0de40e690c50c3217e41a69503140627fc8728c2f06961344aa388b302821aa48c782190979277681190c50c321c54a2889351ec20a741ab81352a8e27747fb8c2f289a30a24eec50f29ba06e40dd944d25be3d1408080a11452177c82349078d62186439488bb2046241c2ff841906a20a7454b4907839a1ac430c87291176408c86288c310f2210c41b88c1244617e41278251120e0a748de8135071a551c872952f13ba550ca6e8ff7185d27765fd89dd2a25241e54b89072a05488e81186190e2a0d44a288935053a3d86553944d1545289e49884b303ba1da45138417054e0cf41bc908525c21ac430c8729118622ec460834b126a3d821a5d0c50c321c54a28834d0696540caa18bfa9ec30a9c7b0837123713d8610f8c4c944f24c4129c38d04a524d641b86191ed924c60e684b30d6218640ee87291176408c86288c310861da438a9545026a5524498834d06f20deca288afd162a40e4914850f161e06ec8fa86352a7124c63b481dd09661ac430c87291176408caa490c52a8a230c43c8837144e3d84498893515fa298c09c8137053a0d44127951c9ec31ac430c87291176408caa488c70f0a23043fd88c3106e14ec15190e1049e3db47b0832d25522f941ce82c7050a0a1c07292229ec31ac430c87291176408c8708251049e55248629545118621e441b8a97120f04dc4834a2783ba12cc35886190e5222ec81195330ed2230caab8a2715fa48a45874a2789661da4aab81dd0d62186439488bb20465524461883711820a8c8708a271eda3d82aabd525002a007427b4f618d621c546148c0b08ae3d827b6c3c7084d3b06a3486aa944f0774128824f09661ac43b486190e52230c41b88bb218a408caa281352a92555c2af855b0a960dc40e68879108614eca978a272a4a0f4c7608033078e559a760cec11eda10bc08f8796944f1b64128824f06e2005400e846909ee12d4a0c9561144e559e6149513826e544aab0c3c71ed5555e1b881cd030e024c21655498bfe10648708afcaa8b556ca818afcaa871ac438a9536aa7f1ac438a8b93176654de22a85c6aa6717f43448350aa5f17fc2fc8043007a10ea483c9071216544ea8a82872a2554b63588a6315160a8ca8f5521aab646f4531551f88aa50baa89c4272a2610b2a8ec6192a2a518c21682872a270eec04a87958eee1e52843c2a706e2421c5ce524983d24922a74d2a9073a07a4141826684a70dc47b2855f1ec5077625987692a26077429486190d62141c0a284ff09fa182434a8b2d0c6a1ca4461883710f2515c32583b9078e16fc12953598a52530c2838145039a00949a781bb03720284a80810b0ade01d422541ddaa261da40ee8b5684a7404c5b441dd89661ac430c87292a261da40ee8379039a22ec8629359026a094caa387d1169520ee24788aa8fa314748ad425389661ac430c87291176431446087fb118621e441b84572a261da438a8ac126b218d420d87d129d215e4536860105360cb4954808703b2094c16387c5107553a6a748b2caa2751c40ee550f8db61afc19e870c9e2b3c8478a550b806a00dc0c1550189b61344085547186f243f20eec76928e20774259850f0c3254042948b56aa031ac439488bb218a40e4596547183ba154c2a5836b1ef131260a284fe83bb1da46248b2d28e21da40ee8c4916ae257c4ae84b30d62186439488c310f6141ca5c82b1220607a40fc924916d151c63b48c4928e22cb245fc5c1117d53a631a864b28ae16fc1e380eb16d151c63b481dd18922d5c25986b10c321ca446088c3106e1c54283814509fa114c3e88edd878e515a624cedd189207743b48b9c9893534c624530982ae0e0a843c33d249e46e40f49249185131260ee84b30d62186439488c70f0a23043fd88c3106e21ec3b4836b1dba2bf46248a97065a4aa41ce81e9050651c413192dd210e024c61483c7086131264ff8a0306d61afc154905b09ee491461490b50b8249242df8c2f03d21b5c32285b905ce3124136951a83bb1da49848b2d0ed24c2425986b10c321ca445d90c503ba4d6409a90390a3a2d2c0e6838d2a894d66a818b2ca613534c0ee479d87f221620eec76903ba2cb498481dd09661ac430c8729118e1e143b4839d0f3a0cb4569530983ba12cc35886190e521da41418b2d1176230435887150f3a115c86287fb06d654ac56992a9053607a4917826504c62ecc3158099175a15e43f586d3172613449ac90bd26120adca748e4ca6b304d48ce479d86d6050c1b082a914f5077625986b10c321ca44638785118621e441b87690a7607741ce83a11ea204740e387cd104a193ca3186530c620f1c1e082370b99077635886190e52))) (q (ReplayFast.packedGroup 6 0xdbca6c537982ae14cc9bc52a18e2a1a6445588cd11824a82ad8c44d207955be38c8745119e55bc46655af853a0b2a96cc37525b156b6455886109c156ae04e8280ab53174c33755a78c46404aad2c62704cd568e10c8320ab431aa415984210a05567e460884909014a8695087288297052c2118502ab3b189c13445af8c6e16baacdc29d2a85566607982e4ab2f0f4c20955958dce119c08485330971564e05593e885670ac41595591828a4172ac7c37d1ff95116a22860f2a65563699d83d5080e19c2ac5c50925b556263079584a0bb14cc82e41fb8b4207ea16ac2d50d55561e27d816b0a05561623385310a05560e07b84b886d346dc3a4435d86d20d72a44c63d291142968529038917f18ac45f5009871a4022a44c5d32912404aac0c38d294d55fe4329038aafb397c7eb84791f6955ee2269574aaf3115c2fe557782ae42f2abac52122b555be45590ab247917f638b85fcaadb4abca54552f8e363ffca97520d8a3e47f244cc51f241a22626e3c6e51b8d4c8e99188baaad70e347f152b1889a43fa346c811256117f62fe868d115643b4958c8cf269517f62fe92b0aad3535c46655678c82184aab0cf831ee211e472854a38c82528aaabc405096d553625c84b708d20fa2aa4cedf1eba0e6c79c554581524fd2a9fc57b08365532a9ec5351fc154e629b875aaa6714c48644dcd8dc20e446e6535387164d4aa97d5330d3154b622a902eaa43101c1ea551f8c422e7aa86c6352a193586063810f1ac146be8d780faaa3b0e44842551386de0d72a85c2a701e60cec17454e18c8616daa5dc62d0df6184aa58c40907a9225e44b9456a95f21e4437521b8c8e0e4c90d54258a26217481c45a1807600e42d041fb83f65092a4ec38b20b550be0e08180a6b30e2c87e534f8a26456a981c6df0a6e4926323924787261d7a914c89f0c9d472e22b91ca83bb1dcc0ee5223878e302a8b4c5070a5213f434e86a9039a542c1c6937d2ada0c82881c21904f5434e0f08266a15304a407a5087829a49126d1c38d1eb524c63738da2917f0804981953d248d222e39581539002231a0a3c69b055e0e141c1815322d2051a3f3c1c70082434a259c0b1046a50b20eec8bf0fce07741bc888a83bb07743b484b30fce24c45b988bf15561ac439588c11176408c8438b19053a46f409a8507269e3054829954318ad421e1bd955b144e04d4283934f182922fe25981dd0ed224c445f87e6a05f1c541bd82a30da640ba45fcb730d622edc39588c31176408c8438b1910f6188435888bea10f1afc3908a49149a556c1bd8135144e305436c852508ce140c129c2531ec318443554a2785461ac4a8f49318fce1da40ee893093bb0e14a6a493587fa2162498ca49149a0daca4e47e783ba1da45db84b30ed2077461986b10a76188439488bb218a40e4a8181350fce2aac4ee8b73039a24c458c837b1269277625981dd0ed230cc35886210e5222ec8629503026a27741bc90fa93bb12cc0ee87690fce2aac61986b10c421ca445d90c52a0604d429d8383126b1ac4310872911764314a8188c70f0a23043fd88c3106e106422b871516322f9414d832d255248bc1ce82c703d2315c05880e529de071c62887cb078e446c9e7842e92630e34aa394e0917f0a9c19e83712372493c9248c508fcf07743b484b30d6230cc3108729118620dc20c95571eda314227bc3c1084d0d2e1c690e484a70aac85441dd89661ac430c81dd0e5222ec81188c111861da438a82530a52141c0a284ff09fa417420a84530696222c1bc953309ee0e34a90834f11561f9c5c986d315a51f9e35886190e52230428381450a52417438a88c31176408c27f841509ee54841a7953309fa114c45588bf049e0734a8588370a7654b47b687e7162a24dc58794c303f253ba45fc6d12a862bc2445c1450a0e14a427e86a9039a542ca7181b9298641a40c1818504be440c9ac44f7aa66222a1a5c507028a14a40e6950b06960de4a7194c3295e4d621a5c7150c32408c28381450a5213fc20a860f039a542c82e872121d654cc445834b13222e4c1b894fb29622eb445f8bb28697141c0a2852909fe105427e86a908a6183c0e6950b20ba1c8449a834b067a0e3495394e32ad90d2e358837129f63a645878c0b069e50ba129c25308361da41a58b9c84a70774129834b09661ac430c8729117643143b484f7069a53945ce44f783ba094c1bc84f7039a12cc35886190e5222ec81190c511861da438a945113ba24c409a9547144e3fdc617944d0c6a30a42bc8600944f143ca6e81b903764b7c7a294a1020202842ef8015208d24c61ab868b053a24c24eec2a7067a4b8484289071fee087ca6e4907843e30ba129c34b09661ac430c81dd0e5222ec811876904a617fc1a8829d14f612cc30c86b10e52230c129876909ee21ec20d908684a713dc1a581cd09661ac430c81dd0e52230446188790ed2241c2fc825313ba04d41a7838d2a8e4394a9f49dd8d621ca445d9023218a479c8de868b1263139c54b49078c321ca445d90232a66230c38a888b8c6a180227bc34b03ba1da427b837b15a513de1a584b30d6218640ee87291176408c3b484f70bfe241a27bc1dd09661ac430c87291176408c1a58769120e093c27b9521069e2e7422b888b0966077435890070ed2186439488bb2046548429d893115a6) (q (ReplayFast.packedGroup 6 0x430a9b2c45726c959ae39888bd20293ebe2e08faeacd317fc21356678b821d92affd5ff0ec959962e09616acc714bc924566188ae144c9b2565f8d2a54e2b27d64f0ebd55b6366956cacbb54f429a94e6acb754f429a964f828a539ab26c6190e61588ea81906f217100060e280e70f521ebc3df90d1000204f299ec63f26794f7e1be908b210649629cac63b0a421d128eec41b2c9947462978844a01f1af480751138bc219d2878c41723c5403e31f86d5166d3ede9ca85ce9b9b1aec8ee4b6fa0724d1493d4b6388060faa5adc6d90e192d4684792650e92219434195e2968b21b443590ab1fde578c3418748966f188c2f094112302474433690f10e112c9e3578729117a150a2b6c627222513f620793de88d72cdc5938dcd16b615b42358b450ede13f45a884192c9e588c5b183c716de15b46e68b5b0ede1aec2358b450daa403c28e8fb6ac4715b46e68b5b0ede588ab27cdcd16b611ac5a2852f16df2dbcb26c63b23b1592631991d889fb37345ad84fd0ad958e629a945e9b9b2c9c2358b451b9a2d448d190c510d658e26e6c46b168a373429a8b6f2136234c3c19639966e50e628b90149b9b11ac5a285170a7615b459b84c30a7e21ac7f7909b16de1d84a2f84471fa52db681696269577146420fc6cb1129107620e841f2c7115b65b68b370d6215b445d919b164d15b655d856d16dd2dae30c853f117a1ca255dcb6d0daa50e45b587671b9a517c55d86150c3a2d8c2f080eb22e150e630c8abb281b0e4c7d0c6d51f412aee2358b450a1e14d45a8845d2c9a4d92422c391281915b67f7846b21362d12235c84516c611ac5ad86d909a215b4a1c89518ee646024a7c6250e7121162b6846b16b62db430e930316de42bcb27456d8d7621142358b5b23ba1854312856c908b11ac3b78b5a88d759249818b6f0a3611ac260884516a22c9c20b95e110de21ac4218fef086e1d141eb86cd20ee2aea422c46b09822cdca128b2688d72cdc36c930316de146cb24894f12a22114354846908ce11ac5a8934f10ca4314469886b21821d141bc86cd1576042419482190056028c0a081b5038257da422c6d9108a596c5a84845a6062dbc28d96490a66565425a8b2715760f5c20b86cd086e21143a2565b966e1b649818b6f0a36592420d934f10c6219442188d30e8a1b3455d81092bae12eab2cc29b0d721a62b2bc6cd2cab145485251b7a36e430ab29d0c31a9e2332a1ccb6b16da1864a1c51d38d9a4d322b6d4390a5a142c36c876f0d7613448e9856d0e0e1c2c20791c8a87350e45b656519fde5342a1cc4d1287259363588b36a8734c0c5b78b6b2c9a2aecb24837f2871593eaec8b50ac9b56548578b50ac9719f43945649a60618ec5b756478daa1d7a407c225101d4bd63db87e525e95916a1880f4ac873ccc72384791e4d3d3e1cc8f4eac831d941e3933eac7f15ec910563d88f2109a8e6c719234611748e6563b81ea0602b1cc77b0f8a04eaa83c1432a0d58de4608728ac6b18d4974563388ba147487f5631a98a340c8b0562f87f2518ab16c51d22f558ae063878eabbf0a3cab3c3712649554e22e902ea4a33ffc3c0925121c154fe38c953e8e471c8cab3536d8a2a4db2a9cc5072aa5548e36595dea47f1c8491f527b8d6a49ea2d7c6c90b5d52ee36f9538a16b1c74a5d47658d6a42d2282c6192a450b863b2850483c7078c1705629822e1e3aadfc61f1db9141629385052c521ce4adf868f0c1e4cf2b14c5270c06182499e869d09f513f628581450a5213f2b13c40d089158963169492a47b115c91e87290bde17c445588611fed538636e94e0ac3701d4b0d4f5181623d42b11c50b23a5588622b845517f518a631485a0ac3f230cb0ec83728ad225e20b8896ac3701b4225561990da14fab0bc6310c95585604192b8ac270ee42df91aca50b043c9425611828a06da2ecc62729464654147912f0cde19cc2ec92dca50b031c942560f8a5e469ab06c61b2a2947968f2872aac17094495c5609851e09f239fc50b0e7d581e5e6851517ad58162849590ac07310c28a8c30ac03201c34655ff9a061ca2a39c28f28e557f60d9827ca797067c9e5510f8c4e190488755fb8c36193aafcc6330c9557de28d85428617010401f830aa65303ac9949324a97f1884a5f55f58a364302af9d1b70e994ac68d48521256157c602395ef808a06daaf6c62d24a9404680893e8abd70ff43c655e98c76422aaf3c641051e09eaaf2c64104f9578e28a9132abc3146c29f51a98c7614843a644fd89fa13fc34a91a8abbf18ec291874caadb0a8c1c0956cabbb1824307866eabb71b8c32285b88bb309146c345b78bb21b8c31e83e30b6d55562bc83c72aa957662839590abaf0f5c21b55898282028c0dd42a58afa0a943f555338242042a362d5892a6507ee36281faabab4abc89855d388ae4a8291fc581247d56feadf8738aba318f437185d30b6d571e00c95c6ab9f103c6db55cd901a0d42ad4c63d2b514a8695085ef0bea44c2ae5c17b04c5572630c8728ab8f017c07a55c5848e4162ae1c047008a06d2940d28111815706809941923dd48fe233923eab7f1a5427d55bd88ae11545f855bb882e47de32591f7086d48f646088bb1156431491e55b9a336420c84d55b79ffe1e049288350ab53188cad455b5881e1122ad9c63328714e8e9d18358a9b3) (ReplayFast.packedGroup 6 0x58d2b7dc6170c62193444f889d11061e048b09349182d435e81390d6a4631a6c353819b24615be68ab8cfeadef144461456ed82f2463227dc69b0c221a9434984fa9b931a6c30886a50d261bec27dc7090e1a5bb43ba855b0aa213ecb7b96e31b915bde0ee96f5978a14745e856f3835a4632b76c69b0d265bae384870d09a21dd2b73c08f2dc158de34d86a704e209bc19055ff81a24632a2dd16b19e14e2e305838d2716065413f45c5949217145b98a4d1497182c30886a70c0a516a2e2c69b0d4e1a4c2e28a4b27aa4e5eb73870b06420c942088197272d292e37d8a4aa7ab1a6c349870894971dd4523c1dd17d917162e2833d1555171619586fb18b60aec2e2936b149a29242c28583013200ac6b981690afe314414e86b70d4a1a9c52382c701c24f52523c57f18a218743fd96368b8b5bac19e88eb0df615fc628858118ae57fc2e185c515560a7412c832b148e292c62d96ed2dde5bc668b858d1b1d5bbe2bf858307a55bb630e85bf0d6e05dc0b587292d8623043fd8d4b286a5254b729184a86b33d463b8ce1015a045ca1a55ff955615fc62886b70df6316c30e8bb72bfe2fb2b75d6eb11d6293452486a50d4e18142c2858304ce059c04c817927aa00aab75c33d0c0a367c13256e98e161044880506781b2419ab73c69b0afe1604349823f0e1610442f556e58eea5b8e0ee9384adc3182c109827cadbf07743ba56dd881a113a939c4d124e5460e320918290bf103442f56db8c3242ba2d7d0d9214616bab6cc6c925615b5e364968cadab3ce47d183991dbd261635a87650e522612b67cecb0e6e3afab61d2810e51402e16d8346929f0acc805476b8bce17a403c42e18ed65b3c4a696c300ba018c26886bb0ede251c4a78fd30a4614744af82e11295253e2258559129d5b461ed8fc28ed7256cb68895f0ed624f4b61805d00c6112cb6b96d51fa55b5e858894b2d9e2534b618045008e15a4b0856d192b61dacb67894d00ba018cb68844b0ed25b5602580452da7389c21a8fbcada31dacb67894d2d860174031844b0ed23f4a3b5d6cf129a5b0cb69895f0ed65b42b69c93d2da65b0cb67894d2daa148c2688946adab1dcc7e956d3808a5b0cb67894d008e15942b396d112be42c4b08894aada30e4c3ae56cfad861304b69895f2da2252c28996cf0a7d5b4e29d805f00c61374b6184c12da6252c28a96cf2bc15b4eb61946d8096011c233946cada314ecb61805d0096018cb62945f08d6113c36f89470a2e0f6c7dd46df8dbe119c86356cf8836012c023886d10d642ac7f790ff111a22dc229894712be1b7c25f56cd8a265b24b0c56cba1b211aab64d0ab0f0244cc33e919aad8f018c02f84dcad875b0c4a6850f00be018c26084dd128614fc43690ab269e14cc4a556c58c861b7493756c38a5e14b4294895f128e47744a5549f8c8a087ca4f90b4a84f175ca3c40058806509c002564f8d9a0dfc8a150c7808e012c25f475bac9e1d6c28790c7070e5b0a863d64f02ae143cb62937d26f6146c8638a0aad8b0e1cb27c75b16e6593c28d8b5cac9f1d6c5b985232bb22d1a3adc3930eb5539e0a2909c8eb7143c3ad86d52c9d1d6e28793530e861a74233875b168e2ce428b81dd16b94d4e0ab93530d3e1aa4a7356c396e62934524937a9d1312342498e88ad830e647b45437809650dab5fc62d0e815af628d8fd2aaab1ad4aaa56bb8a76145c2238fc8ab570814ad54d5f8c8a087c6af81a10501393e7b78e4f08f23e02a40c29b0d720cb4a4056b9826a5562b5bc401089553661c394d8ad6b106cb19916308811f7604987dca47f5a4c91f909d08465682b59d0bb214616b2b58cfed08915abe3fd868cad5b10041f556ab853a1accae655858b7e4d2283fc6cf20fd3b0635f87210c22108c7604f618e423d8428142538d7e1c8423385310dbe094cac251ff88aa1b2c2fe504b8d921d320fdc46d08de18240fd480da002548a344c45723fd1a1e0849564869f117438d85c7069e54fa340c80d06ad19ee343867b0d021a2480344318176412a214c4310be210a2b54c0932d4f18848a556a5a172340c93d52ad8d5e52a2836d06d2d4a19fc95656a5a11619e4836537187024dc29a5c8d3102a0a8c366934aa417187c90556a38c4a4952b50c86511a6219c8769686a93f16f42dc83b1293d0ad615a8362a0ff18e483f569f8d924802a43c41b290d0236046802aa51b187494655518e425542b4ec68b0d0619f4aeac37d29234abcaea94910e515a6e35f8039006e0baa82fd13720bd07ee21181faa19b1dac86648978af2225a593c61d164d539ea73875ead331a2c274400181920002a4cc62729315a5e30e9364ad1f5a3c3b256958cda19bc060844889a714b434a868f09a6040c25c5693ab2a41dc20188b8ad230df4898568f9a0642e2b46d34f2d1711349ca568986fe2202b43c37d253d5a1684190c2a513130c9445683883255d48cc8862ad030dfc85d846aa4cb3fdc4329264a53f430c3a485f9253d59fe29a9248acfb45844618837078e518a99ec76b2679225e1e3861f112d59ee3b5852f219959e6366874cace71154b39567788ae0f1c2425287818e043c94356758a424302b39c4c308f94cfe1e3933f24f5531e1be94c6ace3185c1e3961fac3e42e2b37c617078e10646d9cdb3207158f6b1e847ca41b1b2c906566d8c66))))) (q (q (q (ReplayFast.packedGroup 6 0x25c2c2824b044202e40a345c5881e4eca0a3c60b04f616cc6d740b98e021c142c080970b0a092c110869b0c161a943538693028e179c2e2866904fa06cc0d681a722ea02e22e2c7011b5d051e3808581012e1a6c2bf91c923aa36ba05ccf6120be372a04bc6fb228a295480280970b8a182c30281470e020c8405c938e828f451404b8341067e40140a385c50c1615fc3029157197635dc12c86710cde51bc3818d9321ae36e28abd005028e4e2a8a2d005028e455c8a2938b82f6370a8abd38b200a025c2e2857f0b060cfc1a0946f27220964a119156a723182c30286710e0219ca9c5d0050126025c0a385c50c1615fc30291451976364c8ab82590cde1c0c6dc847917c648c630e9161118620dc7f58b84a2af051c6bb5145812e17142f38701051e025c80280350b8a182c3028673017644bc8b750d788f22fba802c5c5012e23ac86b432186824c5204bc3212de6516c04b817f222d025e04b96f31dbb18141334d3f8d4a1a9c30285850b06099c0bc809902ce4a42190c5c5051e4e2a11cc0bf2629025e34d869304721c349d0809706e21a4ca8540978b8a1a6c34982390e161c3433385e7274200e49e486a706e20ba40788096847308e401c93c90b8a182c30283210ce24aac12a9230864300e49e4869b0c16181434985e70bd21bfc9cd867300f245cc95a42398b8a22a411c832091531a6c349870d0cca1c2a190c5c5028e22a434d869306421c243359156915333fc190c6690cca32920a3c5c50d36160434985bf1152051c386870909821dcc76e900528b234fc8a28c4122c223143c18544847300e420693c90d361a9c05f812f00f208e49cb8320a28b171434985bf0d361c3469f803927925bf4206869b0d4e15fc8318321064a4e640cb93909a7f1a6c2df86930b8a1c24335857f0b0a34fc10190630d361a9c1928321038200e49e4945b04be5b9c8a24d3f8d3616fc34985c50e1219ac353970906e20ba268fcd57073634fc2d48d1e9aaf34842d48d56adcf1a6c3538325279216142c196e701b200aab84c1c105c6516aa2cc5c50d361a4c2df81470e124014335938b0b8a1a6c34985bf028e1c24802866b1dba1c34a4a9135275a0e6c683cd070b1a34f29ccc5810b06129c1f551839a0a163469350058c1618142df90050b893b762e2869b0d2616fc0a3870d0c16181476e840d200b0a3c3384edd828e15fc2e2869b0d2616fc386860b0c0a3b7433892b5024e0a5414b8ff49dbb22a40a3857f0b8a1a6c34985bf0e121dcc61d870d098219ac80291831dba15128c1c50f0c221a940e0916b222e561c2865005898214fc2bf8edd90da1e0492c8be2812f427c3028269012e40120a3c5bf0c0a171430596f311d622a49cc867122c251640a3803504cd051eb7981470c1644ba0a3c1470b7e18142e2860b2de619bc3b9833d273219c419588a922de02dcb8491831db95c2646188372de623ac9cc97091151051e9cc88a922c2230c41b85c50c1618142df96f30ce2101c3378773067a23ac45493990656051c76e9709970a18743028feb0126099a76ec8c3106e1874b848edd174d5c2645d90c511821fec30886a50b025c1c53d8b2d17660a749a795431a962e745c98d6b0a66561ab83c8c3106e56fa9ccc5bf0c0a171430596f30cde19c4454869b0afe28a4516833d0ee61c0c61d8be324b222ec46290c50f064e648b78401269e50e46148c0b2e0b14cc9ad5459880e0f3a8a6d14d22c144fea2c8360915316fc2e2869b0c1618143498a5514a244fc336866f22da1c240aa80c1115144fe2e28a5114aa44fc55696fd86e248c2b70c17d222d4ad634d86a7064609b495a53ada75a33a2918c33d051e1a9c34982e928b648c4990815982da05648c6513f8b7e181415d913f2dc2367c13296f3851e1712b70c5c50d261a6c38696e10cd635bab70ca5114aa171430586050ce21034a2d812f246202fcb708078a72f065c192513f8afe0aec2e287730d2616fc34d86a70b0a44fc38693970406418c03b8073064a042426e53978b8a435c12c938582fe5bf28a2c1052de544fe2bf8c530b8a160c8a2817f17720f4c89f8beea28b0aec6cf90d78c0a451240bc57f0b02205a6e4c5850b06435a40bcaa30b822a9a2e2c57f0b02205c2e28d39a3921c049cb45c5902e0cf46e485c50d361a4cb828d390e0e1dbc0ee86170b024e145f78a8717d24b94318935c9a731c0c69c8dceae0b1a6c35386a10afe16043498c4d17c607748c284d909a2464c60583db1b415c0e14e82c49b933724b7dc6fb0ee9372640b857f0b0237248e49397881e36ba6e4c8171b9e46142e285810afe34e4626833d154628b451488eb1a36130437d8c5325ca1acc46088491b9245bc26a8c0b270a1154aa182bf090137269cc8dae9a7323ac68d858d292a365240bc69b0d4e1a4c6e49397102e5bec69c855f1a82158c2af8cf90736356269cc7752df61cdc69c57018d361a9435386a10d26065c0c891909a73205c69c8d51072a0e346b456fb8df65beab7fc07100de17aab7dc7752c6a1dd42bf8dc9102e07745f185bf0c0a5bec43494c503d2099413396fd82e6445ab7dc8c122c158d60ee8bee902f16042bf8dc90b7e171434d869305064404207840508221c2c37d87751b4e1a942bf85810a9640a4b1a8c4d18a618d46058619102d58d6b7d8c590d5e) (q (ReplayFast.packedGroup 6 0x20643c482870ba1205e2df8001012e1a6c305857f0c0a16042c18693154e2a8c40b8aab0e1a19c420683d1207e09f413d83e90336347c05c4c5dad362422485c39b016208d40e0800118ba32ac6aa83fb195e242c40b92fc995f000404b86a70d26054c1754cab8d3616fc3498c5fa92a1c3262ec0012dc1222e0008111022e332465780d1034606b401b96ec82a7182c89786a50d4e16042c28583207e0b8c13e827b014606b40d3929081a71bec1f5815301a60dac5ba40d398be1a6c06980010d26054c386829b065a354c445916111821fec6a594951aa9222e2bf888a904b00049ea40d38b7e317a047c0370b0a160c04780d300551fce305827b110e36120a9c2bb07d6054c62e43d18afe18142c1826702fe0f44b78415380020cb46b28001065a34dc2df86fb19561a6c34987750e1a192419686fb053600042bf94951aaa32dc35c8153261e314a0a9c3fb046a0cb414d9251103a0e7c05882890fe620940a985d0996f2fbc5f18153a2c2054c6a54cab8002317c0e68ca519531dccb714c5f85760fac62ec32d0c1644bc00080970c0a354c6b193a1110e099c13e8035035a34fa626c1ad01bd222e1c38b68910f16042c2866d847e08821f5cd690cda221c66580011aa20fac0d18197035a337ca2d8cf11926020c13680a91a46027c3d287d911164aac0f78d0a91171a9c349969b05ce0ba412b95fe910f00046a880970c0a16042c282fd1a464154110466d80020cb46a843eb808e01241f544c78c62193223dccc519b216a466743eb99960bf4691420780ea01dc1a340ed81da366205cc0b919ed03b66d585a91a5502e667585a919fd0006b7780008023511c8b040018022000416c8d9e8003004407680b90656025c305857f0c0a0004587820701c20b6c2e78aa3048e0a6c337876d18a61acc44582c6840f19b4381866d012e15fc0008b0f0b023134515805b017244ec9e28011040e03b43248be303ba30ec2e18887098e317c65b847b08ea36d439b8c5324b217444608889245e1f5c14d83ea898f11e42638cb9253607140bb8ca6910f170c6598d8d0236363c94d81c502ee33d22e1c3fb07fa36321f5c3eb19524fcc696847919550fae68793f31a4d00063368207012e016c8c1801107d6173c00081f30b520fdc07686490b85173e094900a8b87160404b805b230602e489d8be90e06173c68a88871a1e1f840eb820a87d7170c103809700b6460c1f581f30b52160405c860501da182c123866f17d20fdc020913b278a00443818d1519665bc40bf816b02ee50d22e1c207002211de0be96f087d7182c30280b901da091c3378077040e025c02d9183002216042c1870300020fac16d9069274d016e2c085852705000607680110cda1c0c9de82070c921604020822b00022fa468a81dd1966363462083fd02365bc42e7881902ee016c0e293ac800303b433687730cda025c05c80ed00221c0c1038ce70b8608ac195860b0c0a11dc26f96f102d605dc9d685c500ea01dc20083470ce20aec1b3828300022d845838c4706f64532000d3d7277a338c0008cb48b8b16042c183e888ef1434b7842a587d236220f9cd890b1a3442008c0b90d361a4c0088707040e17149dd8cbb01da1db400882070c92025c2bf85811ad60fec62e8d0b1ae208c42c6847308ee31345878c530ba21cac3688889118222ec3eb922f054a0a6c0f94d158b1a32a668a8479195132ee2bf8be327b235aa2e2c0ed051e18140768269012600443b68cbb1a6600442e24d33a4622fba65dc57f0b8a2f8a336c01101724612008c7030262081c07680b9012e1a6c30586050b0216142c1866d0cde475412380c10442502c0089147005650dc51f8d330b523682103c0b91b9e1c0c04b8cbb040e01d41a3837122ad32ee05c8cbb1aed36e60be8dc2997702e40768db91b261814123824304ce02e486b81791975435e05c823d1a6201041238d4704460fe401986490c16046c97e95e704fa02c40cd8cfe840f02e46c98db907f200cc0768649012e16042c282211a62010486b917322ae081c1a3900b05760b6465d8d19023611e440789bd014a01e2103c04107f200cc05c832b012e15fc2c0810d025a04a40928cff1976336423c8be317d22b8c5f782070602461c8a651738c160114b0450d78172373c673c76d01db339c37d8d9f05760b7405c90d71b2632ec6e787750e0614ec6dc83f9023611e4a1f80eca1af339c37d8d9f05b25b946bc4ce7a1ae339cb7196fa99cf339c8abc0b91aed339e86b80b922ae1cdc0b5817d0eea1c0c29d96e31b2636e467393b11975455e86b80b90df61dd4b718dc2a28b4e746534d1b9b9e36542c68d1aa27f4eb467f50d78172025c34d860b0afe18142c085831b9e365468d858d145231348c28daf026247547f6904f1a6616a41f48da0a0b3181413545c59ae235ac23c8cb0817302e42e24cdda7623372802c6a7227d34e61bd895c81730a3c05c429383560d8205cc7010172182c3028673088a44bc98a85830bce1c0405c860b0d4a092c3028673088a44bc82c8581012e1614110827b04fa1a6c353869300ce45cc0d380a3252102e63808581012e161412582210d36181434980b9142628542e282930ed60d148b993a1051e34fc13242938c161814149827d016e19ca2e2c5810afe34e20a3c57f0b02171205cc7010b02) (ReplayFast.packedGroup 6 0x34f2407ccf5022e338401780b10f1a1e94407802f19ea045c058878d0f9a00d407086a50d4e16142c18045011600ac06f81af1b22071c29e8d950e063632407d3e9192915160af8d8e898f032426344fb82d6363a104c7b5041213ec02d42099b16082466680c70a8a1ed42068401101e3632006d3070b5200341ee4545841233343da80c70d361a9c35085810d2615146c693a72326203e9fd8d888a8b082466687b50262228c24485451b22202e2a784dc87a30fc434d86a70d4216043498d8d07ea4e9c1e84209901635f44078d3d041231dc40c93da8413203c69e8247024a082407086a704ae096482248198f46205e053941a901f202c6be860b050606b413e480b86f2182c13d83790d36182c40580010ebe06bc140480b9b2a091c1bc81250412349c3f185810e02364c1a3822b1b161fcc82d8d890b52083c1c0846a8fe716042c194528413349c3f9822b0412364a3f9c2f10fc623aca1d8d0e8a8b12242c085830922125c6c68b631b1113ee18b82f127c2333219bc041007e349c18b8ccc84131c046ca4097866e082408e811319ea333402380d1032a025a104c5450fe613ec11480411016095c63b802d0f121dfc88d87e10412002404a480b8082343c9e281d723891fce27d8337006e08a4020861105fa0bdc6668d7d008e034484f888b035a068c0488cf5192a338412b811d0fe64fa49e2922a89f715fc2c083f11b2a13ec1f88d932786170c060866b28011fce05493da866f0cac174833705fa33346598d0f058204649de80410a8a3654407857f0b020fc43f984fb1b251fce1f885c307ee4e646c442e98d4e1a4c12a82e925550cde65981190452343c0eb82c104121f8440583368a8b08a42a28d0f03ae205c69e88190fe633d43f0888b04111fce40c8cf5104a325405387f291170bf417b8ccd032e35f2412c81919ea202c2a28d0f00a608a41388d7d05ee0cdc6b582c102de32ca40cc39701524f6c6be45458a8a34f440bc0b1015e33d43f9cc770fbf05cc6b5454584aa35aa27dc2490cce17aa263c11701cd11de1cd8d3c87a3464c6c441f584520bf41044159815202c464740d3a7c6354204bc03702b1000606983790c16536c06981f5098e34e41bc83d10002025c305858106f629b41968d5108ee09ec13f8d37207e0e6469f819519dd131e06983790d4e41c21e8c0d306f2025c305858107a240fc13d905b03ea034c1bd84778afe2da437d8b750d5e18742c0846b05060a3c5b985c10c62425a1e8c0010d4e1a4c175969b01a60de404b860b08ee01241f583d104fd11de00086a70d260bacb4d80d306f2182c140804507a303c49da41f588ee1bec1e8828f03e911de04b86fb07a211dc333877503ba2b8a23bc09708ed0f4604b8581162a15fc58780d300020f4426384fb0b822c642a2876d1635151626380970afe2c3c00080d309f60f4434d869322c223143c1870d1952130458387df1a6e0e5c2a247df812e000406984c709f60f446548b070d361a4c38684c10afe2c3c8b088c50f060e642a244fb9ac60e546a344c781a60de404b860b110e09ea1e8c00101a60de404b869b0c161a4c13d88870e11034e04b80d307a211de349857f161e000434d870b292a365456983c715c50f4604b858101a62c542bf8b0f07a216fc37d8b1b0c3a4584461887908ee0a0c33384c7163111de30280970afe034c58786fb16360f442df847722c2230c43d94c503d2099c000938488ef0f4404b80d30fbe16fc04b8581162a15fc58786af2c6207a411c82830cce2c6431892e887a3025c2c080d3162a15fc58784fb0b822c643b9876d160e0f4404b80d3163615fc587861d0d5e1ca446287830d3600043498581162a1c3426085c116321514147916a87a3025c0698581162a15fc58784fb0b822c643b68b1b0ee62c1c34d80010d261c34260858322c223143c1854507a240fc12a8d1f08060fa21e8c09701a611dc5318581162a15fc58784fb0b822c6434d80010d261c343b68b1b0fe619ac20683d08fe7025c0698581162a15fc58785c116321a6c00086930e1a13048b088c11092230c43d860b0c0a19c4141914d15a62c44571447781a613ec34d80010d261c34a4a80010d4e1a4c17580970afe11dc58744fb812e034c27d87df8df62c6a27dc09701a615fc5878d7722c2230c43d94c503d236e404b857f161e000435386932712347453142398c0a0992077c60b0c0a08e433940d381a603bc14780010d3615fc2c086932dd21c221f5c5810b0a08ec11043319496012430583872216292a077c33103ba034c14186fb0afe0fac5438bef01de2f8a1f5c37107d50cc606986fb02a70a3c3ba40ef865a4532069c6fb07d6000404b860b0d4a1a9c2c28583225e034c62e81530fe60cc413e80a1034e066c05181ad03663294b7c802b01be13ec0ee87750dfe19943b593b701de2a8227dc0f1150d0cc604b80010b0240fc44396f9032e34fa0fac00109f5054e1f586fb01a6025c353800118ba205c0a98caf0fbe07d4305912f0662354c445816f19dd1f7e2df80010d361a4c62f93c483eb1a9c0008c5d102e32bc04b81530b7e209434d857f0d2607d44858d37046e1c34a4a8d071a7a0fecb728a2b0c921dcc94d81c5187507d62df80010d361a4c386949502de16fc2bf8ead227e33b46748cf514560fec0fa87df0fae))) (q (ReplayFast.packedGroup 6 0x4fc06e8cc10ac2335209fccfb0ac236d206ec53b015e029c007805300ae025c2bf858101ba32246768cf7028e09bc1d3849301720f745c68c0710520f1c42984c881bb15ac2b08dc480f7003c03d408f801e0a9403dc1cd19f1013620093a6802731fc0078c6902ee31ca007c057012e02b4054815900264f04630814704de320c63687f318f20e9c2d4800f18ca023c63380cd009a01ec1ee9301275501ee3f98c790912125c2498c8118fa153c2069318809b004c056800f18ca015c9e080a918c205641378c6d028e320c3f98c790b52013404b83a7008a029435385810d26318c03d849318fa103488482e918e20bac95a8c6b05820bf452e408f812e1fcc63c83a7011e06a46318c81092e01ee41388a2801f02b400981592782051c64180a918c209bc63687f318f216a4026804520ce003a026c0970afe160401c8a190b1a31aa007c00f006e151400980ad0152028c630400f815a004c6338159015231841378c6d2782051c64187f318f216a402280970d36182c353857f0b0250bc12a8c6b0b1a003c50c8271213e31d41b1846b035e04143af8c951611003e00980ad02b202a4630826f18da31ac0eb80972782051c6418c6301921fcc63c85a9074e013402b803300f6003c3bd882f0f8a06bc1ee813d0a3a3202009c01302b209646b7401382b2095c05480970d361a4c0a380131942322c2c687f3027e082c02483eb04da0bc406e8b630e19037664d8c970382025c64380dd190a236c0da420b8152004c3f98c97012e05640a38ca104ae322c2c6805700aa32342d485cd11121f5ca3e413f8152004c3f98c97012e05640a38ca10afe095c645858d006a02942c0840d027e321c0458c8d0b52286c88492b519220bf4584413f881a025c05480130fe6325c1d38159028e328412b8c8b0b1a00d402b80a50d36011c0938079047632342d4813f1b6e112c9f390cd105a327c000852307b904fe02b80550fea1732045c04907d6442495a40138026011401a808b027e427a0f9c097077207cc2d491828027011401a808b213e0564137814704ae013434d86a70b02004c13888ad0f761fcc10581af184649246828d111a1a00042d48cae8417031404b86110d4a1a9c2c08cbf01be330c6628ccf08f605ec0eb83a7260e11ac280820b0fc5308e3dd808b02b2011401a909f035e041c152869b2492000435386930d4a3d8404b858d04de15fc2c082591aea348c6b685210b52308a3ddc159028e09646bb420b812e00cc2bf858103ae16343bc81391845051e2078c5c802705640458045006a427c35286a701ee037c1388147018a0564137804500a602949d580f909120a94009830105fa35fc6a993fb048e04a442f8d82802703146928d2905f24fec6908d2d048e004a0a3c15904e205e4022826f04ae01543dd87e9198e348c12b803500aa029418082fd1a1a354c0eb8247028e04a410580791b0a10042d48d7e998f1fa4691943b1a1531be8e180f882b302c435286a702b231bc022808b006a427c66380f71a8a05a40bd80de998f331c6a2817f278e06b469d4cd381924182666c3f721a132de65b8b6327511e3e064878e999315fc2c088a90bd51516023854498df02c40568c6e9977047c0888cd2996f010c0208d28996739249f440d384e2034a657c37d08d532ae180827119e532a617193a0992b0e040004c778d361a4c3864c5f821e58aa62ec57f0b0219a48804b63862e016a588c4550909025eb7780968aaf155c6d74aa78a36335a47bc8f7154e12342488cce954f366c24b8cd2811b011c06c808c812b4af404a4a4b81f61ef442d84cc945702b41e4490b8d361a94445c047009612ea412c0cd01f5206602292368fbf103426e45c38cd64be22a2c0d1213d11de0d784ba812f025c6c7408f808a023a152c5810b065ab204bc097196605f46b54209a2364f32046c5850b0600d404640979b1608246aa811901c21a9c349854519c2032404b82bb05d6039c17487a91a7a1e84152959319290a9610480e10d4e1a4c04b82eb05d234f46aa839b072a4fac67a40978412355404b8cf508ee025c67a82091aaa170c1528c948b870e5c1388d7c854b025c67a854519c203241048d5502320a9407387a90f420cde05493e8812f151467080c90412355408c82a501ce1ea43df860b0b86025c69383eb256a0cdcb1b8c95033204247f08083027a44dc6c845c38a8a338406482091aaa046415280e70f5e1e6c69e87df101e31da152c54519c208246aa85c302320384017857f0b0216142c182c11a1e35ac17482032742097c69e80771b2631dc05793cd0f324b9c15245459032151467a4819841235541cb839b1afa34f413680971a4d170e2bf8581044608dc1198d931a7a19a420785ea89f7187c9a143d1846a4b9a19bc56b1b2908266b584fb066e0f4467a820919c203246c587ab1032039a19bc2092236338419b8c77101e170c69e4819823650246c6480f815e4f322e1c3d119ea0aec0968ce1066e31dc104911b048e0d1c9e680a7192a09bc9ee43d199c20cdc63b943304110cde67080c9066e362c10487ab0fbe33d408b80e70576367c68783d1101e08b41188d3d028e364a1e8cd8b0b02160c1f883d10e0a364c1fb82a487a302ec01a8d8d0b860f441fa8d93024a36241259046866f010419b805b1a4d203e6b5880f04b2) (q (ReplayFast.packedGroup 6 0x248400a90d92186222450c420b8a2a5a84af141598b7e170496f8a36827f04fc0ac89b72282239c359806900ce01940358015041a46544d886330c321ca490088c311761b2443c8fef13562224861415980d2019c032806b027e00541068035007205644b1861f232a18b4105826713622504141863306fa430c46888790c9a16fc2e0836482b305644d148e1840a457a23dc03f18bd04fe09f8039007611ec4d148db8dae175c383413f922e236c470813f128123861059161136d04fe1068035007246544d886330c2e4ab44db813f0c5a0dcc13388e705064ffa46dc8bb1fde083448b86cd269a18ec10648ad86fe56ca444c37921c9214e15f8484905b147c8bd48278832476240cc03f23611f8e8ca87d7829e290a3ddc68311291d5e28d863b24011b062bc91248c53465450e45a18c2a187430c85a1143917ae22e933087d31864396420d87d208322cfc6b12a590fa636a930307265174924852f2cfe45743b0850f0b3e0fa44f28a0b141e1736358861926c90fa601c803b07d227c452186b12d2e598450e861524ad0fa61f489f713b24d3c2e2c4c310b90fa6358861926ca0fa44e2459f932a267c4cd89b1136e155e22e86192661151630c83e8889f3b3caaf8e3e841b053c4de844f121229440338065007200ec034806b041a3fd423dc6bd242d08368ca847b041a24ca23dd19514924b9445d9023118620dc30c803500720cb423d914d0506098c1b5895d131a43841e3966888f7542469c420d841a5a3c4c6420d8b7e4b7c106444f937a113c0ee847b232a1dd223dc375027d113e4de80b9145200ec1b88f71078e26321f4c5172cd50db61ed907886cb4b7c4d5420b86da04fa04ac36522a901f603e80a7012a506a05cc6bd0c56168200ac20b017201e422792d50a1e02e403c8015071a11ec084824120ee0ba41f4447b889e082c05c80790a462652227c20b017201e428795291379082e1c680b900f20054287952904160424120844f05d20fa483b847b1426144c4ff447b8a42146c4f2444f8a1e13441204403839a06e21f5c76d29250ba696f821f0e0a0c7a120c6e7021212e4aa686a92ac9083652485c11479082e10580b900f225ac05c80790416148c28795291319082e05c8079041a090401d850f2a520ba44ef820b1ace274a105c15913b2188431d80390076082a174c01507ce528428795290a4628f428b83db14260ba422585071f710ba6311965f0b4109062879529048227fc29189c48483147429089de841b02e403c820d0482272c1e39195139e272c01d844b0bd63ebc4e942418a1e54a405c80790a4600dc01a89df0a3a27fc28b8a13039a141c0a28182841b0054a50420ba172230c35e887926aa167a0f9c6e70d7e0a9caa8418f8c321c9a0acc6c10c51053e1bb813f8c5a4f4205cc04b0a1e54a405c8049008a011c1c681bd2102278c28b81cd142903b602480470d521a7419440dd80920114307828081730114023850f01720e340de851b0a4607344e440b980960124023850f0dce12fc354838d0651023e05b96b68117053c15b90bc80f7187c9b940559f5a10d47d3400b8016003c02a807b02fe33c203dc00f19f90156005817502e635ca009c0350b0a160c40c400b801e181400980af001633b46a2817704d1002e047808b00f6004c053800f00160bc41f5813f198232246558cea8017022c00980a7001e025c005826f1912321c64d805301ba3212029c4792589002e047814701160134152807b001e014c02b8055012e03b409f8cfb19d602e467b83a709260f7496b882d0016083209fc147230a1a6c305866b0df64f2c924877481db023c0a3808b009a0a9400980a7001e1a6c35385811982321c23d819b0652067447b8aea809b1a6c352804d0975023e0458013015e029c0078cf9193235041378d2b1b4a334434d860b0d4a1a9c0cd8d81065206740c783011b5212e43af836309222acc1be80008117022c00980af1a82029c64c826f1a5601140078cf919a201ec34d860b0d4a1a9c2c08693011e01ac208840301da04fc0cd88f91b020ca40ce8f6106021c0c6d484bf0eae44dc57b413f802602bc6a080a7193209bc6958cd1012e15fc2c08d59256a0bf45848acd078e2b72047c26f0b02160c1f4869b0c161a943538693279649240c78da9097e00047b08aa6811701ec00980af014e1034047808b191e1fcc097869b0d4a0674105408b8026029c052807b011e022c20685c481bb05c464e408b811604fc06e826f192605dc64e40dd828e103422780dd02b104fe0458147256a0fac23d813f048205666508c970b52323209fc3eb0d4e15fc01c969b027e07cc6ab88f5065a248209fc6a72d3600dc01c8d312712358c17e88e08117051c20686a70afe16040458159256a04fc1208039006e2864b4d892311fa4e2404b83b90b1a460c89a82fd198509060228147081a1a6c3498d350e1219ac975420b897e137209fd2b5012e15fc2c08c871942323464882fd124a2c24491858d1a6a0904645408b812e15fc2c0826f0116328401c813e82b31034227866b01ba328a09fca190b1a322a06ec605008a451c884408f881a01ec00980af001e0294676844f0cd6340203dc00f00f6023c2b3855919f9023e0078cf90ad236ba03dc00f0d361a9403d84bb09721fcc2ab8cf880f7004c007808f00f6) (ReplayFast.packedGroup 6 0x73e0e781d100f1281e2df813f0bc61784520885112561b6c4bc8a4f1352275c4f6d3492146426a4d4c52d021255324bcc76923a121464288a4f11f71da4b074851827e53441bf9295119a0f5c1ed90ab13ae10bc4fa8521136a40e44c147318c6e0f6c29188508d87035ca7542ff909e1154aa182ff093910be36c954e86df00b40199276863300c401795ae827f0c6409f89ed0e6228d4284831d8c5a1d0218cc73106ee28d209fc13f12f10aa60168033005e379c0bc8e54827f04fc47d802d00661064154842f106a212418c831d0d7226a218ec81f13510c6622b89a885530aa42358731146a186c30f8a2f142e0c741bb850b0d8626a45038a3b0417115c105413f805a00cc4bc84290e6228d41ba836f142e26a418c850b027e281a1b7c979005a00c467842a98e6228d41b7862d135233d496d8cf312f20aa430f8a1699eb23ec4bc8731146a26a422b86b9103e212c41b802d00661064217861b24e228ba679c02d006625e420c842f10624314a818135248933c650e89a885530aa49214cef88ae207a398c73112f133b642487fb103e1a2c16547318c423a2c41b88c30e6226a2675c61d22c2340c6704ce984023bba1d2c8370749339e3588457103e212c41b802d0066188493b4ce1806200cc357859699b7033409d4cd98d9e23e61ed86390a3a106c22e8841086d005600a88f890bf005442f4cd3802a419a198c0150661334600a9700999f005469f4cc9802a37223b5c0150ed5094e00a8252998f005476041c9802a0722661c015286d253e00a894e997f005491f4cbd802a3f9a659c015201d2cde00a8b36995f005486a4cab802a4dea159c0150565328e00a937899430054ad04c9f802a53024eec01513b9327600a957299370054a6a4c99802a433a64bc0152971325600a94c2992700546c34c91802a51a2647c0152211323600a9026991700548184c89802a45620a8c01502a1321e00a90a6990b005494b4c83802a463a640c0151fc931fe00a919098fb00548c64c79802a45ba351c0150d4502f600a80bc98eb00546de4c73802a427a5d7c015175d31c600a904e805700540154079802a01e2636c015200a27da635d07f18d3428ca914c678af21adc14d869898cb17cc2fc96850e51318eb4295c898c318ec36585170e8a4034a1c4c5f802a103487746778a2219da62ec7152479308e30d8f508d131c643444c078a3a5ad25a8c53b20bd2d1635a969695bb14545a24ab38a2a2d4252ec6b126c9294635896609493103c6644a438c3a4ab251ec6b32e0528de1c0934a946314ccb494a298d6a59da511c61f2c81287630f933e9433187ca7e45418a321502073c10f01cd284e112943a941f0e2c9a94a0b8d7e542a4ffc6bf243927de35f920e93e31afc99042e78d7e0b9a36fc5310dbd279635895d293bf1afc82049d98e2a52fa4e9c6232911273e0a2916893970dc4a8d49c59b823c824dec37f299126de3b991f09363186ca2b40e7818e039a4d5cec7072e3d224d1c7811ffe267e14e92e30be60d421c7c38f0c8e09fa4cdc6cb2ba9265635d90908e831aec3a0498d9ace29324c2c68f0d2a12ea4bfc4931f9125ae81c93450ec9258e8d191631169257681f89598bae443a175c6bf05d51efe04180a90f521eac3df87cb027a144c0e3495388ba4ac227ec01509f9250624b83c8926702a4669492d815232ca493c0ad1bd9248e19f92a692431b6c38649178dce042425d45c3881a170a489c63510f2210cadd490d882e18d421b49098db6134493981090a5a555c1204905890e3b341ca8ebc890f0e6c7a742ed806249f2156c6bf055a0bb223fc4870cfa11fa480c81521da219446384e711fb17c439648f5802a030481891090e1122260b7816303691f8e31185e125991f5e00a804719b518a6358917729c91686301826a874b230c396420d82d63ce20acc2c10749053eadf813fa0e64d3a02ac0551c3902e635d876f2355025665e81c680d7189435d876d0e7501a631e942680cf1ac4290936480cb0a6c360403b912a00e684195c8806f234443c95f8802b083401d80152282465490c814f006e24b45218a2329a218cc30b88d110f20dc4a9582830c9d00de00a8095232a450435f813f041a1ac42d0803712a652a44934037802a08348a08095121a00ec90c813f2c9a22ec7f794d112420dc401b80392a560b94141832b229900d63b696a2802b23d405c9195006a1f5c0a7820d00d2019c032806b002a0564444966c82b32344466887b0f02056223ad10d2185056630b813f02b2261201ac8f50172019c03483470fc6240446888cf119a21ec3fd880711fa18a410686cd0c2e18cc09f86b50af21c5c01a803900760a6c196964f2cb20b1c23a80e51dd2163c6ef92fb015e4ffa480c20d29a223f60a7892c91eb04fc05c86b5041a18748b088bb1fde465447a88fd29a2244cb38813e91fb04fc1068901124e1b341bf829b2992574c920875b13e123d645d8fef118621e430e813f041a019c032806900d6005486c88f514624b7c2df968f12fd23d6106806900ce0194035801521b218ccb36837906fa4394a69846a91cf18cc326488986fa534c4ac4629829e24121f5c62507d50d9639b855b0ee902e61b280b911e90d9605c862906ca053c5114365841a18cc033806500d201ac9728619118622ec43c8fef29a2)))) (q (q (ReplayFast.packedGroup 6 0x1afc16a485f8d9614643a44829808a217a006c7e1105200326abc0bb1aab101c224482f823e44823cfc82f0f3d354e060866927e1354606393aa9a8f124c06392c29a8304bc26e499b853a1acc4cd4d3f8c8a53da69ec4c3157614648104d3b83ca0882531c29d0546298a575c6cd0d921b2c5754d3994ae0a8c5324d33853a34ca69bcb4b0a222d5a05ac0b500f134d60238049063d34ce14d8ab69a630f5c8fa4d2d809208fc03c4b119ee254847bf47ef88aa1fbc5884d29a04259b2693c6330d9657ca692c6b50d722a8a691d0df2071347636c8d1c9a4314f47e54d1f8342060268ed5570e0d345630194da9a231b34183447f877211fa687c51b2cd9343604e8fe89a0f1564b134aa7a26e2a9a5a8c6b7053a187c3b283c710ea4d0c81185ff06a12a9e5538b511841340e2c683fb25353406557829b14c92b06560829b14d933fe2f8867d09c133de46987832bed33d648188652bc533ce359956c99e316fca7c4cef843e4b82676c4471f29338622b9480998f117424e4caf8d7e0cf43844c9b853a0d4263ac421198d22f62a188bd0e5931bea24937098db1b54b3f406d80da0d1a634c80524d1292e20c8a41878e4d0493d4a3b878e467c93d4a3586fe1b3415189bd255e22ec3964a2f8d720a748ff4a2180ea487a50bc1410301281e310932f234527b614e86c093af174cad349c3983e44cc5d249af86fa422c80091bc933300b405790d093270454525497d86fe3fc4b4449758a12484a2fac5f70bea56b24b5c0cd0279255e2bf86bd0d552546481851523e5252648185152afd251628d90c2927f1454481874921862194935492b92d647e48e5477f8c564b3204fc2a705cd0026058877e800f089c97a87a5013e001c0048c6e922304aca0b4909814e392440b45fb8d9a240c43285150e2e115c27085f70bf61d34b2c88cc9207145446990c091e31b5c2ea86bd0e1123b620094648d171aec2eb915126de49bc88c8707081a04c447a43538d160d4a472c06b0a19237631b904a8b3b0ffc9fe94b10969100e2ce85130a1e137c29094dd1882100c62c8be903ba2422201c38d17d20424201925d2339100e09a84028bb710649b3919a842f085c2ed8dc691af103c228477d80821df4509484d8c461784338436f8dd61b0a18cc6b3063107469aa8706827f07441b7813e8b271b64268895086df23742c9836f12ea18743578ce110fa213467789608b270dbc4b0897d11ae115c3b987e30bc2164c24181ff0d4523761b7896111b31ac467791ed2b91207e203844a8a4f090c1a3442f86fa422c4668fff074b1e04154c72b0cfe3fea09fc1d1027e0aa44cc88d90a0e0e944dd86c90c6e10bc3b989af0c32149c35988e5195e24fc396837d2645149e30c86370d9223640c7969106f2326c49f442f8a0e00b40178def1cbe05e47c343a5827e1da42939445296e264c1f796d08553074448886b1006600bc46e92591182212423f881f16221304481969d03ba0aa44e1852b13f90aa628382a920ca10bc1d2896891bb1ac4019802f11ba2c4442488de91bb1ac492c88c11092207c22988ed11ba270c47886d906ce31b2476cf8d210e23b2488c6b111be00c40178cec920725244a2850709a210bca0c82a891bf230492c48838a4e469a1d2c6211d16426439442a980660aa47b7436f8c420e941b741d190a20742439c76f1b9921463b785958c5a37322c9c8d7230232cc36386db131624441c2c37f25610b2628583ea83a307441648a410ee604fc1c2910e8907111414b8674870b237c26d8773136a13444eb8455098216fc2f4876b0e6231d49cd863f149d0b2626889d7136a130409f82c9106a164a164c455006600bc434884911060b242418a210d72240cac280ea85931ad498f41d1827e16540e8885113ae0e144958957144217045208773136a21cc3fe88d1059226a44818a4f0d7e27b2439c03110e5255e4da86bd12ae26a452781dd13db1b5438349a986fe548a4abc8cf0ff60b2407589028b5f1b54a2e42c9806200bc196829b0d720b221c2c13f03a221444eb83db0d9e16542bd80310db6543c48189a90d7a1c1c38687690656293c38b909b0a46233c46685af0ff6213c10289b508aa1ae424e86992e0603dc14c8957070a0ca24d4c6db005a00c451085c1148226d44d48983143a27d499e909b149d26a64da8a21006227b2428c5950db22144520877323021c3c6cb8a21136a0cac34a86ad0d7e240c4d488b3125527b643988d0935300c4017829b05921ff4439c87b24f6260a428c595027e170451086bd1b2e1da452786c9140e234441b8593930600b401984170c3610aa0e8c595027e00c401981d11482214451086170b2621d47f788732692275c50b892b12f2293c3648a0690a304fc2ca81d114821af44d48769149e1b244f689d7140e234487588a107ae28bc428892a945f14b40849476940f53449ca892b294a27d24d4c1d11482365c38389d70daa1b6c9a48a4f1256220c46794d083a3237c3b981d114421af465991811b2e293c36d89d712564d241bf8c6883a31dcc0e888751fde21cc9a489d71b2e1a544598a17125516565038a210b7e04fc2ca88751fde21cc9a489d70db214b450b892b021226a42029476942f4d244eb86390da216ac1eb9303085e293c4fa837f235116562df81d1806200cc2ca86b51369) (q (ReplayFast.packedGroup 6 0x298e5318ac08d1718943454cd38c32550207ec10f01f9327608b8da88bcb0894a3d45c38aca170a129c6df04a507fe2f281fe993301146694a0f8a6a283a4cac6e5293d23d620688f48ea301d4b2245d98c82176239ac38d1931181e35996c289531afc64e41e58d9242920dfc1bf0e063f3c3248f7d0c92103470d81bf0e060792251c4a3095206da0dfc1bf02e655247d683770c9214dc3ba41bf837e05bc3a8425d8086097215cc72d0d62567a126c537219106fe12681bf1eaa060c0cd8f4c849b06fc0f2ce2d00fa37ba0dfcde1037e06747d641bf9bc219247c686070dfe1bd47aa81bf008e066408484a9093e041c63e86ab24921dd47a78735132a135416f82b90392079412641bf9f5e192437a8f55037e14dc7a84faf9bc2067c7d6d21b0c921bd47a84fa7a406506425f4f8d881a51aa6f0cf55030537069c3839b00fa3782482c9051b8139167228f229efb02dcb6e4f5582ba1d46a1587511da925ae041896a9ea3484c3ba4f4f86ea1dd27a6cf5d1e723d2e1ca8fa29c0f02a40588e069e8754ec2c84f2fa2224a8cb7b8c3a9e43423484988e69e2b0a34145807883ff07fc3bf4f13a636193a774c40d1dd1388e7118fb89e07104426e473b8d761cea77dd6d31fa5377e0b481b6809f377c0274ee9816e112a760c41b18593af630c90952b913ac62ac84469c73045c0888e389c4710d47114e8f8262137273ec0a9015a375273dc07d1c4d31763588c5c9c8b0e5c78b4e1d8d261a9c3528c7e8efb075c3be40078156001a702c6bb24c5371e38480d705a536e632394aa803f1b5400f945c98bf36e479847bf8bbe01e23a8cefb1e590dbe7478e451c0a1efc797435f89de143212ec03f1cf5096e1ca8eb082b70344a99401f8dd6492412d836f003e1d543b4902d02da1924a0187610e06097200fc6eb249219243b4902d28061d8437a86eb0e060dbc12d87550ea2007c0ad825c803f0d7c00f825d8a6a14346e3401fa5ee02640ba819d003e0b9412b827e803f14d40ce81990e3e09fc9e5825704ba4e94309801f084a38741788c5e9bbf37ac95d4c5f9cfa38fc6b08e5886df0dbca064551828a14321b7c25b0aa21d543a7875125ee1bfc381876106de16043538ead26d64e4ca6d90570256317c75e436f8aa240b432494030aa2377c09586ff25ee40b466194e10dea1c7c1b787550e9e1d84381875104b63af677485350a1a061c0d281a91fc63af476082809dd353843a8874f0eaa06647f1819d04fe4f2c760d03f04760b9a6efc5510ec2096c774818b032606226e3ce491da9096e3b4864904b640b437f8dc7280605fc6d34dc78ed2096c6e386fb0c221a94324902d2b0e5b742868da69b8f096ca4a869b0d4a15fc349871f0aa24bdc3818dc706e205bc0be90691ba6002c9d28cd51a5e345c6e18ddf19f9371e2a8825b0df6371c0d281991dd2060a6e3c5510e064bdc3aa825b292a1a6c30586a50afe1a4c38f93a506e2374ca6d800b0e063b040ae816b1b8e34bc68b92fb1b853b0630582810d4a1a9c06f80a318e537ae20494f284b71da4760816704b53686204920284b71bac12d924889f3049c6d0425b9d821d8481686490eaa1d44b6e871f035209fc12d861309f214346f54ec18c8e1bac760875524913bee1cd8f549d8319248168ec1280605cc3b087032c8e14d412c8ebc9ddf3c544e283991e993af62868ebc9d83191c76086eb248d3b063b08ec11dd314d42864ee384b6184a760d02d0c92500c37a871f06e20dbc0c1819d1bd737ac03e8e229d7b27147aa4249849202d270bce171d8534ee7248ec2847708ec69d4eb384ba184a756c60504d1360e6c18ec29baf18241344dc79b8e375a73bc2610c2539be30482669ccf3bb47be858d1ed5398e7a18f63072a3c6a730d4af0c9d39266f38f429c7f3d0c72582c11dd938ee0c18259030938de0848e1c9c6b391478982c11dc5382e30c935d25c91e3e08b878e9ba750749688e0a8603374c1804de7872e3d8a6ebcde71c66044c71d4dd38162374a180cdd3015e375a17cc2f91e9639dc17e8f0285f30be473782f71ccd0be617c83011df538762c191489c2f37ec7a14dc7822e371a705c5850d5537ee1cd8f1a9be700fc6f94df5807a37d2690cd211fa5362e6c584ba9be700f46f94de78232045c0878e608f7f03243df84c69bbf044497d40b5808a02d26e7c0a51b9e011403c4ddb8d7e0d0c3864dd39d6602b46ed4dcf9b9e375c0538dfa9b9f02b40548dd2801b0fdc0064caf8db632ba6e4ce0b072e385a6e3c11d022238d2329c045016601e2328c6530bda19426e0cf171d6e0e5c79149339c123adc72389331d2136f6322926e9b733d641cd8ed69b57045c6d540fd818e03f26d5c11b021e398a6d4c111023e38da666c0431999368606c810a9b3318ac6cac6bd2025364e09384dc9b2319243ba460d8b520bf449246078e3e1834303871d0eea1bfc3384d8f96ae0dec57e42d78d7e0b5c3554d8d998610448f74d8b834a12d24a8c45712a1362637184ba9b0f2e045d1934f173108ce11782331dcd36163b288690d19360e1cd8f429b0310b46bfc07d087917d62fa956e9afb18d420d843721b657226b6c40708a135ae22e91c12c6535a626890b2966f1af459b4d658c3621e441b84272c26192a659c76719651a2e36b868a9ac704b405f84fc85ab) (ReplayFast.packedGroup 6 0x3014610845d17b61ac48178b072a1e16fc2f0881698ff0df451a8aa718fd346eaef8bd2938b27145a08b6116be299c5a689a10d96117490349c59d8a45fc7c38775138a300c652cc1f188e117428f96a1138527164e28ca5180a2a8422e829d0d6640bc3958b071182171c8a98c40994b27141be8a351eca31fc28f838d15cd31fe7b28f851ffa06c40d98e732a8a384a4e2ca8d17e2266c61049a181b62d821e7c657079d1e662908b4c8c1b27147778eba8beb148457944a18a2a12822d8c109071a0c7a250c4570be9100e5ae837d18890f3e32f861286630fdc1fd8fa885ab1044206867084931034a3241bf8dce55aa05ac37706620b5404b857f016a03be4d08a05078e25ca05ac2d5016a332419881bf09aa135c07786ff0e061d9c6ae836b04910dbe04b80330016335401f8ca48493160412484031c69092630586051a8a19c41cd940919f903be07780b5837e0b5430586110d4a1a9c35086050d26135c36c84d502fa05ac0bf850d0f32129463f9465016a1bfc124867286630b5430883cf066102d6a3280b50ce10cc60df85b105aa16042448331094a12841b786ff0e06143468d8049279234bc66a8d9d1b8618346ae4d1ba752002c04b8033002a33546ce8dc31aba33941f98237194b044c06691ae86df0b542868dc481df0b5434980ee86630b54000850d0a3636fa077c0ef06de369a077c2d5037e182c30284d70cde1c140778ca4837f06fc19882d4837f0b540df8611079f14cc3cc41bf89aa0b541e7857f0b0204740df9101260609542bf858100021dd498b8d1b0d9218dc5b28bdf27be313a0dfc2d50c161a9436c811d1b82093429b8703218e591c0df911702e605bc65f41bf802a06fa807c6cd06fe0a6c4f2500da1da512a71ac9a10529100e71a900d06fa403c358956d24b222ec7f7902321764a7c60d84031601403e60f84572db230fa806c2e1052938d650a829498cb09b40f34291872e3e8a05ac291016923d61c38ca285ab0dac98182d5051e23d214ac295052e01e247ac37705aa135c26a811d11ea26cc78a48f585aa23d426a853328da135c78a48f5823a23d46328c3091eb04746328e3518b623d45b8500b90ca55d22d8c7670b6140161c594ba85ab4c0c16a50018c4222f27fdc3c718713fc6adf8c3a99ff1cb467f872a9fc71acc53f43858d9a0e1216ac36b05a937862f0917091fb1c5c36491cf21b1225e32084a3814209fa0f2c63703c90b561bb8de1112e0b547f184a317b22f1c2cd90ae8d0b5a741be8515127e5a8446684e10f0223f2251c51b0c76128c7c68b3106fa10bc86086790d0a56dc46644a389822cec5e7837d0946240a7f1cbdb17a213045f7851306e22a1c35991e91709225e6f082d51fc6378431d88971fe2307c5a686b12ada2bcc21786c922a6306a7f8c5212aea3e34b508b5e912f3f8c26088970a364d3ca128f8d2d422caa44bc51b112e14fc5aa886b06fa3f9e7f790c09fc737842608fe31bc213047f88c35173a3f9c7fad2590c42359c46183b92c393fc69a7942510ca496c5dc4fe7986a30a45ce8fe5ae0e49627f1cc4718421ac422b8ba70c421ca4460884908fa0ee47e5c3c71ace30ea7dcc34300f13ebe22b90f5269d3eb692e934e9f1b42b439588bb1eab43147a8cfef116d3d3e31b969e85ab1b6426a872108ce14ccac881452b0e05fc6f58d671cde386c8af88b9097e0b54aa893130dea5772651c53328da328a7a6c5d51b3139160848f4c9bc30dac6f086f50eea1cdc7a84de1823a0ddc6e0844708ce1c8426f86d92b220514299817d02fe05dc84e946d02960c0463a84211cde07a46f08e452d7a2f5a722ce4516ba310c5d18a352d4a2c0c61b86bd129d391622396bc9bc3111c5f68aab1d4e39746f680e3256d37066e08c6598ca2fb4b038b39179a106cb4e96a109c131967a78c651c8a0df45a94c659e9e1ac47228b531bc24964464c63b18ca23227a7ce4518653d361c6931c9c8b38d4721c45726c6496271ac5210a2631126f0cc330a3630726e0cc5b17d62dc4618960311eb115cb5090fe912f453c92c4817974e5a3c61d44a38f065782243c63b112d04761bb8487023a1924251804504e24c0c3ba8fcf023a05dc0b5850d0a6623d2251c11d0c924c0c3ba84a31c5a19243ba807d04b237ba251c11d02ee05ac28684a308ce14cc8638817203d23d60dc8817824e135478a479988ce561a3c3c6190f0d121e324811d081a4be21b7c6d909ae23d216fc619212a0fa20dfc69b0d4a1a9c3498f610a1904760df817702390b56083810905a904760df817f037e05ac0df811d0f321bfc3248eb11dad04766f087990e0a1bfc08e81ad090e04743cc87050dfe37840d68e44823b37840df817d094a011c3cc87050dfe135c20886491d62030c03c82451b82047471a836e85ab0b5416f47a18f42205a70dc37120c5364628993608f3306fc0bb8d910c921e6470d411d822e047472147998c92111c6c88de1094e06fc0be817f1cba045c0178ded06023f5479882351f7a4b9c3cc8399279e3e640d18ea69bc306fc0b58de09c37111c76b4de19b2250ac0df8de102fe37b26f0ced709123a9c74080fb8222033407d94330f6936469818d909b5303349d54ca1829632826c8c1bf0e6e3642668c07f25710c8e159832298c718cc6314cbf83363342560c533197d))) (q (ReplayFast.packedGroup 6 0x4dfc00a853b060233e40008c770fd232046d78773194e33ec4438d2b008234246678097006650b267dcc7726fe1a9c67d92b5273e041463e4d09845208946844cfb98ee3b743f4c37127410c066d78773000231dc9bf825902fe15bc18088870fd1333e04b83f91b491fa6305836fa31a09ea180c57f0b0a160c1808e1b0132333c082802a86031a6c353918a8003329c6d78769000216042c2832b0e020c042b7850f06de060c6408cfb2706346414182550fd25a241bf910c9a33182c897801499f70bc447587e9009200521b7c3010ade182c2c0858504b20dbc9c195fd04f50dbe12f825906de01245b18cce86df097c12c860b225e09ec1898cce8603025c1dc8daf0e024f0c653853b006605ac0bf830104aa32046ae913b1a5601048a28d1919f60dbc88a51459aba1c046408255194e0bc43f44d5d8d361a84024826f16c638723f4c09707724f0c89d87e91a55329e9eb93e49903003c67c47e98082025c019878b0fd2284c689430182fe025c1dc93c3006616042c2830119024e0c9dc8d2b0082346467d8ca706de357268cc5810b0a4e0c6958041012e00cc68c4c8182fe0cfc19e8c809abb046c88a4d19a7ae50b21b7c09707724512193c7370a1908be00580970b02160c6da8ce51a2e357466a83f9045e0c9c06687b906de4fec24494211b39330667d811519813316020803f1989016e9dc8235045a016c4758d189a0b08b41138d04a31f018c02e84508ce7182c302866f2b6a19ca8c6c60b2bf9461e2008db69b370fcc1fc8d9a9f8f047400f4fab8dce0c92761c22b19990a4e149835a9cb3544425c4dab9eee3b0c7bd4c9d993a36aa642c4b700963212347c68f0d2a12e271ecfc71cb211e47d5447788ee12d2719c10902060d1a6d5cdab1c7a04547195183818e2062842c6e721091efe3df94f498cb095c632517b87f23daa49ac2351269135e26b84d500f145de2ea8d94a24f0dfc366912723a51efe2ee87bea2eb0774543508582124a4c84251738d9a5a328b8cad906fe2f6a8b7c199097535f62898d7c9d8714f4761483ba18a58ca036c06f00d91e561d387948917122c41d505f8a72417a7a8d439203622d267bccf7213521b62a1886d10d642ac7a8436d8d9e0db28b5cfff193539867308542a2d30a8c1835163888e3dea345c76d0c7a1a2a8acc09d1ebd455e2e08c28a2ab081c386514f8fc630a27a1c6171e853b4622e8ed0a29b14842918bf6a293106c99c514783ba2f428a0c6cf0da62c5289fc6d300c944d631c912d87b6210c87584412b5641fa603c51d0c72301a892c64528f13c760ee8b848ee31b2c28f8f1c8e7318943b887389203148448048fd8af623f2890c37d145d44466b288629203106c480510b8d96147caf95109a23a44b22efc6bf22110bae15382ea842b08542ef94f4a2133e1438550a3824a4c42837c37f1569301e1ed845d21fe301c431809d21d6428c1404901ad425a6483848cbad3a0df448088cb20de0d4a880c3c7221e16fc27d50f58f024582877c5bf1b29437e43c960ca1b707a43bf50998baa42648fa50d78b7e366286ac20129dd128e32284a286ab244c431435386a60d52867c69f0e154336211842101ba00aa864c50f06f232ae0ab937d195542ce7c18e7509223e22489c61b1225429e22a8dd6a147081483f509f854658046884fe38d623f8a84cd1eb1b31375e35c8dd6a12f3fa484ac07d0859424e36982a311554246320828f299d420e1cc8ed6a0e30df49c090c2a0cf06ec17781b6935726ac7b441518d4a1a6c0a8505f954e3e220a8c6a702a23d8282ac9bd065a4bb2827c69f0e11412e5538fda864734d41914e3d993a36ac71e50479cfa029c6ff5045a6d21402756cead05ae098a690cd211dad41060768c78a06f101ca7950318c12183c3384f9b8db63e6a75fc7410ee93ae630c923a84b73afc12d8eb8a04f5b0478f40d5aae2035433150138cd61dd27fec48d07ea13327fdc70f0e161af499d4fcb8c3a547a7e1c3d507a601dc9fb46818d660a743404fbf87fa0fdc7df4d379fae3a1c2498fc281b7036c69b4ecb9d963e7a01bc0372cd93ee63c194389f531acc3588a86863f087c18f4f9b8d7e4cb2765cf9b0a7a3b2a7c0caeb0e912a0635886af0d662a027b9c2e7264e1aa463a85008187026c06148179ae6205a78ec63321493b4631995b109d1205e18e88169d33399476884931db1375e14e952e93db1c6c4f648d7adfe235a40bc8170eea3e1a40bc817197a375a739c1f90fc5375e6eb8e7316822d845af8b23213623343c090b9166539ce40b8145030e026c0c28dd71f023b1474c8fa91ce63ee478e8c05174e2f6c2498f7323d63f2c7b74f1d946a3e1c9fa80b11ef219ac78e4fb998062e945ec84931ee647ac7b78d671ff53ea60ad812120d21daca874f85868a3ee2777d4f905cd3aee34a869d0e0d38d676a8fcd0a7a3f1a3d3c7a712d5375e31388170e423e04762853d1ef23e147c3866b0cae3c741cd83991e8e3d9437b86ed035640dc27a8dd7062a31d41038db69a0708c46814e139dbe3f5c29e8fda902f541c40b4dc1a15a4db2697c6db064932962618fc898ff468c4328902938b1b6c8c04817902e3e04762853d0a723e1240bc817180632945af49a186fa4ac240bc81716822d845a689a10d9647f45994817938a3b147c3877518fe) (q (ReplayFast.packedGroup 6 0x2e00580010d3618443528693001e1c242ad873702d6023400780010d361a4c00587090ab6005429a8326802b002c00a869b0d26003c38480010ab61cdc0a9401580021a6c349800b001e1c242ad87370c221a942bf816b009a016c70d8015011b140c28640158c16005202dc60511090136302860b001e19c4000869b0d26002c1b2870880271a6c35084dd2d8e049c70e400f80021bfc6d7400b8002002c2ac840d016a3a3a005c0010e0636ba000c0011ae6002c0b2800e8017002c63b80010026369c0a3945a8027002c0008c770d4e415c9d0800f02d24162000c00f001631dc000816b0026369a007c001001631dc00780138b0215fc009400f9b4e002c63b80010afe160400780139152235a007c013001e002c63b86930d361c2c02d866726fe013467c936b01e2034c63e405b8026002ca2d404d82f6003a009c17d001f002c63b86930d361c2c0078d6f08620602007c00b18ee1a4c34d870b0c0a003c524814708620914133400f801631dc0bf87e9001631ec67c8cb519c6344c6ac93f90f5e1e6c9e7400b801e002c0b1805b1ae5002e02d808d030e016c009800f277604a416d906901ea013406282a5196e025c3808cad1976002c6da8d171b8633546ce82ed0f724fea04bc05b1b89023602d879d001d016e007817d02f64eec82c40139b4e004c00793bb02fa4162009cda702f6003e0aa8cfd0472055402d8013194e00040b3818b02aa329c009805b0472003c380809700660ee434d86a50d4215fc2c085850d26023402682a5196e32b418882431ba623ac12b82bb27064ee411f43118002004c02d81550472329c0b3808d009a0a94656870108f5059e380816706de003c188436f812e0ee434d86a50d4215fc349824305b2374a188c701062222244434311812e00cc2c0858505760cf49c18c892276013466282a5195a08fe3c487ab012e36d465c930d19a908e66e281558df60004009805b0b0a160c28684131919016e0aa818502aa08e402d8cfc847309640c1405b82aa3714380818304be003c04b83b90afe36d465c8ce51a8a370c1fc84790192016cb7889a52c51055611c8155002601ac000844682ab000411c80130e6e14240aa9455047d055600082390b0215fc009869b0d261cdc38388d7028e05541ba817f0a12182c35094650ce60c4402e806d0eb20c4c70e43118d4a1fcc3398539122e01b211cc01300021f9c2868239028e4614188901284731a9c34986a50d363d8430585810b0a08e4475836e8fcf004c00087e7028e4614444c66b088d1f9e000817f0d361a9435386930a1a3d8430585810b0a221c19e836fa7060dba209c06300ba112211fc60b047d0c463b38446847f46945538dca8027369c6b7816b1ade08fc6d787010026091c12a817f1aba44ec63d87e7024a31ec9db8ca70b02160c18884af07dd0c46667809700660ee42098cb71b9e0c423f3c2550e02357489d8ccf194e025c019800b198a0c463c4911b279a338a11fc8891b5e1c040098ccf194e025c019825502fe320467c8d5d1a5644ec3f34013802606046268238802b1d5413d40139b5e00049c886110d4a1cdc28687750a6a561a000c6a70002004c00a8c77149201cc122823f2a6a058c173423f802a31dc0008a49048a051c0098605047e0234133423f802a31dc0008a490d261a6c385855f047e088c29d800b009a33141528cad18e50056009801502c64eec0b09058802b004c305801503462d8c64c8280802b0c4400080130aa60052639cca71a11005602682a511ee0c0400a48878c0a367c133431180021a6c3498707028e1814443831103161fa4133488780021a6c349870702aa15fc2c091c9088a051c30280130c16059c13293a1225e3e12188c0130002157c0b58d788603025c2bf896f132e0f1c4e6401380020c0400980010622154c2af8887030e0b6c834901f002633ec443c3110002157c009879d82f235ca188c001002604a434d857f0b021a4c3838155049647242228c930fae0c44af78549030e0c8616d95c686231a6c3498707028e4eec302817904c9004e0008013060331dc20788a91492037e037844a8027000434d860b0afe16043498013068a0d0c06f81830abe1c1c0aa8147239244bc64940df8026037c1b8818481bf1a9c0bf8c4d2085004e6538097000214ec019869b0afe18142c085850d26367c00981830a92157c3838155028e092c8e484450fe61f5c65b800b11ee419c022832127060c043ce8dba8027004c3b980010abe061412c86a50d4e0c4406f8b63110e182c0d6827a910f004c35286a70ee600042af81850622037c5b182590c1609f2188c0010176112c031809918e5004e00080bb1b3e1a9429d869b0d4e1a4c3838155028e092c3eb80df0fe6004c65b8cad062215240db4311836a32a41808311110d32b66cd80969953002c65d8d08800300046b7447b8016025c1dc8d771962342c6658e4f046211ea626c60b0d4a1a9c2c0858511d6095c9c1827d04f631340094889812e35c465893b119bd0c0604b8d051a863374656422f862209fa000c00102c600041808c77195205f41b89069045d0c0618080011b5e333c29d870127760b6c0be906919f63304137826d1111330665d800b227633146844cbb99763302684c097006650b467e4cfba7763b72180c179000336bc3b9800118ee) (ReplayFast.packedGroup 6 0x30ac7f7902325be3d1494f84050a1e09048a644118a0e2f345cc90b911763fbc281923915f1063e0e88507031e1f9c208880f065314b445986a90dce04241c695890651203e31988d72b9222ec7f788c310f21864407838d10560df485d90e517e920ae31986cb085d203e31988d72b9222ec7f7909b167d1fce1be838d217643945e5441196ae2e745e891470fe62fec29684110ae91fce35895c91182494c44b8a972b3630ba3f3d239031f0744283950906a618cc46b95c911763fbc300879506fa4dc40c7908b158e1b1c57b857d2ce22bd23cad4d11569180656b8a3516610d4e30c8b57173a2f4457e86b106f60a8c92895c92b9a227446185f90bfe20dc213864b07720f1c2df88a883a307441a98f8d17da2edc20c8621148e4854314850f026a15d41b78c1502121fca1b7c6b12c590d4eb6d81d106de2e1478e83e9117643141a98575082258cc5c94411871a04243f3436f83a2141c20888eb071a588c09a95470376028485c88bb218a230c43c86192c660dbc2ba96712a82207c86b8c0a882310641c683e9117643142088bc51166551c229912288231224b7a91388653320c10c832886a7143c8ad41d183a254241a98411148d0d4eb6d83528afb1af42ea862b2b8110ee35888ac86a70744a8481dd1e3a106430c8b3d137626fc571837b0e5a230c45d8837108621e4862902306a6438409b81390bf2093cb0689b12d4e01f44078795087511ee8588b80877718d416f41d183a254241dd841187820f768588ace87830f0451a8b288783188451a847a87772dcc5f68bb71632115c358862106f60a8c394900711861b4441b8c5728c60ee41e38f4d18a10746b6d81d084972b0c51a8b1c83a3142c283824b0c3245fc29d841108ae1ac40e88b2d15a60dec396902f05464944ae6900711822e4c917889d0bf21b1c6b48bb302ce192cb0d85bf23ad074635884570c32339cae49623118620dc43c946307720f041e383bb03a22c3c6cc8f4d0b7e585c58a41d1ab92230c41b946307725a9c03f88c103a2298c917857d026e01f41ee457d96d23d3423541d1ab9222ec81188c310f2186435f857d06f60a8c87090070bf21b1c0e8457da4322da2208c619167a2e14571837b0e5a0a8c46188bb106e21e4862902306a604dc2088371150e0cb430390bf18464182208cec71f06047c61190610f2e39440bd8de48497050c1c390bd248a1a5c34f83650e0e092c474806d040e1f5c2df961b037235a428784110c32297454386351c150f7620c88430c3218d4b16843b00860f7441587790afa093c300490b86ce27fa47bc51d14b923ae2879214865f0cbc1158d1091af19e4358842f166122a66cc8c28912f513496f8c290b7e5a3a444d68f1851221e81c886511a659b2349c6d919061a4a442ca2b1bb91fce0db808f096d1fa630d861f17bd1f9e25b808f03791e7636c86bf0e160b3c353479b8b7e382a3bec325026634b2000c00121450b5e00082d68ebf00047cd475980023aca1e7c001079d198e000866281ab000406a475180023b8a39bc0011b8d1c8e00093108df7000473b46c380021b0a0f9c00103e51aae000894e8d4f0004aa846a580021d422ecc0010bb11a8600087228d370004a514693800227da13ac00104e90b4600082d0862b000418a42d380020b4a341c0012861196e000865a8ce70004930467180024c4a06bc00101ad184e00090508c230004309460b80021aaa302c3991d79170e04e843c8b0b14848ad844d889a59d22c1c5212d16456a1d3c3a707b916062c98c288aff1904a39456981d6080438082e48047008c0148421175d140e31d91d2894728d4b40447ba15e2dca218c6332d0a0fa220fca3516a510461f488bb1fde225420f86cd158a0554572436f83ba2f121b2c697219d0c9e5b4968f16790c4628f8ed08603411485042ff8d523282152c28d094508fe049904684730a3c44b41bf821206fa078c07501e102d626a80b4842b1b2c8a041678c8a08520aad08f112a19e420c8683246613820a9c6d305fd025608f809482a31824b4a41478062340a078c0771b19034e28e8d6a818b0fd46a340b58d1e347204bc6b514750236018877c80b71b3c4a9404d96fa4a345bf401581821034647400b9b1614e2000c001009a35ca000c0150026002c031808d0001013600080150016157402480630d36182c3528d412796431a00ac00b0096011c000890b060223dc024860b2795002e05a80970016016c000804d0ac2002c305869302be05c40ba8cbf002a5154b238151154e35d205ac00b1ae5025e00580010d4e05c40ba905726d501360058d7300021a4c6d7856302be05c40ba801502a21bec286400b809a004c000869b0c161a4c04b800b0e1215a40b9817702ba05bc6648cbf002a1d7c5538dbe802b1a6c350801480170134381800b1b89025e026801300021044046c1cd1a810136000869b0d260134046870d230a0dbc2b58173088e19ac76e408d8002013405f869b0d26103c6b1870b115215ac228404d800205dc6d34015833a066470e400b82ee00060008015009a170c0058d6e80b71c0c6bc404d80020054005870328b500566bc800b809a005400085c30016369a026c00b000200543819116802b3714005c17d0015004e26880b4801700040058559016a05fc0b5840d0ab2004c007c5590491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b145bb8381146a2e4435d867714e217ec3494677946a2e4435d86770d2725d45c34677946a2e441b9806b171e5344334c8cd21564d3a309c96f0a52051464a81cd0a0e06e427f860f0cd2184c83446699c76440a309c96f299a3252302d0d9262d18061539253195e459c781443b83ee1a4a20fd18909c10dbe30c867686a70df45ce4311855622a2125c29d0d664a0497240c3826a0c42045c0c303a2156c2a385590116141c91c84d123a20e34125835306de107cb7a8fd2883f0e3435895c9118622ec43c90c52c662e4cb0683c1a1063e621b7cbd11f323b5c31a86b10c090d4eb6d880e8497092c6198bed182a0dbc5db424ba29a3e941be8f8d16a5022e06181d10a8e092c309808b2a01092e47d85070186074426d84d909a20f0420f824b06a610ec59e8bc52aa61acc3578a8717c63c54ab3443b89a2092c1a984c10d62588421d8b2d2c5a2d2a21dc37b05461ac430c859f17261cb480388c10d8e1b444248c1108fa15f4911424b8c6610ec300824b104e28d4597441f89a2107c5718ad315e20dbc57e441f89a218cc20f86b12b9222ec7f786692db62b92334c6cb241a1f9c846441f95862b5c4138ad48783134433483c116e62fb42cf8c14878319a41e0841e8cd32c6456f8aed159e2be4358882c8b27188430e8ba889a71ac43578bde8187134c26c80c309b60a52061c77309a6156426d85930cea17a43b5870522261b6c313809b0186567413383711c364b4419281ad254d184e0a183870371176639181b68b27134c26d84d9052a134c2a384db09a215643b986910cea1be4377876b0e4655740508dde89a71dcc10a84d30aea11142218c790e1e1dac3b984d30aea1c3c33483650886111436d83b502fa04043be45818c6e1b24310920089a7152484844118c4e184a10ac1d1042a0c9e36a967a842b142c2838215064e30d48bf81d108221afc5dc8bef0ee6236c26990392c66143c60b85810ae9134e3b986bf11b631645f784571636134ca598b7489a72184151922f0d6a577c62944118a1608541938bef155a1ae42838c3508ae2ee48bf81d1082220d44309633182e164cadf8c5288231dcc5568b1b24fe31642eb915f0dae236c38794132302134c629913f182d0c9e10a850b064e2b8428381d108221afc5e7877311b60e149528bc30a5a35a42c0cd97088a3f7c3b54411842a142c1938ae10a0e2a141bf86cd179e0e148d48453254a233c5e188070a5a1b64ac19268864f08540e885070a160c9c57d87730c761484aba886511a6104435f88db162623741bc905b223910463b98ad1082251c43b9910b11ba2bbc2c08b128823447446e895916250c9e2858215064e5424208458191b6175c8af84d328261c3a208c4570d9a44749584327842a0744283850b173654243b9869106fe2d541938a950d7e236c616841111a226a446e8bf90a1e0dc48488fdf0bb1104620b862706e2577c8cc8c26864f1dcc8908bf90b26309c5a885bf221d08560e887730b02104410a8b85221e42442f085e90bae15245f18c930d5e3f7cb168bc4842b10442c081d12a121dcc3488507221e424434d85bf0bc2179c2f485d70a92111464988b31fbe0de410a83710bbe3e140799442842b1ac422b8a63101253741939007042a1b445784327864e2cb2404ca6318ba485410a8b92882316040e895090ee61a44283910f21221a6c2f385e90bae152422280791fbe22cc1bc88090822092a459d5892bce109401482209013115c57592b08b030744a8487730a0e20245ce8bd115fa2d5c358837b144e105c5fd91010b012026283950903a2180435887730d2220242a48445221e1a6c2f085d70ed610547ef8aeb0c7622cc30e91012d222c82459caf52ada2d3a456c6210c3a2e5a415cf9d1f1e11e472948098ee64242208c52108211f9e1be906e8823423c7c041d191f6063e283850b22fe063ca8481d1186a30c45e78b9b16aa18cc30d87e706fa0e341948bf908aa1b2c84688d1119e233443d88791092429c8728411152a30b433f829906e222fcb338c268fcf141c2858b9b0c3630d45e78afb29a2234441b887913625504adf83b90b7e3664613441188aa429c54a8371265249e461341d1aa12063c28581d118b62fac5b8841106fa1f9c1948c128fcf115c36592b08823142c0c781d10fce2faa0e8d509031e141c28581d1101218cc194841110560ca43b88b4906fa374444348a983ee0b9a404c1d12a12063c283850b22fe2dd45f78bb92c6a0ca460b845705e2494c55686b9053a58cc4318861106e171cadf944e83a3142ca84818f0a0e45fc40488a908ae0744454850b0a0e45fc0c795091012447429088869153142c283917f031e5424404911d17062b8420c861b0d9a534446888370a42425a404cb7517de2ee4b1a8b1b2212115c20c82a31152305c36c8d692c3622b44098863274604d4404867922563164322857d18a60f1c27d85bf1b2e1c3c2dc86bf2825202640488b30d5a1af43f6857918a522ce6b486d90a5a365c385832b09fa0c2405b94bc915b1b6430d88372b7e109c62983b90d7a365c385921911d122a631a861b0832115cb19851d112f218c81a88431afd20ae8ee8b908fcf115c62d8385162d10465c18827178507461c28ad0831f141c0e8818f18662e645e686210d6210445a98a3506fa1cb457c87271176) (ReplayFast.packedGroup 6 0x22bc1b88a7e85cf2f6c4578a7f067a0a9c01a905705ce0a0c1c681bf11ce1dd430048e7a5b618b4a0f42e7915e29fc15382e703d200d45eb837d0b36239c790889f0cf221a42c891b917a500d601a8bdb0ece25ba4d2ccaf24ce494c2f3931892df00d42d78bda91c30dec1ce4035851e00d41be896f115e29fc1b888e092df175c2f08bd5251a2f4a470c641115e29fc470896f15b2543c31382d492df28d401a48e191c2269401a48e186fa22bc53f832b067a25bc56c8bd50d9a238484f49a5915e29fc4d28a3515b12696505950f037e13724b7c743006a22bc53f833d22e24a3468d4035915e29fc01a8bd892d34b7c5ea48af935225bc5ed88af202e2f62457c8af17ae269497248af905a2f6415d8fe30c920a742cd92e3118222ec46387fb20461e144578ad906f60cb45f2922525520b1c4b4839c915f0aec7f189a90b3622bc5ed837d0e4e522a4d4c2bb0b3625bc5ed89f713520df45ec8fe319e61c9ca4649f792de1dd44d4c76d12de2f6c1be859b17ae26a464d92b321da235484686cb177a581420d8bc6935325bc35d8bdb17ae18cc1be829d0bfe0ddc4ba8bc723b22ef445f89a9071a2b649ff832d26e20a1c89388d518de1e14aa549a992de2f6c1be85211ecd2696319837d0b36230c45d88791fde26f485d8ad906962f524b7c72d0b362f64971896d98da253c5e34969845a02c414492d32591255e36c86a6929f22ec46b8bdb218a4c0cb198bbc91af408c7f785212d0d22fe29682130a6614dc28788d7117e18ec4a78bd706fa46dc5d1494f86fa59b446690ab129e2f4c81c8b9e929f185c31d837d2cda23344688843106e106c46e88eb9b022dea46ed0ab2ae9236e35795c8917f14b42998213183a0df4287966d11a214dc46b8c190c76210c41b8617178e2e5420b83c7117d235e31d88d7183a0df4b3688d1119a1e0460e8bc72c9a307c5ca84171ac9235e1be863b11b6235c5eb957b2185235e31d90c311a22334855841b22b6235a46dc8db06fa59b446690ab08362374aba8bd891bb0df4932815516f5236e1a484031886106c9328bd691af35945bd48bf9afe10aa109c52d0a6614dc2878c21042620b45ed837518762e9c8ad90732b7d0dd6622863508362e9c8889038842714dc296850f0a66311c1ba8b071842084c622861914ba2f6a109cc21083628541c691530472579c8838c410432084c04e80a30c72135c641891707ae41942208d67107e43d461d43759842235c6238bdb11b6106c8ad8863106e0dd45d3806b188a18d4adf88be91b72f6c22b82a30e362a8435c915b174e218c43088370ff648bc9548c4103d253bc7f848d797b623268ad8a5d10ce17cc87690e0917f359461d48b3815210f2174c1092b2a0ba4518432989a20734194486d88ce31d484e48358a364d3c432886d0732240a407c381054615e435a88ab119e4232404d51315851ceea6c8809101e20d4ac5880f06ea01ac40792db0e761be43658b990a3e1d2446690ab0a16361a454c37500d62e0241ac6f91012203c96d958b0a1620d48ee8b78906b34f48ee8b94901f203c37c86bb0d960ddc4ba8a6f017229ccb468a74905b0ddc035480f8e761be435d8a2f0d960a7440785fd08ba25d45bc480f945e1aec4ba90ad16f12026428873b0df21b2c59185190e92233c466884f101e20b41ba8b1d098641e41eb806b165220243a488d110f219148fa9479164a16fc30b9540905b2abc42785190d961c5c5328d01163a115426186b920f2319c91783d7164a47d4235480f8e761be45918b1d0d9614643a488cf109e130c83c83d71e8a20261ed846a8efb04d44a8473b86ee0df4a6c86f90e7602e4591877d0e791cee05c837d29b21be4591873b0efb1b2c2848b1d2d1a2c8239dc37d29b21cec3b68b288e771d0c324862d1d7d1be61ae8b9100121dbc1ae8b910b2a0022309c8fb001117ee36d87731ace255c6d0918086bb002447d8b932a122c7c1ae8ac50efa55b21aec5fb14e2542458f800911f62e4c1c6835d0c262e3c31993df16ed184e2fd8a712a122c7c00488fb17260df48a98b8d251a577c5c5435d8d920d722fdd509163e002447d8b9306fa33cc4d18ac5119a0e343099675170d1766774961b0bb10d766778b8c80131be45c4800917261cec5c8837529660d7458f85fb071a01ac93392e1171e081410f8b8d2d6616fc2e0950f171624448d6473b8e7652cc58f473b86fa2ddc35892590a362322004cb890e762c7c3968b9100121df63588b768e77527437ccb890df21cec5c9935914e22e443598b1f00130e4c3be8ac522ba0024ae48b8e8efb0e4c323896d12d254f47f08b870a1e106c395915d083e230c5c7845710f2186431a954116d60b7c45e83fd023e02c414292748e7729c437c8b910d662e24a848b1f053a17ec1be949113461b2444e8b8d25be454c2df8cd3171d1be65388b8929b22c7c3968b930bf60df41c686f9170e14241f58cec8e5b1d842d746f9a9b22c7c14e86bb06ee498c5bb87610d72115c5c985fb0a2a265447e8b8c86bb0dfc1be8ac506ba2c7a377d6cf1d991a4e1bb873a8cef1d84af640098daa0024b318b88801331b45c388bb20464384128824f0bf217ccaad88c50f06431446188790daa25b44b4813724925174287876721fe2e3c23195410a7e0b7c45e877707fa047c11a80088bf7)) (q (ReplayFast.packedGroup 6 0x69e11482fd103104ee3828e2880ff004c816406f808246fa02bc7bd0f66216c3e4896f099900f602b803d1c123cc447681a71e660834736803d1c1201bc74881a91e7612443cb8eb70a7a2b546ee80ad16663caa037c03d1c123cc405b87971d6e2b546ee80ad00de446c0d38f33041a39b4088803f00ae03344768f2b07ea124c9fd8a2b0f7214f479d81b3204e56d479e82ed05e901be1068e6d0f2e3adc3da806f00fe228c6d48ac51c8d01fe1068e6d034e3ccc01e8e0900ae124c5758f2a80df1f2c3cb8eb71bba02b403781a71e661e5c75b820d1cda044401e8e09038e241429e81b31e7501be3cb8eb71bba02b43da87cb034e3ccc1068e6d022200f4704806f038e14f479d81a903663a447919027162a01fc178837b0b9e04ea0d3c1a71e6104ee66d813b0f85069e3cb803d1c1201bc414812b02623c5c4828e47007a382402b81a703663a4479d88ed041a39b43cb8eb71e56125c45192850f6a0b0488d8f1f05eb223c773420d807a38243cb81ad041a391c79c88851d6d02562468094841b00f470481af1e761e5c75b805701c208340568f311bba2a0417a8f332c8614f401a42f58f2e3adc03781271075083617a803d1c121e5c75b8117035e3cec0d6806f038e241429e8125041a3cca17ac7971d6e045c070803d1c1206bc79d81a11d221f2c3e687ab10ae4b2417a8f332c8614f47fe8a7085eb00f4704806f024e08364148f30807b00f4748820d1e3d0bbe06394828467004c26e413b8f2e3adc723811700ae1eb43db92c910fe36a458a84c305760cb424482f11e663c5c098820709b900f609a87971d6e02746a68d49066e1e943d187ad0f6e1f04181820505de39b40da81111b522c541bc86d3007a391c964887f19c225aa01ec8f11e2e1e5c75b83370f46446c78f888f04663b9c1778e6d0f4a1edc58a82f51b521b4c09a809d036a0de40db850f019a04443e08083015200f4496896b02760cb422e84c4911f097c53f44c589121f6402b8031111e1e341a884c510223ccc427891109320fcc79348f18f2e3adc19b87a50f6e0bbc7368b1505e22cba177c93306061e5c75b83370f4a1eb4723811710fe0aec177890506370494a0a42ef8f2e3adc19b8e47022e1e943d6887f05760c0c037831b05de3c5c9fc8ee720c623c481f43038f2e3adc19b87a30f821e943d68083013a01bc77c827907260e344998e47022e032443f892d027a0aec78f83031cda06c41778f3b1e2e144429e8515065a3ccc0098af086071e5c75b8e47022e1e943d6887f0f461f0406492c90d7204f422b87b71a9a35249f08303163e4882597cb2f05b63c7a599c3f5012924ce4998f1e965f04a40378346963f1e8c3e087a50f5a1e5c75b8d4d1a92391c08b80c9259221fc9fc813b027a115cb2c837b2a4d2c56088929c95d723b47984ad9808600cc1f9942c95ab3ce40bf8f1e958b05847484a8180ae355a037c06f00ee015c2248f3094ff4f3c6ee493382fa3ce2458c11f2bd5214e36c870b1fe622c23cbcf1f02ee3ce224fc49f05a5015e79c8057039a3ada02bc0571cda14ec42981a11d2224cc723811714fe05fc3cb8ddc94ff015c7368853035a409a499c0571cda214c0d6888582fa409a429c1c100ae39b4023888510a605f479885490ab206ec10a83130769214e7048885038214ec4998f3100ae39b402385490ab23cec10a9643086a0424429488580ae39b40b581a3204d015e0e68f391e62156479985491e76124475b81110a76221472380c71aa21ecc3e481c700ae264a442c16502f622147484a71a8323caa429d1eb1e5520ee0548f31105238223becea91d42154c75546a386f21df22fdc5fb107617843b9910e8907188c2f08d670d7a1dcc8c08de1285245b400e84830d4520ee193857510a60d745d69161107622ea429c3270d6215d431090b91186230441b88532c5a302a429c8490832115c1e3963d145117ee19386b10e2a15d43b9869117f658845ce8a970c421ca446188c110f621245388b5714fe30bc93f85c715fa0a642fd8c29078e214c93d4a7f8d622e743108729118221245018a970e2a18f436b806922be2cdc1ff906318520f1c89f9211090a2bf426080e10c4e0dac15790251c9d29c614e859f2a862bf48a98c2e8aeb134436c87730aea365c34a888b0e1e073453886750886111463c852d12d129c626887730aea365c35f870f048e38cc3b985751b2e1a5426886d90a5a12e2524c62115021ca22bac52d1476179c2f485d709a21dcc0e785751fbe324a51dc4d10a5a23aa4ffc0551cb611e47e449f780262d6a4d4c66d27061c324b7c057038d078681f81e120d651e24b6ce0305fa37da4b4c2150ae1253e36a876728b923ae023917c915f10648cc4677a832166e7d384d5096d0b9e75f9624806b00d4a848b32806b0b9c56c867717b600d45eb94d111a221e431988af14fe166c4a78bd906e623ac994864517a62f542e095f8929f0b9c56c8677146a2f6a475d0b5082a22bc53f82e715b219dc5ed803517ae5344ac58bc711a2210c41b86330b36148447546778e3e00d45eb88af14fe19dc5ec864712da53ec46d8bd291cf4c0c00f42e785ce16fc01a8bd711ce2f4c2e0896891cf0b9c2df88af01d629fa173c8af14fe0a9c01a8bd7067a0b9c1c8951d0c021d845ec8c6d178e253c1f442e785ce) (q (ReplayFast.packedGroup 6 0x16ee20b809302d205d421695c310620de47f345258c5a09a224bc73b127a14cca89896712e245cc48a41558d76264420b863512ea2704501934f2cde218c6b28a2c81df031402d8055142203bcb628a390a6a27ec29b89db19b2130c4dc40ef80b61dd2062c0550eda1d9c4dc8a550a1e012c0348a3921b2234441b801d00c626241e68d672b7e289202dc05500b6030c287876f0ee6031452280ef0a5227ca077d0d9119a353c4d940c5818a143c29489fb0c6e1b244c490a51371031630c850f21b2234443c95410b8216fc28790d9119a1e049728619018a03bc29282f301d6238c0aa88f285e7017c02e806100c6269c52e89e881df4b9447780eb139903162e085bf21b223343c092e511a2210c1ed890d11c603ac4bb40c38ed2198202dc0550d561dbc3b98a391466186428789ad14ba14a44f7405580b61da402d804b008e015406282f30a2e03bc25b80c3138d03be062851728be239c07742f380b6015406282f3092e16ec7e38f7a8b77012c7dd80451c4a011c73f84b71f92045424989c72c2a0514751449780be018c4f986df09ba1e5c7e442f38ece016a062c9e701870514061405580b60154289851d2606272202ac05b2d8a015402582f3018a3f247dd8d910dfe26b43d18fd0818b015402d85bb0096011c26084b7018a1d9c4ea40c58096011402a8047098212dc4ed84971cfe18647dd8a5d018a396c0be8f7a8b77012c0238e7f091216ec00f897f1f7516ee179845d09125b14b198861109e1d9c51983db0d9e1e5c24c42f39422517c01a85cd1419030e1c9937c80b70154179805b018616ec3ce8dc1241a00d23cec51d142a122402f806309ba32944e045bb81860154179805b0b7628544f1851311d613044e086b1168a3ebc5b58a2d077226322ddc05505e6016c2dd804b2db627544cb806923f61b244e845bb85e6015402d85210096012402388eb215a1bfc36c87030b76431c22986a91ff20c9436686c91249030e02a82f300b6012c02380c328ee278c858835c81870bcc330851d08360114023909b119a42ac0e69377036d016e20d8045008e295402d87b313b61dcc52281cd018606da02dc9b914aa284402d934f2d1a276c36c88650d9a431c481879d125d016e52a85210836012c84d845d119a42ac274813526fa0de43ba805b00d228e2179c05505e627ec025804513721edc50887c1092d0bce17987bb28da26723ddc2f30f7600d43db899c8f7714ec02f804b008e018c4e0899709ba146c7e48e7f09263eea179c05f0096011403186b10f7614ec24b87c11406146c17989c709ba3292179c04b0092011c47586d90dfe1c0c86385bb1fa2114c35489ef1f5623f43d1891d1e0a0bcc7a947c1803a018c1e6946d0f82146c28b89e28f83018c02f853b09ba012c022804713fe05c40b281b68f771eec50a89e728da272484d88cd0f0242e44b947bb8096011402387b7140607340db81350286252c3dd9477138d1eee291958e8f6f011402381cd2c211ece025804728ed1e761bc80ec80ab1dbc02a879c8f4701242d48f088f3b012c0248761142a1aac51f879d1e123eec1ed85a913c63f4437f88ea8f3b145c28989e32c0a280a355c6d71b7903be4ea86df13e501563b7876d0096012400e8045008e018c35d86ab0f3a51b436c88eb218e130437f870308a61aa419283cd00aa46b407787a312320e144ce47a38f4625c41e389ea8f4750941c289148f3b011402580471cfe017c03184dd1f921e743cb8e251f76124c219899712ea271c00481a7106a437a3cec035139225d4365858313cd1e5e4ea84c313651aae28d85230a422724a3689e68cc307744e045cf867a34ba266c04b009218f4a4244c58c42587a24fc51321fd125e7118fcc891b198430843af875e4862205c6bf1922182a1fbc6b92a6d0fce4218913116a11aa1c4c4c316750c86a1c8b3a860718d47af42f58c4218ec28d919b118608fe41b884304533fac112c07d1ebd083622b841923c107d640988d1253d069e28a886311a21eec270417983a215ba0b1c6e711161aaa09dc0130f39044e43188d1116d03f632383892c8d03e690c80eb08161bfc9a340e781a2042ca3a849e8037385400d81771c59006e70a80fd1c1a37fc073801b064237c2073ce7d0162096401e401b808e37dc063802f0222039c17892c51ac203e415d801b0f71039e01780fd1c1a012c71080491c06011c6fb805f00c20d1c15d80e7250a1ebc2498ec31c521c14718401b808e37dc08780fd1c1a012c71080491c06006c7618e3102261c141128e291c0211e424b41138092380c0258e21008e37dc0878ec31c6203f4706800321a20fd409d40fd8092011c6fb896d05ea03f4089820d1be1044e0bc8dd5005a0bd40258e21003a08a411f811307ee0fcc7188e1f2596508c700858703e9044e17a8049008e380c6fb8113034e03346fc81631c2908a60b88e2c82f305e470a40fd8606380407e825f1c2903f615d801b0606380417a8049008e25b470182291bee044c0258e2100063754016848d1be203f43dc8e1504aa00f40578999199a0fcc7188497a80a387a246c2bb2b8d0c0e1608df11c2a05f471642f59c4e012c71080471bee124c714806300be122424b880b1c5d07d60248e0303ae011c6fb896d05ea37c4ae382bb27e61f543f081f485eb0b04106d28701f9) (ReplayFast.packedGroup 6 0x2c0248549026a016c02f81430a5a252c4e3837d101a006202fc00b000e01242a485530356050c296805b00be016c1be8fa28093050c0a280070a1e04d402d8049010a030c4a5958f13f5030e28780c312b61e1c43880ef12aa5a2423584cd121d030e1be890310ca521a042c9e7129a232c50840498016463c1f5816b00d5001e003815f0092064402580451f3e3e4421a8e188093016c0a2814306f2012c024837f06fa243c4a5908100bf47744a3400780b6012c02394e3028a050c1bc800705c2252c25b89470d96254a003d4e3028a04d4005800702d6017c285806b231d017e1bc805b0016012c023805f01da156425b80c30109017e4fd8a35071a2472003c00700be43b4463881510ca016ca4389fb24da25c202fc05f0015001ea71837900b6002c02e8049008a011c031801901ba03b4912962502aa3c347418e2b1db604440038f350cd611420aac52100b503b61bc88cb142225444dc401980b601248de88f325b60dc44fd94c7146a3bfc4f5801919d1037606e805b0a423f6a06ec05b0016012c0238565096e030c04291bd25b623ba061c6cb1131021646589da80b7016c061801680b7005cb07805a80c33c0417e8f4880b7005c2ca800b002e016c2a785490a5a006c4f1405b94aa016c4e08017008a011c3db81b7140604d4b11899080bf017403183eb0895016e0e6801680ab187c106401d84ca05fc737401b8096011c69b40178826002e02580450016018402a8efb002e14cc0258fbd13c60f6c3558a3e802f002c02d80610096011402a8efb0a1e007400b805f0036280c29c848900fa37b44c8861b206a3f3c22b817b2582397202ac00b00aa03744c4862d0d26262202ac0550016016c03080172db603744b840558016016c030801701ba015402580451df6007400d89731b5a3ef421980851f9e1424277898912ce151484e835c810b143c31980450036012430784ed04fa589414189890c32021432740dd8016016c03080170c36011400d804b1df6015420b850f1b5a021406e960c810b18cc38b889d1136224c7f7808503b65344b3690d904220df43f2879281bb002c02d80610096011477d850f002e015402f861b00360124141828704f20de40cf966d1dae234403e811110f237b47bf954104be031697d8ef2803b002c02d8061003a031406e804b008a14a477d40c58016016c0308017003a03140e695090aee15cc170850f06fa10c2062c507018a037602580451322270450196d32429031628380dd0d56031206ec6330a0e1b2421796db2a12252a062c97b216227ba00ec017003a142c2838a55131226e44fd80c505060372062c049008a412451c86c90b05007600b80450096012406296251312186c06e8283209209e451c8379217623447de8879003a550206ec6330096011477d960d0a1e226c7f791d321b224bc7a28a38818b589452a4017818a29142ca8a0d018a291438e8a4d0096011431d851b1df603744f985390d7626044d990a5284a252436684c106f2005c49440dd8a125892062ca4d009601140628a0d1df63e344f9853313aa426c4698783287226ca062c04b008a3bec2968a4d13aa1b2c02580451df614a44f991fb13650186005806107263e62030c3790e3e037468a86470c21017e0238e8080b7002c848405580923c2a00ec5a91e1500669f992bf1425002e02f805d00960074030806300aa143c02d80c50e4a00643ba806900160de40aa8163218223341e687811ace458407689e9156625da0b1c50f02c505561bc804b00d2007403183cd1ace03b42878533049605544e889ad12f643c450d424b93c627044c890f11459055686c928d11a6269c7dc89cc81db285450480351f961ac4393400b80aa016c062801900161c943ba81c1009601a4287801d00c603b429983cd1ace055450a8b27145905560aa803519ee265a0aac6b102aa28242c0897282ab150459389cc81db012c034850f01da05540b1ca031c8627020aac6c90c6e10bc87e894b23fa250a076ca3f13de282434290fd08d5002e02587250eea01a428795c3026a05140a1800b147e563c235400b826a143c02580ef1406257c81d955b126e1b6c69a80ed0e06002a077d58f21b221c44a5401980aa14d43b380550e9e1d54b62871f018a016c287805f00c214dc07786f70e02058c1788347003228cc4f9815513a9006600c801d00c61864238860b05a20b3c1e68d991cce0bca0b1c0550a1e016c06287550ece14dc07786f706561d3cb62805d0096011c031816313ce27cc48e89ef138e151498e90410ce60f6c479894b1cf24b141254163ad8a011c0b18a3313a22824492836f263a1acc47f4163808a011c31c815513aa246c98e88ef0d663af4141838e82ab0f6c31c841b2c664cdc43140ef9a6a03bc494891b123e155c48e40ef8092011c17c4017802e00740768162818b0314077876102aa016c35d921313022934506801d00c6142439989f313660f340a7968d143e1b248bb931682ab016c3b081550d7628541bb863312e6105c3168975006a279cb4181131aca28120aac76100aa143c0aa84970c6a1aec28789750a4a259c4b886690e95149635d921312ea0ddc316861b0b7609a431a82832bf61aac44d88791fde044c86c89ee892f18d435d850f092e186c909837712ea16ec29282832bf6541c43c81131295)))) (q (q (ReplayFast.packedGroup 6 0x17fc861919911a10b9e1bb862d05cd0dce35d8974809b0fa45c184a90aae2e1432484cd009a17cca4d8b7d2a122c741be84970baa178c5bf90bb119a3ffc64d8a6f2bda0dcc99282010e02566417944cd87d22e0c2548557170a18cc44d854f1fde2c748e98808809b54242ab8b8509522c7402695f887d312a42ab8b850c660fa458e84cd14de4b9445d8fef23a6534c56144cd8aae2e141f484cc8aaf155c3968b828aaf23ec01a9303095218645bb85eb18da0c722aac145086513f60a28a30895313f42548b830aaa155a254c4a914de13f45bb9509163a266c2af44a989522c744548b8307d2157e2aa8b848aaf1cec5c244a9a10e13f42aa8b8509521cec5c14555929e2e0227ec4fd26062e1227ecb812a122c741f48554899b52cc58e43e986fa0fa446690bb16fe155c5c084cd09fa2df22abc37d07d2233485d8b7f113a18cc30c94d106962b0a1f4c37d0f02268c8b08a6f16fa577c1f48b808a9f18cc1be889d11361e047f7908b2cda19e42a788512b922e0a2a7c51b0069125e3168873006a0df45c086bb12ea0c7449f88cd1ffe234443c890321e61454026849714de03ac5be949b2a81125e1be896112ca326c8de85f30bfe125a026c37d12c225942df854f16fe1b240268b810b8242345be88d1119a1af442188791ffe1e040758a6f053a4b9464d91bd255e2e0c2ff89752426142c18e80350a2a125a026c54f099a01342aac82d170501361be804c8a9f14945be854f17021a2c5c184fd948613f22a7c52516fa16fc2a78b8314864b7c561454f8dae16fc1be86bb0c8a4b7c2dc8ac3040a0a8c9b888cf11a6201c3c18d1106564464386876f0982578401a45258dae15f227ed1531585133635e84cd16fe1b5c4e944cd86fa42ec466882d1706268caef8a6e896f0f5ca0c90ef114112a67c6831d89520c742668bd109fa12dc53e44fd89520c742668bd1179e5424598837d09df00d426bc9a3119a57d2266c4cd129e2f32266c4a9063a00d427e8bce863b0c7447d8bd0863b12a45e784cd179a1864a848b310c660c7446188bb10f23fbc4de87f315ad0c762548bcf099a2f3418e92e506e229f2266c32717a215d45dd84a9179e542426b8b3089530ddc18ec54f09520c745e744a9899a542459884a915ae14945e88a4319e62f24aef8a7c895312a42928bd109de29f4266950916620df4147932517924a346d18bca899b12a42928bd10aaa2b5c27784cd14f915565e686192a122cc42928bd10c66290c67989bd179229f444d93288a4b23ec254c725095214945e688c3117621ec2aa8bd10ece058ca658bc88aab1554466950916620df485d89bd1796454c56b45558e4a1e042544525806a1554a848b310c920df42928bd08aab00d432487250a4a2f443ba85568a9f153c5e885550abe02e45e7455faa122cc40458a350ac6157456b925309de29f22aac54f17a223942aa950916620df42abcbcd006a155c45d8e05095115562a787750e66153c5e88035179a18cca848b3106fa155414182690126155c418855f15ae4d442f985ff085a2de22afc54f17a25424598837d0ab70e342238f628aaf3fbc68745558c665424598837d16f257ec43c851b03e9153e2a780350aa62f3c2aa87670a49155601a8553179e14940b18bc922c2230c43d94ca8aa71d84702454f8a9e1da4045854d234d153e2858bce89af1c944cd84d714f9150614e837d2d5e5c0a292cbcd09fb18d432383e905be230c141884326060e4c5dd827f0a2e02747af8b7889df534c598899b06522eea26bcbcf099b52cc598837d099a2f2430e9161251a290c46188bb17962b5c43c8fef0dca087c1c6863b054e430c8d084bd2bce4532266c37101d64864a9285bf07962de431095df264a2f3414182f31e42282c3668ad6896f12a445d950906e22cc44de8ad7071a14341be8f6489532f3c9368b78892f18cc86188d30f0610f421b95e12a2a4a2c05593e907ea047c142922a88a3152c2af85630ab605e2225c2a306a1102e06b90a8800f001c2054179800e05e221dc00712d10ca600383288867001c43641d1800e074210ac0070429063e003818e8863001c21d408b800e022a011c007004500560038014885f001c2ef4413800e358a1e6c0070f7d0dbe00384d686bb001cae242ff800e3e1217ec007102d0be60038f72852b001c14a42f3800e3c52170c00705fd073e00381ce8567001c59b424b800e13f2108c0070ed508360038c748393001c0e441fb800e07ea0edc007158106460038cbc82c7001c659415f800e0aca0aac007193d03be00389dc81db001c25440dd800e1cd2061c007192d02f60038c94810b001c6494079800e3242031c0071919017e0038c8a80bb001c643405b800e320a025c00718f1011e00380bc8057001c0154045800e01e200dcf970a7a3e4a004c53b09c6139420c8008803318cc78940178a321d0c55d86048017185cb324007802e001c02e800b000e005c00d804b0032276c4cb805b008a011c28785550a5206d44e383790c76594a025ca3b002d006600b80070016006402280470ad6154c0db40198096189400c404b9b9a005a00dc00b002e012c2a785530a92006a025c007008a011c0db805b0a46005c00585670ad6012c0238fd91d123f1202ec1cd2be10126810874480330174031844a800f001c0248529000e) (q (ReplayFast.packedGroup 6 0xa2c569832d11c2185ca86882085170ddc702876f06ee1c6400b8649071a111c7b18e970c6a4d3c20d834d20f9080e00b83770d76154c5d6861705160a0c26f871d03d2418c10192d10052009425b8ad30db6182c23884bb2e060cac49844bbaa1a1ff225bc32d06f61fe21bac29d1a4a115c38c8c3b174e15e445783c708321ff442588630fda11f424284e720721b1c24781350a1e30142ce832f05160dd41358eeb02ea0b0480f8e331e810dd661d83c71a4a07a49688a1d2e064aa403e832b160e4e7c707432f84d2099404981e9143907e61bb862d0e82154c702876f09be02bc00b864903fe0cbc25b8aa1088e0dd41d6831f0a1e2a9c04d809902ea07e412b86d906de32147198e16896f0cbc1bb8553015e12dc5968a7b0d720ddc702876f09be005c32484470a264d3c18f8861218a07a43fd886b075a5c0c2a182571bf512de197849786ee18b41b9801687a71c0c7bb43ad86ee38143b780170c92111c0ff862d0e3a09a46f1807d1c22028c13883ad04ea54648d643ad8bc61c040e48d3a86e7106431a934f0412218a197c3770aa602bc5438b3d06ee154c702876f17b6013420c862d002e192422386350a2608243fe886310de127c2a1867d063e07a4b8192a91bce0e34571431f86ee18b43a08e05211209ac380817b1c7d0566b378055145214f40ac430b86ee18b42a98b3d16c2077439f429f8a76144c8b140378c3618cc8ec8515129200da149d2df0e020c7a104c879106e186c1d640af86e60a7c14983771c0a1dbc104841b002e534446690ab11a20a8c366837d0c660ddc31680af08ae13846eb851514ea35944578a98815f18cc8ec86cd29a2233c403830b11a221e441b804d006a186c7458427085a1454694928b265657ec1fd80af023e0cbc93a4209853e0dcc1e94037920634a49458209006d121e28a907512050f4e14983771c0a1dbc00b87430c92111c1e9847f954e113629c8f7a87a70df400b848907a6013401a84190c362b7428a8903006e14fc2a1820990ca20e408f83fd09960714272914b041221521e9c01706fa0ddc1e9841da016240a1e9c649088e0df41e9838d159217d444343d386fa3d8a149c377052629cc18e86b90e860d4c702876f172a18b43a080170c660f4c46888cf119a21e43fd8fff193617cc327828304d209940ba81e92e064aa41cd8ac7071a1bba149c3770c5a005c319861b05260f4c468883710f257ec141826901263faa1e9c63307970df44a24293863a0ddc702876f002e18cc546837d145e2fc41498af3082e0f2c46890bb1836087c96f87010b610f2e18e801706ee18b42b28d6518310a4e18e801706ee18b4a68829311a2159460c429f86e60a7c1bb8e050ede005c590863307a6105c1e543d3969a192443788d10f2a0e34223851b2bee4364724846b0e024b7a1e5c31d002e0ddc31691991aca2d3a14fc3770c5a38143b780170c660a7c0268035075f106430d81a7834e20dc43c83ad885a0a8694195fa853f148400b8633053e11ac22b863308361384855883f0b0610f421b86cd07ae0a847a28aae8543186c03e9034853f115c2bd86c921b2429446788cd127224ec532868921560a7c150924b083a1382149c63326e24d4446885ff1ac902e6371941927fa0f4ca588e371b11005e1bb80b9002e20b439684cd2a1230745d18c4517ae100c290844d207108fe0bd9498802f20b41bb855306ee1c742a7855f0526005c0268bed075a240c49f8865119a578c7ff8453244e08fc2f987e920661b64a848b3919362a0c2b492192a4a05ec0798ead07960bca1d6c37906fa43f459c423f97da18ec11f8112857b18ec02440178526157c29d84cd002e40e46c34017802e0a4c1bb8865057a2edc23f8902857b218c31688ae802f0a4c2af82bd0912005c6918556857b0a4c15e83770abe14ec38e83af176e305481c86d910c62184862883710861fec435950916e60eb41788109249a121c55586b9053a51342239317284a18e47af85431ce201f41cb842900a60b1a1d6c2930db20af429d857d075a4c5a243c53b0ab50eb62bd854f05260ddc15e855f176e40e4430950916e6381458c82a30da21a2455582010ad24864a92817b075a168485a43af85260af42af853b099a0ebc23f890310ca361a23fc37906fa43f459443afa0722524432837906fe0df446990fd21b22af4a268822857b31445d4894906f20df487e8b64802f0a4c2af83770912155c81c886511a6122429d82bd18a25a2400b899516150af6702903910ca234c26184890a7618b423f82bd15565a2400b899514bd0af681c886109861c6429d86b923764a241dc80e11e9a365498b86ff0e020af41fb42938abe14ec2668377063a30cc1d78487184a40cc1498bf709861b2c3a488cf119a212423f8a93214e160223fc5692432038423f44878a76133461983af06ee2e6418e855f0c5a125c38b8486875f0de41be90fd16a50a4e1bb853b099a157c2238f7b0db21aec316871d0afa1b64619863b0a76111c18e931721b21b2446888d3009243ac3c184c1096e150c25d84530d520ebc54986b9052623f414e8b52897730cc31d89170c1612ec57c829901ee06c46f391268b0354245a9455f8a36157a2b2c3c710f620dc93d90190851157e29d84cd0a2630ca2abc73b176d153e29d82e6899b142417344978bf2) (ReplayFast.packedGroup 6 0x36396862d015e4b64285958b002e0ddc933800d12160b940f48201006e01e439d80910226335c0b441138c36025c69e927b149621d45728b3f1fde4dc204bc633075e0c72048c73b0c663cbc0b48091063a209c5df40918c6634f45f9965715d101e601b8377015e003482b829905ca080431692d90a161cb4933958b00f202446148be31876302c79785c52345024600b80af0c5a4b64ac5872d06ee19242859267001a0b940f4820120ae0a6401b80790c36242c145829f063a2f142888447089901e6285804d172608ec5698bad173a130c36985790d6a1444a6b9618806f02bc1bb800d05ca08040f49057002e18b496c850b0e5a562c01b804d00f22eb45ce8ba70d6a18d46c88f43098233c203cc0af006e01341bb800d20ae0a641728201002e18b496c850b24ce562c31980790af21ad40488ac9172a1b34ab491d2812302bc01b804d2b1618b496c850b06ee005c933800d1216415c172820100f2185c14c81e901222b1c08988352a19024635a86170af21c5c36684a116424dc446888cf11a621ec45587830b2e11ccaf04079809a2e7c5659173172d00de0578377001a0b94100890b002e18b496c850b24ce562c03c80970292024418e8adb166a10641c08036812302bcac5862d25b2142c1bb9267001a242c172820100f2025c0a480911572082c57a4091802e02bcac5862d25b2142c1bb864924ce0034485905705ca080403c8633012e05240fc86cd2caa2d3c9b888d110f257ec04884471b05052601a8aff18321b342c14097802e01e431980af06ee0034172820103d2242c31692d90a16499cac58097006a0c2c93d837d10ea3fbc86193710be9025e319861b012e0c7420c81a6812f18cc93d83c710fa21a441c889f054210a203cc017015e0ddc00682e5040207a482b890b0c9218b496c850b0e5a499c0fc958b00f2025c18e8091088e34ec70b851304ae3dec0d58180812f005c3168377015e562c96c850b0e5a07e4933800d1216415c17281e90402025c61480b9a4f621f441c95be812f186c14c81e90c92292c5878b6906f6024404b81350302095c2238e16812f1064a81886310ce43b41ac85f904110246354869f03921354a7c840522de393203cc299006a2d846108b07017230ec38d8457115e287409a85790d6a025c3f680930302130436881c929f21774620400d86ee005c057862d24aa4b64285872d24ce562c38e832b001a07a410081f703c601e40a4809105ce198c02d8099063e0a0c156803516c2308458380b918760dec4578135104206040e083a2855b026430d832f055a0c72197c099065e2bf45ab8c290aca0dec41083a30382285a197c0990c360ab60a081810c6a144c156431f813209a2173c0170c6618b405792d90a164954ac583770e3a198c229805b013209a414182e72bf6227c44e889b10d242ac7f795e3063a1e5493d937115e90b9e01a830b05ce1b345798aff0bea2dba185c63316b22d3455b88af11a2474a173c37d211a437c4684091802e02bc316925525b2142c0068079029208040f181f706ee499cac5871d009a0b9c38b866308a6016c04c826901222b245918b9f0d9a203a048c04d01221b345578ac705e70df420e40918e2e01340488ac71642203c5cb40918132145444a88cd215605642708135082a09d40484149a48a052421842e78e3a02bc31692550e5a0ddc00b92d90a1600340fb820103c601e4ac58b9d174e144c5d686170cc6016c04c8269050602645d38141030218d4156c1c11cc10a7eb108a4b012e130c5fd428b8af200d45b08b07180a56f493d86b50e361b4c15194fe84070c748d18bc482d300d411d82030c360a2c20c8b6f02d10a2e6108c1915e61ad42cb91652d11080e01a823b078e080c60c423b8e762e9a101c3c7083205a661d964917f901e631680af25b2142c396958b002e19241bb844708fd0036396862d015e4b6428592552b160aec00b837720860ab415387030e020d14132826b05e602640ba816900f200340858539203d003634f864909120f7c8f7823b088e392c77e8eed03de1f543ed87af001a21fc263811b1da50036752800d1d3d07e6057837703fa07e41a182e483f302bc31692d903fa0ddc0bd826a82b3492c2728419009902bea8480ae817300d461d8a19174d02be1bb8553017202bc1bb81590a165894b5f965f228d056605c80af002e19241bb862d05ce14245ce831d16ae2a5c35c81591852111c18f8635082e07a410487fd25525c0c57e832b075a0e3412b8e6282b3005c32482e70a120c746108b9d06ee18b42c383c70aca212c35d91b317f61b642238f6b28324ff499d83d52962245c8aa40b9815e005c32483770c5a1c7426f86bb1c0a1dbc2a981f902b22f6c0268a8717c626ec4df84190d6e111c31a8513053e082429c886310de122436c849f0a8614fc22981c3038a182c05c8be90b823d0c27d81ed078649d205cc48902ce02e4968917b1dda07b493a415986ee18b42a98e050ede02bc00b815915420dcc53d415986ee154c0fc80af1a4a18b400b820306162cb45b4861b0aca292c197882110960a0c0ac420383f20ddc31687411c0a1dbc00b8649040609a4132817502f63f0c2238f1b1ed6360c725847907a5080e3168377002e02bc702876f0e82154c0fc83751a4a0a0c24b8bad0af2185c101826b02d2))) (q (ReplayFast.packedGroup 6 0xa6ca6c8bef0c3e1064196920b1186230441b87fb1a96109a008c0b9015e1adc0088457078e01ec071847d0982053c20c800d06d6032c81c850f2a0604d485e82af023204da0a5c1cd087504de0068c47039a58d421d40cb878e218c0658837233226c43138c5a823359f400840e386d600341e3861f0832115c2df86b70af21c644258847109221ec41b9199218a230493d92770c06189ca8181e9012604d413190bd21f60a6434f82af0fd609b42dc80e30b821b4458c40e3a172316205cc011015e003402a80b916e9032e2c38865118a2922008c05500f602bc59680110b1a16240068bb90d6e1ca446087fb2552534c569401180aa2cb405786b70022212446081690c3a044a008c6b7001a2ee430e8011001a2ee430e84570d6e121423e8579057e1ca446086890d8e106c0068bb90c3a1ca445d90c511820dac26084570b0e15e438c84df29ca138409a850f091643ec5c9859d1cb23dbc0cb808b0a19015603d80af0d6e032c2c58055117605a402a883100f6032c2c6858b28c1025e0068a5280ab0154057807b0196038c2c6858b0b0e10640d38a492a62230a02ac0af00f6032c07190c5053a1adc2bc871908ae40e43f58097091e015204bc0af00f6032c07186b700aa02bc03d80cb0b16163407190c520721adc006850f0832161c2608427106e230c5248c17012e053c6234097839a15d40c79635012d038e00686b70af22e1422b858d0b1607a45dc872911822124242847d01c60b0420d829d0e32115c3f583fd0e5223043638803218a16fc7fb862909162e4c08c88910c6a144c5db8575174d04665c981350a1e130414e8719069a0464569927f1766576c10283050a26264a08ccd5b021240240518c84819702bc14e807b0b7e1adc2c385790e3204dc2f985ff029643140658b8508ae1fac0068bb91fee1ca428788c10ff60b1419592a915a64b7c1c68bb30b821b3c5db8b93294e004c84240cb8296431409b824f04a217fc2f980af053a1adc2c38a41137e26ec0d38a491186230443d87fb0b2e0b2c16283bd0232077c06580c909cd077e3bd93d2826f161c09b8457009a078c45d81de83c704dc22b804d0c3e10644dd89bf08ca118c057829d00f61adc2bc8719204622440d396ab0e520d5c46081390ff628f41658237023203a43d487e10eee1e442d382f7041d04de057829d0d6e15e438c814b026e1faa0a5c58710ea22ec0a5927b03bf29240d3414b8e5e044a09bc0af053a01ec35b9023026e00345dc861d06a21ca40a588c105f61fec51e41378d8e01ec2bc87190832187c44885a5026e29040d3c00d17dd04de30f87190af21064448862f015e431414e807b0b7e1adc2c38a4909ce33ac46188c1026e04e443d87fb24f6165c16582c5137e2fa41de811901d216e43d4820503be1dda0a5cad3001a2ee430e85bf25be54fc5d940b9878e187c35b8729118620dca31407b80f602e430b80af0d6e052c45d8169801a1ca45dc414b80f602bc05c841b02965424596414b970a43144c5898f0c2e1adc14e800d1772539409b81390e52230c43d8879298a163c0f581ed078a0efc3bc814b0f120a1c3ff414b866a0394303407b80f602e4057800d17de185c35b8729118621e4aa040b9815e1adc05c804d0c3e00345f78729118621eca6281e9009a1ca4461883717da0a3cb5495a482930daca5640b9817201ec5db84df029217ec5dc4149905a2eda05cc07b0171044e0068bb8817302e40068b45177102e62898ba680f702bc35b841900f502be53d80b9150e044c2c38d251186187c85c80af1559044e543861f078e1064a9840b994f62a1c0a78aa0815f2a1c1e384190a1645d40e680970a1e36ca04bc5710982015203cc079012e02bc3969303169202e41c48b71003e5aec5a440b98b5e01e432480b8815f01e42d780af01731d9c3b08b70815f16bc3a7850f012e01e432380af0a621cb45a483f310de0c82057c5af0ec201e45aa80af26062d22057c0970b5e1d543a7850f0c8e468c4318913180e11aa04bc07911f616bc3b08b5e80f316bc3b386d500f2143c92440798daa492403c809726062d1a04bc5af0eaa4c0c03c86470c6a31b459f96c9107e22747af95fb013a0a0c13f409188ce052c003407980f216bc32383930daa1d9c63696470a1e281c9368b5307e6230a03cc8fb0b5e1d9c5ae86d50c8e0e4c6369249169a143c603963306aa11aa01bc54d0a8e085200bc8b5203614fa006c037002e192431680af25b2142c1bb800d02e2111c19e838d1a7500de3168377015e4b64006817b02ca49140b880f30e5a142cac580170e3a09a41358283051a07a410082dd00f2186c04880370c66025c93d88692451025e04b8034806f08040f480b9063a2f6c20c86350a26082401b88630db244cc22982d681230ddc00b80af2b1618b496c850b0e5a0034079817102ca49140bd8269051a09ac0f4820105ba01e40488c3b18520dcc5f14091815e18b496c800d02f60ddc1358201002e142cac5872d01e605c40b2924504d20a340f482dd00f2186c141871d0c66024432786d9113a226c16b90ab1fde114c8e98aff2bc62bd203cc04d00f22b2c5cb8bad22e62e7a03cc04d0506192422386170d6a34ec139826d079a18d43278f43113617047f78bb308d64dc456640378c3657ec44e90ab04060a7c6148f2f2071) (q (ReplayFast.packedGroup 6 0x88c10887cf199a3e2a054c6d92ac202a41ff90651fe64812054c4b508d24fb47bf4095815a02a46f2808f1c29001609080d101063b1c0018f891af641a435f80051f06494c0ad86d90e161c1c16984ad1eea02547bf80a50495001683481210106000c7c48d7b000a3dd421a8f7f1c2a06b441489ab0672039a002c4a7281e00141d9875e8107063474d810d00063e240ca8e1502e207347bf80bf03ae39440648f83023603a43d6806f1bca020c0c441d79aaa5582041c0830f86144c09e4189814e3944064943d1f06394408d87ad10ae03a4ab08ffd28323dd2086c1cd021a129c7ba80031f120654091c4351c2904360918003031a04340858195041201bc07088450396062482f80231a0e503c77d410d832a041470a808180063e2421a80051ee901be0ba8f86800706640014051a8325582001cec70402014429d80811f063dfc08681d7034a06c474d8f69035e049408f80031c2a0e6478f824703c6030402f87d71ee23e2c200803327d21e9403788b11e0208c418b81e11de1020676381d703623da41cc8f1f002a3dfa028c0511d8e075c0d28e9b035e385449681171ca202040ad40519d8e080424484a5095e12c47c18f75023e010c1fa823b1ca200bc1228f4904c2096402884c910aa0ccc9df42619f060fd40218ec7023e14ec7bf83b51e9239440178f830b6603047c582370f1649d43fa95612a4235b42c386490ba109667fd9560848b08ec72884a51f0612bc7ba83f51d8e12240d281b11d363da406483991efe3c7c0f19561258508ee25884ab1af6034416981d6840302a40d78e1483af06c44d5410d87f20ff41fa82011ee23e2c7ba83ff28a616ccad48446812b14f41fa8094816707442b8408f821a189c0478f7503ae00f41308ef1045a02cc40f8ee9088e09147b8410d83ae00f40598d7b04ca08ec7b8810d1f16443c11a808f1dd2111c7ba82459f0614ec0e68ec70162047c56c410d83ae00f4059840f048a56d40e486530a763b1c08680b10736071c7a487cb026204a409287ab1ca255841778e748477101c40f910f0d361664a0341d78166095c7788d53051e09bc7c5881f011e3c047b88f7503ae51f495f9306844b190413a866e841339440b8c1711f0d08061fa83f91eea0eac7b841ef8c9228820f5c013081a159c6a041e3848e101c06087d6818b1034967408186260c5c970906880130a3c223800d2a1207ac0048775010203140f18b7316e20bd43588b3883c70034147820118b618ec28d837d1fa63e64861826d04e2067c0d588cd1e16389c0f18ed71d4e3ffc12b833704123bcc3d28c9b0fb207ba100d26d118620dc3108fcf1fd6024c0f1827104de3e64785837b1efe09540bb816b1de63b5c7538a13258e4f3a0ecc63b0a3610f2062c00d176a2edc594837d0c76146c86188cd0f0249642544081aa1200341418081018a230c45d88791fde07641008b2a83b30764100c6192a29076631a83cb177103160409509001a0a0c0ec82010c6a2ee41be851b1f32430c7e9826d04e2067c4688f0b03c63b5c43c825703860714062865083b3080459540818476227444d883d0c6a08943c08dad1b62186ca84800d082e224c7bf825504b23bcc0f18ded03b20274137808106063c2c3e9851b0faa2dd446d85e4844b08ec44e86351b5a36c430d82251f32105c449834d1efe3a9c0b58fce84770a0cb06422584e2078c12c8f7e84130d347bf8f9904b209c40f1400983d6003414784470506191c981839318da00241048b9b176a2e4420d851308ba18d411295150ca2185428285bf21fe218c89686d51b2a2ec48f591ee844b2e6c44e90ab2c6508263238283082e08246098c310a2e258c8d1845d18aa218c86286dd21f220dc421886b0a8608942f6903500fa10e41eb94e10b7a1c041378dc8844b105c7af843700fa0f5c21691f50c3e313a104c61b0c6a545444e889b114a20cc41e87830412144c112914a84132fe4a1c8bce801331b4981950907760022101d3030c2607e62a2804c8013191c38f8009171e2e6422e85110836107c99886b30b2653ec53b40098c8e1c7c03c86210012466c97181f88013105c31088c31176231441b8843218a408c3c18feb00fa00245fb8517116a10f421c8c2b0bf20f5c8708f4515f1002631094571fd6105cb66888d0a260024b17843d0a8610e49e786390f3e0e9a0fcc67d03f253ec9988a9283f31abc33e9331184907ae14781eb03f22e8c1048a9d04761c7c323820329f61abc61b423b83f20a3c1048a9d041f0dc4105c00d088e1dd47bf4209851e07e45d1950903d63ae400684470d664b8c45d8fef04061dd47bf8c45080618ecb3a909b183a30048e980132b2a2c0a101d30318da3004b168c1c8403593402641f983d60a0c1dd41eb801a0a3c2238283174a310cb06889d215607ac3ba930318da300cb198c1e83d70a0c006828f1886583444d883d2a122d7c7bf825903c6027413883031f32143c1be91a7188d078e73d8dec831f00445f140498a36012433c91e882f3105c31a861b106e210c6c04169866a070c1cf414f8c8a087c7a2868705020f94051815e826f422c864874482331b64b7540e389a205e2065c46f005502e61e49126815f0a3cad2407b851e0e34ad290632bcd01561bd832d29d1004602a8011167a534c008804d00aa2cf403d80af15c6) (ReplayFast.packedGroup 6 0x2b2c17a812b8d622b6a073c4d101cd04a635f92530cca2482092c455116a0f6c261884082471dcc04c870e82430ac4ad1411b88a21dd2088c6d7207d043609495348037006c76440fb8a2e144c5fb4099839a0262056c3ef2b2d02663b980d1088a110c0258215015a17a42eb843b05fe1a4404c40ad8ee603442228443009610ec10a82ff0d2202b41238111013314a404c40ad8ee603442228443009610ec287821501f604340d481af0ee6577409186910a76327472f811b1db23994063913d1d9e02b4311822482371dcc7eb87730a761df406493b102363a1479b8fb3016250641e484931f81046e1fe811b1cd63c944c9941909263ca208dc2350162046c7da410d8ee603ec06884450886012c10a812302420432091c02f006604fc72a941900d104863b980d1088a110c025843b024a06c463890ca821b08543b98fdd042a1dcc0868235046208ac772895d1ded043610a8123193a1dcc06885750a7619240868e0702360484a3f85a31f6e0ff41fd8fb0824700fc6fa4121842a381c64e853b04ba0cc47eb957d2229046e3249419015a09742c38fbf2535043664e8ed91be63ad46fe83fd0156216488a8e992832113a07dc1290ee60734068844508860bfc1258ebb0096085407d810d0875044603487730d2215d422183e70762196a082c105005503ee094835d2a6a03ea086c6410d220bfc4ac8099048e08f40884099a3b604340c1811b0d360264212411b8c8200a49c1828f022357f4af3410d835206ac88340fbabba1402078c2c90aba022c2a3945f0ab213043b9857501f6141c0788c3517de2ee460b84572266472c4308c53109e229c1b68c5881e315d43b984c109b613642ac855d011603ec28380f1021a0a5488940f189824a9436580f1063a01348998861109e12641eb806911f22f9a078d2a509820a5488986750b7e175c39880f0821b2fe437c8bc32396302207dc0fb0aba022c2ba85071ba103ee2ae808b0a8e517c2ba8c170a0e147461a40f1985a312c8e58bb081a303442bb40e7839a14b405940e38ab215840e840d98a9a151c2a4854b01a342440e840ada676548433a40a988da0eda053c0bb0495010e02180411e0d029634b904e812b1c6c84940918e42024200ec6090039023e36c867681070e04637408186924422028c6cd00a101be1c6814e80d715d4071406186e20c7a02cc07101e101461c0909e806f183c0a8400f83020d7c0c5400598a6004461a4003801e02040358003000a42cc01b800f014e01bc6f24005801e029403580031cea001472892c11f0e55847bf85611aa9003e7bf800f0a7601ac7c180031cea0014728808300b23dd40288e15001e14ec0018e75000a3944063808f012a3b1ca4187a9230e018204ac00f0a7601647ba84010b6901660288e15001e14ec0358f83000639d424984351f120164047c06b1f060014728956108f2101c6ab8f8708922c4405f903306be0602041cf89216614f476380bf0105014600780511eea3dfc0358f83000639d424980b70a7601ac0028e51000639d4041c1d725810146007853b11da3dfa007c06b1f0601447ba83f5000a394400780031cea031c4c9405180d60014007805100b3000c73a800525823942007c06b1f06000c73a80051ca2031c087803f0912124c7ba808301d21ebc02c93ef001d01660018e75000a3944063810f010603a43d8885b00d63e0c02c84ce810701ac7c180031cea124c7ba8489000a47acab0406b805a03647bf40618f42379201bc19d1c2900b67bf8005081a00b401b81c100af36dc0c04037a8123b1a016c02d0aa23e1a016c73d00d63ac2002c1710009003e8f58f70800b003c0018e751d8e020c74d802d0a7600149fa82f1006e3e1a016cec7005a020c74d8f8702f637947c18f7f000639d46bd80570912124c7ba947f08021b5c1f3802707660b4c7a4870f073616cc78f4057800603ec73a402d9f0e04ac01680c51efd00b676380031cea059474d84891b521ed40bd911b279e3792007cec7000639d47c4802d0a7614f47bf8f871f0610340b2812b09ba3a6c244911f001e3852016cec71f12015c7c380031cea044401f81651d3605ec6f2802d015a28ac0e3894127ea12243e687cf1eea023c3c680031cea00fc6bd80611f1608dc1768f491de21a0c982408f80c23e2c1fd8f7128ce3dfa030c2f1000639d4382904d00c1015e00190b31f063b1c0018e750222015c6d48e9b010705947c340819d8e001604a8f7e8007000c7c480050102023c7bf8083094e15647ba84351c2a0684054408381063b1c7bf8095000a023c24480810a76000c7c1843b0ae207443738443268e3dc4ab083f9105d023e040808300063e2404781a11c2a10d47bf8f7508020fb406880d98ab23e1a068c43b0ae2074408082170109023e040853b01063b1c0028e5100063e2474d80c91efe025483080a90ab255840c091eb011e048c7ba40a981060612040c0051ca2020c76380a901023a6c0c080c91efe394404a8d571b6e418420695608103020400181a301b2051482f88450eba3dfc510810a815302040418ec700063e2429e8f7f1f0610346c94081800a020c76380031f120424054853d1efe3e0c2068db70102347c70a40a98212040c0418ec7000a394408b802f000600d405484a701023dd470a8f7f012a02dc4148f7d038e))))) (q (q (q (ReplayFast.packedGroup 6 0x80434d41fb8cb21d62003c1b9036e09dc05181e7000d035e39082db01ae0b4c23382fc82eb1bb4b3f40cb80961c0c010833d042a14a437b86ed0e4201d4aec8001296a43a413b9610815b030c98581f725ba410c4e584fe800f1c84065800680eb14a406140718756193a010c07502ea3124636804b00ea05d406180210c120dc4904402180961bb403a8175296e1c840618021000e07ec37b834506864c2c35380250e061c0402383b100e202b21d8c56b076105d602586ed02ea13d410641758a5214d41af819d033e1c841dd910480eb012c3768201077a01d429a819f033a4414006407580961bb4100856302ea1bb4025820100ea523a1dec72118da00341ddc659091905d639083cf088d01d637b86ed009605dc390833d08ce0004279870309be05d47bd8f7700ea39c208dc71524690036006811a8233003408c4005801a0012007c00d001d0ede00696de87670034b1a4081801a02021d8c00d20250ebe0068ec0875b00344e143ab801a14121d3c00d25490e8e0068c0e872f00343884389801a45fa1bbc00d22510dd6006911c86e700346e84363801a44aa1afc00d0ee90d760068c3886b300344fc4357801a27d21aac00d18a50d360068a4e867300344c34333801a2c4a198c00d157d0cbe0068afa864f00345774321801a310a18fc00d183d0c6e0068b48862b00345354313801a2d52187c00d17f10c360068c2c861700345544301801a2c1217dc00d153d0be60068c3e85ef003462342ef801a2c6a176c00d16bd0b9e0068c0285cb00345d242e3801a305a170c00d16e90b5e0068c5885ab003460942c9801a2c5a162c00d189d0afe0068c5a856f00345b842b5801a30d2158c00d18610ab60068c5485430034530429f801a2ab214cc00d15110a2e0068a94850300345524279801a143213ac00d176909ce0068b9a84e30034568426f801a29e2135c00d165509a60068bb084c300344c1425d801a309a12dc00d175509660068c08849b00345b3424b801a2b82122c00d17c108fe0068bea847700345f3422f801a2f0a115c00d1509081e0068b3a82bf00344da404b828a1c8437686f70e02102c02586632a7208bc11585010842108c0af806d040e112481880471c7508ae38086ed00961c84331822f047613b4115423b828a54e4170806d040e11242bf422f801a54e4636877480971bb402584f104570034390967f045d012e11d804b0d521bdc376872108160514061822b0306097c0f3823d0636419c13b81b88457003411d804b028a13fc30780c30d5204b40b981cd045654f43ba8e7300f508ee00687210a6a14a427a869b0ee908de39090cd0ea209ea117c69b023508ae293941303cd00ae15a830106c6108421182b70055012e636800d0dee1bb4390840b0096046c3ba8145039a061203bc3df2e0901d608a84911d2e33446f1404b80961c042bf404b8ee601d4025806d0891012e03a866b0dee012c05b807712ae0c3c186827880ef01d402580bf016e02ec1a086570cd61dcc3b387210dee1c0c17e8077062a08bc13c407788de13ccb1d40758cd61dcc3b386ed0dee1c0403b84071ace01d411592dd046d08ae3908dd309ea0f3a03ac00d040e1dd42038d670cae19ac03a9063045501d632f866b00ea099211bc721079d01d633595a500ea01dc1a3817f1ab6030a053d499221e029c848409f867a027c1b8925e82db14e4825409f813e0b8c11f809f05c6282c0b684dd051e189c32082d482db0cf404f82e3134a1d9c36d86270d7e1c3417e866702da09a204fc33d06e2027a118c7690a5508ae1c6827a844b5454143814e84470cb49d790e0828301bc235405b871a12f410c805b0282028c804414f887a10dc0a7943c8437172c3254217865a3d5a0b8c25b02e20e5c1cd8f1884133f343aa8f94840313c41064127824e1c8a04ac4550d6a02520c8c7e71b1d012631d804880bb0644abb814d09da01720f2cec507363d1a0f1c11d2b2907862e0876510ee002a0ebc51b0f31071e2ba80e681bf01dc06f40198d96148c00c41af807e0bb2068c77301a106a620c84570d6218a439481351186230441b8849085a1f7424041a18db210ca0cac33d03ee0dc417c41898c7624020bdc769148d05c612d8f3f07323c420b2c1dd0099056e0fd84fe82a31afc167860a80e3177403a80710c8a44941e683e1043600aa0a7d51507a2550209fd1a30a222172017c02f230504de2898b56825704dc585813f161a04ac574814f161e18fc3b1824c829f04ac57481371616053c2ba8afe829f04fc586812b15d2581457a8137161614543458b091596079456d413f829e2c3c0958ae9026e2c2c2ba813e829f04ac9818ae8827f04fc57f412b95b6053c58686b10256130c0a891e91595054628b812a829f04dc585868b16121b3c2bd83eb0eda189409592550a1249c456d8a5b15ea2b2c55c86b9053a4732095caff02562bd409b8b0b029e0c9c587414f826e2c2c0a782c91619053e9068ada82572bfc09b8b0b0a0e54e456586950d3a1ce499e8b0d161e04acadc4137826e2c3c0a7872d1619053e0a78137161e14dc574852f15fe151456d414f826e5034587413795b6003458681371176593209bc6331fde053c1bc837d15723d5457a8ca3026e1b2c574414f8c6659b484586cb15d2053cb3a8af4829f146caec8afe827f) (q (ReplayFast.packedGroup 6 0x1be4291909b240223342f7869908aa013206bc26b0d6602b4596863b0d9a035c591851b0eae1d142f8861d11a22c9442195d72ba1035e13580ad165a1b34aec8b2123f6013206ac0ad165a18ec366826b0c3248043ab852101ad033606a8b20807702b4596863b0d9a09ac0668b290c32013435891fb0076480406bcb211646148c06ad5d90df103360568b2d0c7609ac8e988cd0f024584aef8b2480771ac428d803a81771ac402640ada6061be405d8b2104d658e459480ad0ed201342a28b22817709ac98186f908ba03342978b23093e219446280bb1652058c8b08b24819b02eca2f8b28815b09ac0568b21017723ec591826b0c32294402640ad815a220c59140ada34e14c40fc86f881571c340078706801702ac0058a9701130dc4001400b80160dac04480d50005022604482b500162e7431086b30e52230446387fb0f0a02b4a698afc815b0cb4954839d03d20a0c0a44089a8e2002e15a80ad18664b9446087fb118621e443d8b570112093c12885f90be60a7435989fd14020e2400580bb01ae4aa451e8afd066a03fc06a8003002609545fd803d072a479c06480cd0b7e5314614944d185e171caa1845f03bd03361c492df019a30ba07fc0ff056a1934a628283073630a4315877f04ce099437f81731d5d035e15a80ad186602242fc8e0b01760b040f482b5015a30cc97288bb204623044038b570112094414e85bf0efe30a42e08c2f0c8a1b5c96f85b915fa0644102955b217e0c1c182811701ad02ee15a80ad18664b9446087fb16ae02242fc829d0d6602dc1658afd03d202ec07fc5bf25be1dfc8ab8c2e8177382c15a400b856a02b461992e5118621e404485f90be602ec617800b06962bf2005c2b516ae0a7404485f30d6602b400591e718664b9446387851182201c3fd82510bf20cb495480b7217e0e7408b82871c164bec183830501af1b4c95c40bb856a2d5c14e80890be61acc056800b23ce30cc97288c70f0a230440387fb118643ac12885f9071202ec57e832d255202dc85f927f0da20e741848117060e0a1c95c849525f616aa05dc2b516ae0a7404486b3015a002c61992e5118e1e1446087fb049e17e450080bb06560e741cf8a3d058e0a1c08b85c91c1503568a3835e81771b6c15a80ad063a0edc385870f0d7a16fc614968f1739002e5ab80890bf20ad40568c3325ca230c43c81910be60de48728c2f11821feca8a9541072a002c2df8a3d21b630a2056c31d01120ad435985f30e52230c41b85ff017607a40568b9c81971af42f08920815b189c15a96a5015a30a49998d9481770a3c3208627015e09943f1817f185256345ce80ab236902265ab80890ffa204c46190e119362bf415a92e51866035436d8379220e579c147864105760ad40f49063147a1af42f082b3109a0cac4908773049102265ab829d056a1acc1c48879019607a405d8c330c324b9434088c111761fec81192a9147a0b2c64d8afd06560cd41ca80c906f21b6c06b8c2f0c62514432680890b7e170409e8c290f861af43d68709076e03a205dc2b501fe438464d8afd06f202ea07fc2b50d6643b4463872a81972d5c0658c9b21da231c15a92e5186603568b0914e819721e41bc8191019630cc06b8c2f0af6035206bc2b50c3218d487240d5856a18c44ec8b9c819b4a642e340cb856a02eeaf38907173a15ec31c89d8816f0a6c99a40ab863a02ac1db40ad856a16fc2f0888881570ad418e9259118620dc5ce80ab2b7e30a2055cb9d056a3fd418e406d813e0d7a029c013006300c47eb40478c92082a019c0fb183a147460040318a761b6401880f70912045402381c11f9e384c055870f0e0e1afc4c28ff3080211247da80b7018201b401982f1021a014c72f40ab806212242d9803d016256d405b8e2d07323e8c0d580ac808f011c76f853b015616cc7e740ab807a02ac2098fce815b3aac8088824815700c407b91791eba067c7a54047806203dc36c84890e1e1c1c35f89850d1e3fcc76f819d0326011c019c115007e3f747da8e2d1d5600f41fe80330156033411a91ae808f04b408a8047238e0fc420082f101fe1ef442d84cb1c7a05bc7bc4031815a03547438103020e3b7c0188f5d01ea0a4474384890362068c42980ca8063035476f8fd7023e02b47438109020612242939413238e23a477a8f0f007a3f740188041016224d470981b12da902b606a86d91d0e042408186bf0e0e3f5c76f811f1f9e02b402f80bb016e00f46f78e2d07323e8c0d88e13121103567438107020604240cc818d1f9e1b6424480bf015a03d406186950d7a12d41ff80cb9fae3aac72f80c91f6a55f41fc92c281871c2c2098706815b1afc21791d50e15024615b82a3059101de2618d9080430c84158827505aa258c156400f8dee1bb4025809101960084381800f0a6a0dc417e80d712ae062c0c282ab0136018c03b82fe801f012c1b880910196008439086ed040213ac16880d5001e05d41af862703f60992048c02100960cf439086ed0dee0244056820106e2155400080c30d5213cc7d08753203a058416e86fb030105861b895cb2085030e376804b012200840568201291d02b61a1834506e2030c056930b03ee52d48218161030e3194871416182c209b42d096468123032c010804b0dda1c0c1b88215296e024417e42158096032c376835f0e42) (ReplayFast.packedGroup 6 0x8601188fb0066006c358802100961ca445d8fef0122141c0a2959101de426c00d8b4706fa1c9c8298c0c8123006c358872911763fbc84d806706522fda025c023004223ec019801b0c4217b42f9925929a622ec594837d0e8d00860ee88fb00660734025838d0041012e0e685070a5205142b88573081a037c06e4033839a00cc39085070a520514ac895390d2a1a7402581dd016617642b9404b8036496445d8fef2136140c5764033803600cca84804b012207745b9859f01ce3052048cf8d0035012e00d83dd163100ce00d86b118662be4ab685808043006c3588c33176e115c90a85db23be0082011c01b0046496445d8c6d218a008c60e93030066456a011c02316ba006c6228403146a496458188bb1fde42ec61e944d25be30dc2df968f1745008e00d8ba32172230401194d31606283c1c5949d183a2a7422b804b2429008e00d8ba3217222ec7f78023183a31141a4875b26125a24581402386be534c0118b028097046c28792ff1879008e00d800306ce2a7480790b7188900868a694de8037006c1bc81010642008c158816b057e08fc4a48274803702440ae81010642012c01081670a6e3d9c009823f1f3e05dc0be801b033220aa048c091056e0404190804b00460ac415f96a101a505ae981802082bb059c09a8091056e0404190804b00460ac4010815d0a6e062415f415d9ece05ac0ae80131d95059e04882b700420df498182be81230084a6982c902020c8401182b1012214dc15f86cd2d1a08fa048c02102020244981835e81230084a6982c90096401404882be8203059c15b802102021da415f8451009614b4a69838705920dfc7cf4167804204043b482bf06fa012c01182b106520b2444088cd2156059a0d2c52d039a016e1c6805a82cf09d481c823e8203039c010409186fe0e1c7d2404b80460ac401085210a260afc11883208047008423385330122008c0a284470202094c362965d0616012c10b82c88203008429980910046111c0ed409180424c0c15f80230a360c82011d5d90043008c16494d3004204d401182c905aa0adc04882b10a3a106c9ba886310ca234c08082bf0dc20e44a2e86472a5244d40d2829305590406365863b06fa1d32048c1450043008c1648091057e00844bc832080430084156823f05aa145c367812504e9008601082b100460b2404882bf0c8654f2010c0230592024415f86e128ba14ec26f8091057e008c164839100424b7c14985dd02ce0404152804481a74d3c11f4091837a0b543658023059218ec291874d03f2234446788cd1086213c7ff81fb056e034c1c681bb088202741008321039a06d404880f7198e0ac2100c2d50d96148c0de863b0e9a233c42780d3205608fa0fdc02307060b220dec02306fa06f20fcc20505aa008c1648c6b043e0ab20ddc02305920b542ff8c9b06160a9c11f8455093a03dc2e740d380460b2416a83d707b63d1415640918a5206ea011d50905aa008c15f827501220c8428c80d311a2210c31d8417116a10dc11f91e303f1034e15f83210a3243dc15b409184ea008c16a82bf0a460adc1c086d301220c2c06982b106d208fa069c3810a0e05140ad823f058a548c04a88ce81230e0444086d307022334853823e804723ec19082d50046130c11f402380460c8415b82d50562106c369823f111a33640698861055a0f5c04a91f50589008e16a83210a2e0adc38d82f101221b4c0a28535047e008c13a844708aa130caaa81251f920b14156940f23e907e61628d31055906ee0a281ba83a313440e841f7853e08ac1458d2704dd06fe2e0835c837b0b241c182b683370bb41be82f680b70a9c0df81090dce12f402d823d067606f425f84b90142330a097c6970d3e1b0c1b240bf8d7a0012016c1cd005a02fcb6e802d081a02fc0978c71002a066a016c703005a05dc7e7419ba196066caf2414d8ee63d7401e839b1dbe074c0ea8211136d00ae0a6802a83bf19240edc35f1fa5035e19680d7016d06ae28a80cd0d0a2334b6541a3a8321b9c2cd4199a7da008c13c4193a186594c84783e882b714a40ad9538831b1dcc36d811483171af4055870b0bc20d7a0bac8c711aa400a0b9c2970ad905be1048fce826f146c09b40598dae177402c870682c742ac3c0964b093d058626f827882a7186c27b40958af202520a4d17723d647d2096c57f1aae526208ac6bd0d22359c3f185e123021024384848324060b42081c9a3119a4a7c873900281af326c1cf824f0386077a066d0ab0f0233fa056c5ff029d018e0bc886e80771acc3578a688073035c0568b2d007200ecaec851b164500ee01c80ad01fe2cb201cc103015a2cb406b8039165200ec55780cd0d961b2437c846b2b2a41dc8af801307ca08740018063020f1bd40ed4103817609aa066c26b015a2cb40668745119a1e0439540ff8a461be206bcb2104d602b47c68b2c819b02b431d8b2c8073013413580ad165a033437c86b10072426a066c26b0d6202b459695c9118a1e0c45d90c500762abcaba8b212b2a1304af095d9164500ee0568b2d04d600ec23580cd1646146c86c88cd0f02035692c804c819b0134066803b08d602b459690d911a243ac46786cd04d647ec59095d90df20f6c0a9907e819b02b459685210a46033201dc26b0076299435980d516520bc468080ad165a18ec366871501ae))) (q (ReplayFast.packedGroup 6 0x8c13940ab8dae02aa093c19d033e09fa088d5fd0461042e38681111ddd03d619e82a72ac6027a06ec5170df1001e35f8721067a000416c8006817b14a4012c1cd2bb205540128507017a1c840a29539037206dc34a86a90d3a09dc0f380dd296a03d4361856f060a15c206ec1450a0e060c12f8184817b1c8405e8507028a54e434a86a90d3a0374085856f0432049a085c0bd004a08640858305852605ea10cc00f139d03762b98571081a049c1c680dd0432248a066c781019a496418e42fdaa520e3c28785c282df09e4a15816e85d30f6421f41bf837e0be216ec635108621e48fb41638c32058c289961885b700e414e8d3884fb043c13e42d58a6a083a169c3e323dd0b460e9821102450b2e122820713da08aa020c14504f100fe020803f1cd10a26095833304e20784125422d86261dc401c421b9dae389c7408ea70f4e0cda0f8c3b903f503a603e914a819307cc03640b186fa135a013d02321c2093c12885f90be6494444e881d100a0a8c1bd8715065a2f940b480b725520c641ce80b1019208b409e87c30f8e1f143d687d90fe203a40f88289004e086c95c90d100820c12164c0e1026a024c13c8182858b07a400e42bf86b61a8c1b042b784e20cb413742b385160cb4197401babca006a0a6c14d003506360c6801a8197032c00d412d825a006a0b9c1730035045608a801a813f027c00d42b18afe006a053c0a7003502ce32480b2801b192400640998132006a068c0d10035048e091801a815302a400d40f181e2006a157c9c500350466324811881c7192407142ad8c920eda155c84d003502be057801a80f701ec00d42a58822006a14bc57500350a5632488be85271924b0d4291a122006a147d441003509d614a801a847308e400d426d8c925b72135c9d70035099eaee801a84a71f8c00d4037806e006a124c5b700350846108801a80d301a400d423fa21e006a11bd499003508d6aef801a8463579c00d4223ab1a006a10fc6a100350876ac0801a842f274c00d42158d36006a042c0850035083ea2f801a8417504400d4209914e006a100d153003507ee6b3801a83f3457400d41dda2a2006a0edd15f00350746348801a837b441c00d41bb8ba6006a0dac5e100350666324835e832b175c00d41938ece006a0bdc773003505ae333801a82cf199400d415d8cba006a0adc6550035055e320801a829718f400d41438c4e006a09dc623003504a62f4801a824b179c00d410f851e006a080c445003503f633a801a81f70f0c21340ef8c32144c45e40e7853a088a06fc5170249036e29d80da81a70e34174402f821e00ba048c381012102a619e812880eb1da41d9405d8aea0742025c36b00b900ce21080a8805336e41c887690a5e052a010c37f20a9005e28b80168037012c019802100060dc41b58a831672006c0738bc08037006c35980290042266caa98bed23a22b7a025c04b00661da4228802117da006c01485212162006c0a181cd29a643f41b594b3159e0de40c28a7702ea03843598801016d012e0198021167205ec014801b0c7614841be8192806700cc98180290042006c23d8bec806700845e08033003600a45038021095100ce0108034805301d401983490eb600a40108a0f17da5a24466878102ae008400d9245245a2a0a019c03300ea00a4010801b028a2ce402594970a0e2fb40ad84d32ad9012e636820e8067012c03a802100362f0459c8a83133600ca048c805100e3ffc467907b0bf259e2025c021063a00a4aec930306be000c47a802117da006c59c8cf302762a0a014c02900ea008400d804b15be2fb40f994d315062ce41be95d909dd012e010804b15bd00a6014807580420c72014c02115be00a4010803398da2fb2014c02117821d0c014835f001a008400d930900ea2ce44cd8145032a2a0a014c0211782006c00193091672266c1b88a82804705140d040218046006c01086b10066024406980291865034e22b802100361ac439588bb218a127a048c09107221b8417880330042006c92c88c1109e034ca78945d2606143c5fb84c306da30ac7a2829307ae03dc22a849a81a7006c22b80910dc21ac4924850f0836107a048c0330036008492c88bb218a02449a78af88123006c01980230b3e1b5492493030a1e23245fb403398da006c35880210e56008c0198091182a3ee44624091804214ec1af80030a66004c0298177088e3482019c01b00421ac4014c72b11763fbc1be95f4804700a463680228053008c00d86b100661cac45d90c5269e0082013c45526bd008e00d86b10e5622ec86280232a1200849a78b528047006c01086b10a761cac45d8fef06be000c01181350eb602445b9968921b22af498b838d043e01bc32294a1004e00a411b409180360084358872b118a1e0c1c188f50122405460a409180361ac439588bb1fde5a2484d8aec8097119cb2d402380461d6c00d80210a761ac4636872b11763fbc0258b732d12436455e931700de426c5a3404b804214ec636835f02ae008429d84471d4d008e00d80210d62008c5a9872b11763fbc0198c330a3630cc1c3853b2d12436457c931707060abc6af403380360084358872b118a1e0c9818bf701f64052011c01b2c46008435880230e5622ec862924b0a1e145407e8bb68047006c01086b10e5622ec86284e324962d1c28a930316e5) (q (ReplayFast.packedGroup 6 0x20dc35982c7073e070400d82c92d4d00c608480b50481002600480bb004a02fc03c8031003501e697288fb151900c620b863526b2230c460884310f2201cb06828300f223ec54682fd0c8e0e4c9818af304f62fc41bd8030817f002405d80bf2b9223ec7f140bf9186006c4218837083618d430c842d00fa10f4287940c8013186429d942b004a09e4a06850f02de22f41cc80091e5902ee1b880030ed2009413c942b1ef102ae1b8804680c7002401e4025817a31b40238199028a137c0318287004a05fc0be80ab1d4e4bc46f640ab817a50aa012c0bd004902760a284df036606c40cf821a80c700f405e8008809b57cc00d40318da6545a00bc53b00622db400d82e300621304011804d034e005c87882d704120d52026c4c100461bac37a801b034e005c87882d7042e0d52018c2e30036008c0d384c321e2013400b835505ae06ec35e80aa8047007c011803105c6145c00d81a700c650e201cc6bf017d00c601c8023003e00c4233853b03320b842999595285602046909505032e3e62018c01f004614ec0cc80390a7609e401840398072008c29d801f0332011c0bb81eb1f9d00e601c8023003e14ec0cc40398072008c29d811d000500e600f80230a76066401c404d803604fc15a4039804614ec00f8047003e008c29d803900360dc414f804d0e0a0d0496f82d7034e08cc0f084091b320d52026c04d18be07bc3ef404d84aa0a341368fcf1eb23bcc0be82c11cb900e600f801b00460bbc17186d3034e037c87882d721320d52011c635004500a66eb8c688047007c17b80bd056a006c30d802305c6117428e81a70036106444b9038804701d40e3401f8046007c98183912a52143c29a8029063e0b9c22e801b082e1b84323803910c60eb201cd13512260be2014c01b2606007c01195290a6a143c014801b2c1a0a0c32385350a1e50ac093827902de0e6476a40298c36227444d90ab106620f4486830307ae3d1401480e9061d00a68d188b50619008e636801f00520c7c981830f0a2e0cbc01183128053007c98180290a3a144c1734029a60600e418d8029064d00e600d8419003e186c01c83012346191c43186d50726301c16e83328073006c03c8029803e008e1bd816e803f4c0c00f80288037006c011811300724c0c37c4039804600e4172801b0226027429a827300ee013204ec02300720b9400d8113013a145ca158489003e3f24261804c813b008c00d81130326008c00d85af022500e6011801b11f6044a011c0232a1200e2012d42b1f9d008e011801b013a2b4c01280c8813b03242448023003602ec5d3804d24b2130c460884f01ba15141b6809c819302ec37c80c901aa01bc27e827881ab035445d90230046006c569837b0cf61be436c80bb174e0aa4aad88c1117604d43fd80ff173a10cc0268a7b0d62009a07fc0c901760582030c37100c1032637c8023003602ec5d39591173a3eb402640bb8036059402681c70df202ec30c8023003602f447b8b9c8177008c00d80bd173a0a5c37c804d24ba1f4204ec2011765008e02686b1004623ec16a872b117643140fc809d07222b1c9a78ac8813b008c0c981f9041e027429b86f8813b0de40268a27216e00e2012c59f0099008e98186f918da23ec30c8203172a23dc026401baa12006c07f80250652008a00dc09d004a02f401c801b0e860d4c08190c114e623343c09161009a2e5cb268234813b3e3400d402580720df40128039003605d48769687074a2332012c51b004a1be401c801b01762e8485d88cd1346027453a40bb80de008a04ec02303e614845ca4025803600e431d86cb27be0132011c0230072006c0128cf3013a29d41c095f5119a1e0406a801a813b008c01c801b004a33cc04e80bd14e502760118039003600941c086cd05b627940264025804600e452b801b13361be40128ac9052e57649728ac711ae22ea012c0b10035008e01c801b0e860dc4011802515921a140238003158e1c84007805193e203b410a4025804600e400d837d00a201343588c630a1e00947c68ac680a30dc40bd8002804700e400d80bb2ad9006e011837102aa0b9406482712a1200e451b90f3137a206c1bf82a30d9a1a34403814f0672098413782b70042450c0b4839d021e0714102822725fa076c00d8269013a18dc28d82e880470144a59814f00a20324138837f0d9a00e411a825b00461d2446780610df2025402640618286043c13281fd241201840b986d906de042c1108231003606cc0d68c8482171afc12481db032a0bfc085402382aa0b9428a851900450146064827104de0adc0a7815505ca0dfc19c82612a1200e401089bd00a207140e1881b040a055c087839d022205cc11392fd07e2146c2248f7a829f05543a18047019209c4a6888d50f0a23347ff88d110f2210c0aa863305ca0dfc366826106e209bc14d93ff02d20a1c1b58039255e26bc64d85ff0a36053a064c1550e8603240cc94d3071a00e41be8183a8563e62064c0c90d92080413440c9a9a60554172803906fa03241378157071a57a446888cd10863ffc087827f193602742ff81d88193055415382e506e201340648273057e0bcc01c40c986e21d0c064800282ab060c37c80bd04e611740aa80390d9626820aac15529a609c20c1c155065209c20aac0bd04e60dfc36691a9119a237402640238df2) (ReplayFast.packedGroup 6 0xa7447e82e700de0be202cc0590c66008401880092a120c0405e832f06ea0cc4b3a85210836062446888d508ea210c3c28335087a24b41d040598c664ffc010c02100450136369963f05ad008600f80a5017a0e24026950900b20034004802106620c4c18a94d10d9a0a6c22b86b9119e48bc40386c108d6593c12682051a7d0086a848009009a0dd405280bd00b20a1c018801f06ee008415080bf091202e41cd8082817f0a2c14c80bb8a3e07da05cc0590012013401082a129a223543c288d110f21b3400680a5017a0a2c22b83772a120dd400f8633255e17f41cf864b0d5a0cac2df811880430024026950906ea029405e800d0176008405c40bb801a4484004804d00b20ddca848375014a02f414380310736020c05cc32f01671484056c8870035020e31980b901050296026950900b20a1c018801f001a002417b82ed06020bec3198377065a0084041912101710136a848031003e00241c6804d0332066c0c1404d817a0a0c1c68f5b2a120024026802306fa0c4c235841b26720ca418d4023aa120024011404daa12002401180bd05060e347ad950900b20034004804d014a4484189914908d502961459149050101360048283071a3d6c04e80bd0c6a0034194830f06e6013204ec3290745016600494b30046016446794d1006202741ba8301017a59d4197409d803e0dc402380092966008c02c88cf0c6602f404e81a50d960dcc3a2405986e2007c023828300b207341b8838d067a05c204ec0bd2966003400481a5061e0c6c1b9809b80360df4443405990d20dc4a59828300620034004932500460dd402c812b00f21b3422b92b080b300241b8828300364c9435f8031003e00341e3876524f616fc0f482630126026c04e81cd13be06640df805901490276a59800906e2008c1ba93250756006c35f8031003e02740cc81bf076a016602c82fe813b02f420b842b10623fbca68966d01131484197407986ba02f412e407786361dc400d4031801200c41a4802300620df428d90c111a2146c0bc801a8063007c29d8199001a0024a8482e100ee00c4a158fcf0a3613b47e94077803e0024a8482e1001a0c4c22b968d00ee0e14364831b02820cc2033c457090d00c60a2909d1a7a0c6a00fc00926b2007a012c5f70bfe0a741be900d06a100661b982e30a3a002a006c00d001208ac0af8025045e00c401a9509040e008c14e85170c6a1b2c84d907106fa234446688d5255e210c43c8fff0f0a006464d8169050e02b2018c22b004a08bc05e831d08360e9c31a88fb034e1b2c81e88cf2a120b2c99c909904750096012802faa12081a012c0252606069a012c29d0c6a057c1be8025006a146cafa81f520e2233446a884310f23ffc3c28c9b02d217cc2ff8224804b0df4244853b017a073418e841b0a420624b3a8135119e201c0129559049500961be81f510861b34010926911660f22006c00929660034012801f063a092c0d394d10a42234441b8843063a106c00d861b212a0c0a012c0092966081c006824b06f602f401a942b003e008c28d81df033202740c1400d86e20024a59800d063a02f400f8046801b52cc004801f00120dc4001833d249e52cc10381a7008e00340c481cd026a0e340c3825702e1002630c802500620024857831c801302fcae488bb1fde00c4a68802f2966230c43c88370c6a0024012861900ce01e40e68089001a02cc06487950fce4354836812b0bfe3db400d40b386e20cf400d81e52c190226044802e80f302ec0174031805e002401882ad011100c60128009001600bca5980bf2b9222ec81188c310f220dc4608619167a02ac0e683710062000c5588ae3001a489409a81872d52006a018d4b3167a106c8628635034a0d2c5e280b3069e2fa2017c0bf0012009430c80d5001601e40178031006a4cc40b185eb1afa114c2608bc507ae245a018c0d500120094005802f00f202fcae488bb218a00c2059cbc52dea4dd2018d63306522f12017c07905e2009400480d5001602fcae488c310f220dc30c82ad14ba000c287802f226e0474018402f8c32297428788f708ae106c0e680b309820ae400d960d2d4e054c0d48287050a01f4071802f1c4e0f040d68e8080f3002406a80250016037405f95c91176431446088490c6a186406f82ad08ae294452e919d11ee000c287836b00f2073421d808b038e130476f8a8b13c211f415c81171c163af41fd84b280f3298c0058b0715422d84196837b00f1037e012800901aa002c20d80bf2b9222ec86288c10ff6230c43c8619150e26fc57180b701be00d4a8a8cd30a26058c0778287050a13941fe878e81bf02fcae488c10ff603540048a8715c64aa40f48025001600445f186350d7a53bc5f4811b08a64a645e2852d0db2134425a879b29d9037646c89ba81ab009405f80d52b9222ec7f794d1118620dc0048f8d063a5424064801b0a4a56fc09540d58c3242bca6995c911763fbc84d80d5167e01bc23590d90652075a06ad5c911763fbc84d88c310f218d430c837d0e4e57d41a58c1b06522fd2064d5c911763fbca6880c908d6235c57b40c9ab9222ec7f7861921b21c9c2908190817f02fc35786b10c6a00240648371003642c416f8be305064c92064c6b30d62006c8588a86817f1ac4012831c8177002405540b5940e006a03cd2e5118e1e1446087fb1186)))) (q (q (ReplayFast.packedGroup 6 0x534c031402d805a00742448019001201d402e818d0db600e400d892b013900b602e80c70012130c24486ad0d6a027436d802d19b2017a063c00900ba1444261801b239646ec0f8809c818b1abc35980468187137c1d38457045d0306082832281030dd40408062817f0714b1440138012043c0094015802a3ea2006c0150019006600a8018802f005400b4039802a00e205dc015031501b600a806c8017005400540b9802a0642059c01501b502b600a8136800b005400240ab802a063a008c0150021020600a80808153005453140a5802a2ac204fc01506c5025e00a8096813b00541aa409b802a0d3204ac01515c5022600a89be810b00545a54083802a2a2a03fc0150a7101e600a8af080ef00540d34071802a0bba035c01505c5018e00a82e080bf005416b405d802a0ad202dc015053d016600a8a6c80af00545b4404d802a302a023c0151545010e00a8a86808300545f14037802a2cf201ac0151789004e00e8043002634840048035024a36dc0ae819502ae56d47f6800902ae082c69080a900f500d60048013006a099c75d804680270104021800903a2051402694e709aa004c0d08467006e19c43828f7f025e015a026c00916da0a42025d25f054e0bac70d8324808f523c13c4043806a05dc001404184f200d600e80351f9e010422481cb1c2601fc0014041802a00240928401081a3aec814816c806b564497986950d3a3f3c00e8b6d0186384a019c3c700350076004801d006639140304033803a002404f8015006a00cc3589509008230145a0956d15cd010600a803500661ac4a84804100862d82020c03500661ac4021804080670054a8482f703360b9c01983012a460024a8482ed003a00d44678095046a0d72022c15704f900ce00a82e7001254240cd82f7003a0e3410092e105f20814635401d802a00d4a84801d00660bdc17682fb22420b9a019c015003a542401a86b1006601145b08a67156e2d04699837f0d9a11549504045806600d4358801d008255b4573912114b1010600a8035160e167c6024033802a1c5400e8009006a08040228041154230140198c4080831ac41be8041008e1c9a022c015006a1ac4a848b611682010eadc801a803b00540049509006a010c10084fd008a012c00e8b611f1a2d32025c01515423e34546401d806a0024a848043040213f402286b10212012c109801d034607ea025c29d06fa52444d186c9119a59d460d4045802a0bdc176819b05f60be418f829d0d7215ec36495692351010e0049509006a011402182ed06020bec1bb86cd065a1ae4025814529ce41742a0810f0589012e00a80350d721b34a84819b05da55e418f404380360114a848035217222ec7f780430a062ada021c035001242e445d902300960114358837d2ada296409591bd00865a94087813529ce0b1482e404b808a00d435886d90012542435e80470e5222ec7f7821709462adc5ee8b00808f188400d4045802a0024a8482f716c22c1c5508fa906f6007412981e925521fdc3fd90231182267a00ec01505ee3ea400480351876004430e800b028a539c82e801b21720f1c461810f003a21ec8cb4043820633cc2fa404197fe266c54d403f800e1c2201ec04b054900ce14e83f711bd00b60dd826b23d60a3a00ac0090089001e3818001807a00fc016813100120104382801501fa00f4078902d1d1e0fc41238cc3008e1bc413c8fd5000205f401984df048e0744003825505e23b5c4938059062e010c0268e5d022e051c77940599dae249c71c8e5d1d024f8406387b9035e376495b8e8c809b3a7472b92ef1bd1001e1a38151059e13ac0034001801203c474781d10dfa1bc4016870503021a9439b833d09d6000480f403f82fe000a01ecfcf002b011c00481d10dfa1bc4098802d0e0a1034062801509ba00f429d8085067e0d0c11e82431fba3ed476f80010d8600fa020c009026200b4382804700821034062801509ba00f429d8085067e0d0c11e82431fba3ed476f84f9021a00fe01f8e4107f638e4259404180123f3c0788040808f1bc400481310812137408a94b0808b0e4c0fc403183aa0b42011c12509b2048a010c2c30cfe0b3200fc7650035003617182ef21320132004c0232a12011c018801f0012011400682fb062a0a6405e837d01760a2a006c045004200c4006800900b2016c010801f0332018a02dc37d017a016c187801b0d964234468887b119e0dc430d8f210b7e03ac03c927b012a07a4927832e80b70df405e837301590166176831b017a08b2022c047006200340048059008a0c5418982ed039a14b4059805b06e90116004800d0062011c02c837d008a02cc145404580ee0734018829500d60a4c022805d038e1b64004804700b218cc01080f900e23cd444d8fef29a2391404440458182134436c86330042002402f80eb2a1e376c022807105a6226cb28828880ef00c40048047003e02ac17d4059817a119ca7382fb0db20832023c031003e0034004805929a601dc05e82ed0336011c51781e305cd01de02c94d300620034004807706260c7c8908329061d01de02c94d3001a00c40048457010602741b9809b00120034018805929a6115c0418077013b003422b805929a6002404e8141083614840e690d9119a42acb5c84e8813b115c35c837d053a17f4037809c81071ae417683972242) (q (ReplayFast.packedGroup 6 0x9c655802b09da087a013c0810d620bd400d40118006542400d80110025005642f801c8027007463095f511a2233441b87812b7e42e412c40118006007404086b105e9002e15e801c800b000c28d801c800700140089259118a1e0c00194390039000e0018011002a002c009804d000a00cc262801a80270024000800f0e4206d435e80cb02ae013a005c00b0022004c00240158022001400a8013001500560008017000500460018001002200d400a8017ab2a05140834015801200540218011006a542401b80050002003400580ab245a07ec12986bd118207a43fd8a3d065627dc0964015802200d472280028023002400a8001001e001400886b30576000c36d801d0a2e006c80091e90382130408780bb002d0056002801d016a002a008c0010912000c0368042800700240018005003a005435892591182212400880792ce60ee40fd80390255004600a8003008254240048005003a496446087fb109222ec3588715015200442cf84552ce6016489f83b903f6015a008c009000a0074041808525520dec33d91e503d2009c1298011009901060048005002a496445d90231186000c0209509010a0a8c1bd8351028608d41b885ff009a466400d4041800a167ca598009003a001492c88c110921ac4b3983b903f6015c01cd1b3003500560018001012a00d400a8009000a00e43578235008100e60048095000a050ca598371006e554c00581570e42003c30889f101d9005600486d30112001438a801d002a010c14d8039016e4aa40f48253008218748b081ed1186230441b86c108c2006c20b851701f602fc45e4039808600143fd88c12459000ea848005003a000c00584890036188493688c3117620dc86285132d9a004c7f5900102b2047cb1784cb006e071409c938d10a9004e7d6801c8007002400086d9001e051421994e700361824a84800303f637ac05d4003800a49b4463878511821fec46188370c4200547f58093000656fc04a803700aa010a001c0570256015402340018012004c000801d000600e413c80528053001418683af005100fe002801d007a08ac12582452bea18ec196829b224e1adc46792c10ff602da01ec41d000900ee2c28004805b0014189841d040d007ea848080800314cc000803b003e01ec14895cf047d007e00486db0d7a06d401f82ae8003004c0009253003d00060048013005a06c42998001205a00ec36d8caf036a0844079804a8077007c009402d802614cc300801f8012050c0ab8291021e08fc088840f1b6e0774869866c801b0024006817b003a1ba438086f3032a049409486ff02d6059c0ad83710622072407a8dab13520442006c009001a00140bd801d001606d4062872b117643149a780aa802f002410e838d00f605fc306400d8012005c006817b032a06d42df9509005a0c7492c88c3117621ec7f780f5003e128c095402daa12097418683130c6e1b241be908b11a221ec00f831c802f0024006817b003a065400b9509001205ec00e801b01ea00240408cf500c2030a00bd5090355003600485bf036a0654006817b003a1454a8481ab002e0a04235802506fa00a6033823a802f00240ca85bf036a003400485bf02f6007428a90d911a243ac2d6820504620114380812502521bfc0b5816702b6072408880a1035a38d46d5821102fa04ca006c00902f65424006837d062611ac01d81d7115a3d3a006d509003a005c1ab835904ba0c3414583130c6e1b24b5990bb252a1adc14e89af0bfa1a3446688d5255e0ea406788690ff63ffc3c2859106a2021c046800d01ad005e014801721764a342f988cd151e45ac5a74029952202c423540178d9218dc898928d251d003612e830d05161b24a84831300360a741be8d84800b0024016801700be027c2bd800d000a04ec03880770db2094c0fd81b5046a07fc0f4903f00b61ae4a8480630e3648840ab82b1008a114c7f6906506de11da00bc52500090036004802d000a094c0f481fb00d601dc22a8157021e08d402d86b9055640dc10a871300190016a848009005a00f40bd8017000a027c02f81db00d2065483180af230e0ac2002c009005a005c02d8063010200f40bd801d00ee001402e806b0db202740088071065a1adc14d8097013600a422d806501ce326c072881120461fec403881b255245a41cf81ed040a07140ed83090a66051423380f7235e0fc445c84be80cb002403b845b08b2005c02d8063005a00f4002809d0066003c0088071065a050c04b809b04a2093c3bd87c502ae043c1118145027a3a4a014c71b18ce0194014881d102205a464d960b2379017638d802d00e20a6c04e86d308aa130caaa801a807b005c00280bd0012050c01e810f03b900f60048143005a055c11f8291024a5ac200bc009005a52cc01e8075003a018400b403d813a01dc1b8803d00ba002411f8237003616fc0498a22807b0024a5981d100ee018c01e869f0d52083410a403d8012027401986b5005a01c4151871b06e21afc2bc895700d61b4c3f780e120ae0d14053403980fe004a016c0770012006c016803900d6023c00e8f5100be052c01e8016811f02f40164039805a0514069402d818e002402e802d00d600e422b80c900b6001435c829d03f6094c0da83b903d2042400d808f0a1e44cc8dd886109821fec86e8b5a819300b4722806a818f) (ReplayFast.packedGroup 4 0x20dc4218fff06a217cc2fc851b0451004e01580028023001436c8003003a00440098003003a0df428d95f5019a2332009c009000600740098f8d015a18ec06688cd21b2474c23582011569004e00286d900060074008c533003649b446188430a3618ec024935709820f5c9ad40058012004c00d800500060074008830f045e25241be95090635004600d800500060074008831d18fe0df40174013aa1200140018f8d063a496445d8fef0026005485d8b3f17ea28d41008ae4802700240028003003a02e41be820101665b2a002c01b2a12004c002802724da22ec7f78003014a00aeafa801c804f002400086db001e1c841c68121037a085405184210181004e002822f0026000400780090e420dc4028401380125424001801d0a320014009820706fa07d41008843116a08ea009c0092a12000c00e8519000a020400a88d1119e233442188071ffe081c115824b0896593c2fc820522b20112002c01b000a00460018c61003900160048001000a1b6c0078721002207ec05d8deb042900460028003003a004c28d82590d62466c45d8fef20464c240084013828a00140018fe500260df41c1831a80235a1c5a140058012009c00881fb077204ec0018149003600147c088d1106e210c31d8f5f00fa10a2013c009002204ec001801d06f2))) (q (ReplayFast.packedGroup 3 0x24001800b0022004c0078001001a001436c801d051657d44668201071a00a418e86c91bae0ac411c81bd08a6589c47684768027003c0058011000a1224001801d072e004c145832f056625f4366809124d218ec0e189af257209449a840138012000c0058011072e003c0028489003a00fc01e82530456092c0f486cd137a0cb404892690fee4b04010400f803a0044005802d0022002c18980050006007400f806f08d65b5c103400b8022001424480030002007426f800f002e051429994e70102006c20a8013062a0cc4366832d0536146c31d800b1d2a25f48938fe9023e5852009c3770006007400988d1119a) (q (ReplayFast.packedGroup 2 0xa5c06880990246002c05e8d5301b2000c002400b8002002406880990246354c0a6400580323b82001c0090002008c0e7808a8003542400180051c8a0002001c0090002018400240018006003c1be80110002002c01d822a8017002c0088013001e002400e8003072e0094100838d00521b2468681bc8003) (ReplayFast.packedGroup 1 0x240008297000200240018023000a001c0788275029900160048001024600140808210800b0004004803101a1000e00084db001200040e9807302f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38984 : (runProg 6 (evenMask 217) (s38984,get4 s38984 0) p38984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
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
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h40 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s38984 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z908 86),Z4647,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1851 68),Z5798,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z6958 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3784,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R Z5376 u106 106),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨(R Z2159 u46 46),Z6018,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2920 57),(R (R Z7282 u40 40) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4298,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨Z2346,(R Z6346 u64 64),Z2346,Z2346⟩,⟨(R u124 Z3096 124),(R (R Z7596 u30 30) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4500 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1566,(R (R Z5668 u102 102) u106 106),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6578 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R (R Z7759 u30 30) u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4685,Z967,Z967⟩,⟨(R u117 Z1914 117),Z5822,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z7021 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3829,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u57 Z1245 57),Z5402,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,Z6094,Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R (R Z7384 u40 40) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4346,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,(R Z5524 u102 102),Z1389,Z1389⟩,⟨(R u39 Z2415 39),Z6406,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4564 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5688 u102 102),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z6650 u64 64),Z2611,Z2611⟩,⟨Z3382,(R Z7792 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4713,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u39 Z2003 39),Z5846,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7087,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z5430,Z1302,Z1302⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z7445 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4382 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u124 Z1430 124),Z5552,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6470 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3209,(R Z7689 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4588 u106 106),Z758,Z758⟩,⟨Z1723,(R Z5757 u106 106),Z1723,Z1723⟩,⟨Z2667,(R Z6693 u46 46),Z2667,Z2667⟩,⟨Z3443,(R Z7828 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1121 86),Z5325,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2099 57),Z5954,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2900,Z7191,Z2900,Z2900⟩⟩,⟨⟨Z440,Z4254,Z440,Z440⟩,⟨Z1330,(R Z5471 u106 106),Z1330,Z1330⟩,⟨(R Z2316 u46 46),Z6262,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3038 121),(R Z7487 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4473 u102 102) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u85 85),Z5571,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2495,(R Z6520 u46 46),Z2495,Z2495⟩,⟨(R u124 Z3291 124),(R Z7733 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4619,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5777 u106 106),Z1794,Z1794⟩,⟨(R u124 Z2703 124),(R Z6838 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u23 23),Z4656,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1859 68),Z5805,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z6981 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3794,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5388,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z7291 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4310,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1364,Z5494,Z1364,Z1364⟩,⟨(R u78 Z2384 78),Z6358,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3100 124),(R Z7620 u40 40),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4508 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1594 87),(R Z5673 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2572,Z6602,Z2572,Z2572⟩,⟨Z3351,(R (R Z7767 u30 30) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5827,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2784 117),(R Z7030 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5413,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7392 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4356,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1393,(R Z5528 u102 102),Z1393,Z1393⟩,⟨(R u79 Z2431 79),Z6422,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7669 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4569 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u1 Z1674 1),(R Z5694 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z6662 u40 40),Z2623,Z2623⟩,⟨Z3412,(R Z7799 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4718,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5853,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2859,(R Z7124 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1312,(R Z5447 u102 102),Z1312,Z1312⟩,⟨Z2264,Z6190,Z2264,Z2264⟩,⟨(R u57 Z3010 57),(R Z7455 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4389,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,Z5557,Z1447,Z1447⟩,⟨Z2482,(R Z6489 u64 64),Z2482,Z2482⟩,⟨(R Z3234 u64 64),(R (R Z7696 u30 30) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4596,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1736,(R Z5762 u106 106),Z1736,Z1736⟩,⟨Z2673,Z6702,Z2673,Z2673⟩,⟨Z3469,(R Z7834 u40 40),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 (R Z1126 u85 85) 86),Z5334,(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z7226 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z462 u14 14),(R Z4275 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1337,Z5475,Z1337,Z1337⟩,⟨Z2321,Z6294,Z2321,Z2321⟩,⟨(R u124 Z3083 124),Z7514,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4477 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1533,Z5576,Z1533,Z1533⟩,⟨Z2499,(R Z6534 u30 30),Z2499,Z2499⟩,⟨(R u124 Z3296 124),(R (R Z7740 u30 30) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z864,Z4626,Z864,Z864⟩,⟨(R Z1814 u103 103),(R Z5782 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2710 124),(R Z6862 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u23 23),Z4668,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1864 68),Z5810,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R (R Z6995 u30 30) u40 40),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z225 u85 85),Z3801,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u87 Z1215 87),Z5392,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u121 Z2931 121),(R Z7342 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4321 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z5499,Z1372,Z1372⟩,⟨Z2402,Z6374,Z2402,Z2402⟩,⟨(R u124 Z3104 124),(R Z7633 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4512 u102 102),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1598 79),(R Z5678 u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2582,Z6618,Z2582,Z2582⟩,⟨Z3357,(R Z7778 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5833,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2807 53),(R Z7036 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R Z5421 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z6130 u30 30),Z2234,Z2234⟩,⟨(R u57 Z2952 57),(R Z7424 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4365,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1400 32),(R Z5543 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2439,Z6442,Z2439,Z2439⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7677 u40 40) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4574 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1698 65),(R Z5700 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R Z6671 u40 40) u64 64),Z2649,Z2649⟩,⟨Z3420,(R Z7808 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z4730,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2082 u102 102),Z5859,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z7136 u30 30) u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5452 u102 102),Z1316,Z1316⟩,⟨(R u124 Z2274 124),(R Z6210 u40 40),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),(R Z7470 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4404,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1469 u30 30),Z5561,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,(R Z6494 u30 30),Z2486,Z2486⟩,⟨Z3245,(R Z7708 u46 46),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z793 79),Z4604,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1762 u106 106),(R Z5767 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2692 u60 60),(R Z6712 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3477,(R Z7840 u40 40),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3762,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1163 87),(R Z5354 u102 102),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2131 u106 106),Z5986,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2908,(R (R Z7251 u30 30) u40 40),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),Z4281,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,Z5480,Z1341,Z1341⟩,⟨Z2326,(R Z6310 u30 30),Z2326,Z2326⟩,⟨(R u124 Z3088 124),(R (R Z7530 u30 30) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4484 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5582,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2503,(R Z6550 u30 30),Z2503,Z2503⟩,⟨Z3304,(R (R Z7747 u30 30) u64 64),Z3304,Z3304⟩⟩,⟨⟨(R Z887 u22 22),Z4634,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,Z5789,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z6900 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z954 87),Z4674,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1879 53),Z5817,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7005 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3823,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1235,Z5397,Z1235,Z1235⟩,⟨Z2210,(R Z6078 u40 40),Z2210,Z2210⟩,⟨(R u121 Z2935 121),(R (R Z7358 u30 30) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4332 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7643 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4557 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1614 32),(R Z5683 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,(R Z6630 u40 40),Z2602,Z2602⟩,⟨Z3375,(R (R Z7786 u40 40) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4704,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5841,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R Z7052 u64 64),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1282,Z5425,Z1282,Z1282⟩,⟨Z2238,(R Z6154 u46 46),Z2238,Z2238⟩,⟨(R u57 Z2956 57),(R Z7434 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z619,(R Z4373 u102 102),Z619,Z619⟩,⟨Z1422,(R Z5547 u106 106),Z1422,Z1422⟩,⟨(R Z2448 u103 103),(R Z6454 u30 30),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3205,(R (R Z7684 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z754 79),(R Z4584 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z5707 u102 102),Z1712,Z1712⟩,⟨Z2661,Z6682,Z2661,Z2661⟩,⟨Z3427,(R (R Z7819 u40 40) u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),Z5320,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2091 57),Z5868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2894,(R (R Z7159 u40 40) u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z424 65),(R Z3934 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5466 u106 106),Z1325,Z1325⟩,⟨(R u124 Z2285 124),Z6226,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7479 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4414,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z5566,Z1473,Z1473⟩,⟨Z2491,(R Z6510 u40 40),Z2491,Z2491⟩,⟨Z3259,(R (R Z7722 u40 40) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u39 Z1771 39),(R Z5772 u106 106),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2698,(R Z6805 u64 64),Z2698,Z2698⟩,⟨Z3491,(R Z7847 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3778,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),(R Z5361 u102 102),(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R Z7272 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4292,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1347,Z5484,Z1347,Z1347⟩,⟨Z2336,(R Z6326 u40 40),Z2336,Z2336⟩,⟨(R u124 Z3092 124),(R Z7577 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4493 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1553,(R (R Z5664 u102 102) u106 106),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6566 u30 30) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R (R (R Z7755 u30 30) u40 40) u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u86 Z897 86),Z4643,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1833 4),Z5794,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z6931 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z4648,Z914,Z914⟩,⟨(R u68 Z1853 68),Z5800,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6970 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5378 u106 106),Z1182,Z1182⟩,⟨Z2160,Z6022,Z2160,Z2160⟩,⟨(R u57 Z2921 57),(R Z7287 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4305,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1361,Z5490,Z1361,Z1361⟩,⟨Z2347,(R Z6348 u64 64),Z2347,Z2347⟩,⟨(R u124 Z3097 124),(R Z7599 u40 40),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4505 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1590 87),(R (R Z5670 u102 102) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6582,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,(R (R Z7762 u30 30) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4686,Z970,Z970⟩,⟨(R u117 Z1917 117),Z5823,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R (R Z7023 u40 40) u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3830,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 Z1248 57),Z5407,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z6098 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R Z7385 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4350,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1390,(R Z5525 u102 102),Z1390,Z1390⟩,⟨(R u39 Z2418 39),(R Z6410 u30 30),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4566 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5689 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z6652 u64 64),Z2613,Z2613⟩,⟨Z3384,(R (R Z7793 u46 46) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4714,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2073,Z5848,Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z7107,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨(R Z1309 u30 30),(R (R Z5444 u102 102) u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2243,Z6178,Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R (R Z7447 u30 30) u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4384 u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u124 Z1435 124),Z5553,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6474,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3211,(R (R Z7691 u30 30) u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u32 Z777 32),Z4589,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1724,(R Z5759 u106 106),Z1724,Z1724⟩,⟨Z2669,(R Z6694 u46 46),Z2669,Z2669⟩,⟨Z3445,(R (R Z7829 u46 46) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5326,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨(R u57 Z2100 57),Z5958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2901,Z7197,Z2901,Z2901⟩⟩,⟨⟨Z450,(R Z4268 u102 102),Z450,Z450⟩,⟨Z1331,(R Z5472 u106 106),Z1331,Z1331⟩,⟨(R Z2318 u46 46),(R Z6270 u40 40),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7506 u40 40),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4474 u102 102) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1499 u85 85),Z5572,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2496,Z6526,Z2496,Z2496⟩,⟨Z3292,(R (R Z7735 u30 30) u40 40),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R Z5778 u106 106),Z1799,Z1799⟩,⟨(R u124 Z2706 124),(R (R Z6842 u30 30) u40 40),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u23 23),Z4658,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z6986 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3795,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5389,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2190,Z6046,Z2190,Z2190⟩,⟨(R u57 Z2928 57),Z7296,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z543,Z4311,Z543,Z543⟩,⟨Z1367,Z5495,Z1367,Z1367⟩,⟨(R u78 Z2390 78),(R Z6362 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3101 124),(R (R Z7622 u40 40) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4509 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u79 Z1595 79),(R Z5674 u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2573,(R Z6606 u40 40),Z2573,Z2573⟩,⟨Z3352,(R (R Z7768 u30 30) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4691,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1947 u40 40),Z5828,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7031 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z5414,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z6118,Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4361,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,(R Z5530 u102 102),Z1394,Z1394⟩,⟨Z2433,(R Z6426 u40 40),Z2433,Z2433⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7672 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4570 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1689 65),(R Z5696 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6666 u40 40),Z2634,Z2634⟩,⟨Z3413,(R (R Z7804 u40 40) u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3712,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4719,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z5855,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7131 u30 30) u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3881,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1313 u30 30),(R Z5448 u102 102),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2266 u60 60),(R Z6194 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3011 57),(R Z7457 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4392,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1458,Z5558,Z1458,Z1458⟩,⟨Z2483,(R Z6490 u64 64),Z2483,Z2483⟩,⟨(R Z3235 u64 64),(R Z7699 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4598,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1741,(R Z5763 u106 106),Z1741,Z1741⟩,⟨Z2678,(R Z6706 u64 64),Z2678,Z2678⟩,⟨Z3470,(R (R Z7836 u40 40) u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3758,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 (R Z1127 u85 85) 86),Z5338,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,(R Z7234 u46 46),Z2905,Z2905⟩⟩,⟨⟨Z464,(R Z4276 u106 106),Z464,Z464⟩,⟨Z1338,Z5476,Z1338,Z1338⟩,⟨Z2322,Z6298,Z2322,Z2322⟩,⟨(R u124 Z3084 124),(R Z7523 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4478 u102 102),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5577,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2500,(R Z6538 u30 30),Z2500,Z2500⟩,⟨Z3298,(R (R Z7742 u30 30) u40 40),Z3298,Z3298⟩⟩,⟨⟨Z873,Z4628,Z873,Z873⟩,⟨Z1815,(R Z5784 u106 106),Z1815,Z1815⟩,⟨Z2715,(R (R Z6870 u40 40) u46 46),Z2715,Z2715⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z948 87),Z4670,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1865,Z5812,Z1865,Z1865⟩,⟨(R u117 (R Z2752 u85 85) 117),(R (R Z6997 u30 30) u46 46),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩⟩,⟨⟨Z228,Z3803,Z228,Z228⟩,⟨(R u87 Z1218 87),Z5393,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2198,(R Z6062 u30 30),Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z7345,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4322 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R u39 Z2403 39),(R Z6378 u40 40),(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨Z3105,(R Z7637 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z735 79),(R Z4553 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5679 u102 102),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2583,Z6622,Z2583,Z2583⟩,⟨Z3359,(R Z7782 u40 40),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u39 Z1990 39),Z5834,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u53 Z2808 53),Z7038,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5422,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z7428 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,Z4366,Z595,Z595⟩,⟨(R u32 Z1405 32),(R Z5544 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u79 Z2440 79),(R Z6446 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3198,(R Z7681 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),(R Z4576 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1700 65),(R Z5701 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R (R Z6672 u40 40) u64 64),Z2658,Z2658⟩,⟨Z3422,(R Z7813 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1044 u22 22) u23 23),Z4731,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R (R Z2885 u40 40) u64 64),Z7142,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5453 u102 102),Z1317,Z1317⟩,⟨Z2275,Z6214,Z2275,Z2275⟩,⟨(R u57 Z3015 57),(R Z7474 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4406,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1470 u30 30),Z5562,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2488,Z6498,Z2488,Z2488⟩,⟨Z3246,Z7715,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z797 78),Z4606,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5768 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2693,(R Z6725 u40 40),Z2693,Z2693⟩,⟨Z3483,(R (R Z7841 u40 40) u64 64),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1164 87),(R Z5355 u102 102),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2138,(R Z5990 u30 30),Z2138,Z2138⟩,⟨Z2909,(R (R Z7253 u30 30) u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z478 78),Z4284,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1343,Z5481,Z1343,Z1343⟩,⟨Z2328,Z6314,Z2328,Z2328⟩,⟨(R u124 Z3089 124),(R (R Z7556 u40 40) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4488 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 Z1544 86),Z5583,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2504,(R (R Z6554 u30 30) u46 46),Z2504,Z2504⟩,⟨(R u124 Z3307 124),(R (R Z7750 u30 30) u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z888,Z4636,Z888,Z888⟩,⟨(R u4 Z1822 4),Z5790,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6902,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z956 87),Z4676,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z5818,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2756 53),(R Z7008 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3826,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1239 57),Z5398,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2211,Z6082,Z2211,Z2211⟩,⟨(R u121 Z2936 121),(R (R Z7361 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4336,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨(R u39 Z2409 39),(R Z6398 u64 64),(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7646 u30 30) u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4558 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1623 32),(R Z5685 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3376,(R Z7787 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3679,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4705,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5842,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u53 (R u39 Z2820 39) 53),Z7071,(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5426,Z1288,Z1288⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7440 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4375 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1423,(R Z5549 u106 106),Z1423,Z1423⟩,⟨Z2454,Z6458,Z2454,Z2454⟩,⟨Z3206,(R Z7686 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z755 79),(R Z4585 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1717,(R Z5753 u106 106),Z1717,Z1717⟩,⟨Z2663,(R Z6686 u64 64),Z2663,Z2663⟩,⟨Z3428,(R Z7820 u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1117 86),Z5321,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2093 57),Z5871,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2895,(R Z7160 u40 40),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),(R Z3935 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z5467 u106 106),Z1326,Z1326⟩,⟨(R u124 Z2287 124),(R Z6232 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7483 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4416,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u85 85),Z5567,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2492,(R Z6517 u46 46),Z2492,Z2492⟩,⟨Z3260,(R Z7723 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z823 1),Z4616,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u39 Z1782 39),(R Z5773 u106 106),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2699,(R Z6823 u40 40),Z2699,Z2699⟩,⟨Z3493,(R (R Z7850 u46 46) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3780,Z175,Z175⟩,⟨(R u87 (R Z1177 u85 85) 87),(R Z5362 u102 102),(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2156,(R Z6006 u40 40),Z2156,Z2156⟩,⟨(R u57 Z2916 57),(R Z7274 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4293,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1348,Z5486,Z1348,Z1348⟩,⟨Z2342,Z6330,Z2342,Z2342⟩,⟨(R u124 Z3093 124),(R Z7582 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4496 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1554 32),(R (R Z5665 u102 102) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6568 u30 30) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,(R (R Z7756 u30 30) u40 40),Z3323,Z3323⟩⟩,⟨⟨Z899,Z4644,Z899,Z899⟩,⟨(R u4 Z1834 4),Z5795,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z6940 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z4652,Z917,Z917⟩,⟨(R u68 Z1854 68),Z5801,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z6976 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3789,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u32 Z1200 32),(R Z5380 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7288 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4306,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1362,Z5492,Z1362,Z1362⟩,⟨Z2377,Z6350,Z2377,Z2377⟩,⟨(R u124 Z3098 124),Z7615,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4506 u102 102),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u79 Z1591 79),(R (R Z5671 u102 102) u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3339,(R (R Z7763 u30 30) u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4688,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5824,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2781 117),(R Z7024 u40 40),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z3831,Z334,Z334⟩,⟨(R u57 Z1250 57),Z5410,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2222,(R Z6100 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R Z7386 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4352,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1391,(R Z5526 u102 102),Z1391,Z1391⟩,⟨Z2428,Z6414,Z2428,Z2428⟩,⟨Z3158,(R Z7663 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z744 79),(R Z4567 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5691 u102 102),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2618,(R Z6654 u40 40),Z2618,Z2618⟩,⟨Z3385,(R Z7795 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4716,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2076,Z5849,Z2076,Z2076⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7112 u40 40),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R Z1310 u30 30),(R Z5445 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨(R u121 Z2981 121),(R (R Z7449 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4385,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u124 Z1436 124),Z5554,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6478 u46 46),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7692 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4590,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1726,(R Z5760 u106 106),Z1726,Z1726⟩,⟨Z2670,(R (R Z6698 u46 46) u64 64),Z2670,Z2670⟩,⟨Z3446,(R Z7831 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 (R Z1124 u85 85) 86),(R Z5328 u102 102),(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2902,(R Z7198 u46 46),Z2902,Z2902⟩⟩,⟨⟨Z456,(R Z4273 u106 106),Z456,Z456⟩,⟨Z1335,Z5473,Z1335,Z1335⟩,⟨(R Z2319 u46 46),(R Z6278 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3040 121),(R Z7508 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4475 u102 102) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 Z1531 86),Z5573,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2497,(R Z6530 u64 64),Z2497,Z2497⟩,⟨Z3293,(R (R Z7737 u30 30) u46 46),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z851 65),Z4622,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5779 u106 106),Z1805,Z1805⟩,⟨(R u124 Z2707 124),(R (R Z6847 u30 30) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,Z4660,Z941,Z941⟩,⟨(R u68 Z1862 68),Z5807,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R Z6991 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z5390,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u57 Z2929 57),(R Z7319 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,Z4314,Z546,Z546⟩,⟨Z1368,Z5497,Z1368,Z1368⟩,⟨(R (R Z2395 u102 102) u106 106),Z6366,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3102 124),(R Z7627 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4510 u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5675 u102 102),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2576,Z6610,Z2576,Z2576⟩,⟨Z3353,(R Z7772 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5830,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7033 u46 46) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3839,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5417,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨Z2946,Z7399,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),Z4362,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),(R Z5531 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2434 79),Z6430,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7674 u40 40) u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4572 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1692 65),(R Z5697 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R (R Z6669 u40 40) u64 64),Z2635,Z2635⟩,⟨Z3415,(R Z7805 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3713,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1018,Z4720,Z1018,Z1018⟩,⟨(R (R Z2080 u102 102) u103 103),Z5856,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2881 u64 64),(R Z7132 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1314 u30 30),(R Z5449 u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2267 u60 60),Z6202,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3012 57),(R Z7460 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4396,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z5559,Z1461,Z1461⟩,⟨Z2484,(R Z6491 u64 64),Z2484,Z2484⟩,⟨Z3237,(R Z7701 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4600,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5764 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),(R Z6708 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3471,(R (R Z7837 u40 40) u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1160 87),Z5339,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2906,(R Z7237 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z466 u14 14),Z4277,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1339,Z5477,Z1339,Z1339⟩,⟨Z2323,Z6302,Z2323,Z2323⟩,⟨(R u124 Z3085 124),(R (R Z7525 u30 30) u40 40),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4479 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1535 86),Z5579,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2501,(R Z6542 u30 30),Z2501,Z2501⟩,⟨(R u124 Z3301 124),(R Z7743 u30 30),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z879,Z4629,Z879,Z879⟩,⟨(R Z1816 u103 103),(R Z5785 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),(R (R Z6873 u40 40) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z950 87),Z4672,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨Z2753,(R (R Z7000 u30 30) u64 64),Z2753,Z2753⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3806,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1221 86),Z5395,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨(R u121 Z2933 121),Z7350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4324 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1374,Z5502,Z1374,Z1374⟩,⟨Z2404,Z6382,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7639 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4554 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1611 32),(R Z5680 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2584,(R Z6626 u64 64),Z2584,Z2584⟩,⟨Z3372,(R (R Z7783 u40 40) u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4701,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u39 Z1995 39),Z5837,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 (R u39 Z2809 39) 53),Z7042,(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3861,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5423,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z6146 u40 40),Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R Z7430 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,Z4367,Z599,Z599⟩,⟨(R u32 Z1406 32),(R Z5545 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u79 Z2443 79),(R Z6448 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3199,(R Z7682 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),(R Z4581 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1703 65),(R Z5703 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z6674 u46 46),Z2659,Z2659⟩,⟨Z3424,(R (R Z7814 u46 46) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1113 86),Z4732,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2890,(R Z7148 u46 46),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,(R Z5464 u106 106),Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z6218 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7475 u40 40) u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4408,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1471 u30 30),Z5564,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2489,Z6502,Z2489,Z2489⟩,⟨Z3247,(R (R Z7719 u40 40) u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z799 78),Z4608,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5769 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u124 Z2694 124),(R Z6730 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3488,(R (R Z7842 u40 40) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1165 87),(R Z5356 u102 102),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2145,Z5994,Z2145,Z2145⟩,⟨Z2910,(R (R Z7256 u30 30) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z490 u106 106),Z4290,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1344,Z5482,Z1344,Z1344⟩,⟨Z2332,Z6318,Z2332,Z2332⟩,⟨(R u124 Z3090 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4489 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1545 78),Z5586,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2505,(R Z6558 u30 30),Z2505,Z2505⟩,⟨(R Z3314 u96 96),(R (R Z7753 u30 30) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R Z890 u22 22),Z4641,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1827 4),Z5791,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z6913 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z4678,Z958,Z958⟩,⟨(R u53 Z1888 53),Z5819,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),(R Z7010 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨(R u57 Z1242 57),Z5399,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,(R Z6086 u46 46),Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R Z7376 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4340,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1387,(R (R Z5522 u102 102) u106 106),Z1387,Z1387⟩,⟨(R u39 Z2412 39),(R Z6400 u64 64),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4560 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5686 u102 102),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,(R Z6638 u46 46),Z2608,Z2608⟩,⟨Z3378,Z7788,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5843,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u117 Z2833 117),Z7077,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5427,Z1291,Z1291⟩,⟨Z2240,(R Z6168 u64 64),Z2240,Z2240⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7443 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4376 u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 Z1424 124),(R Z5550 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2461,Z6462,Z2461,Z2461⟩,⟨Z3207,(R Z7687 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z756 79),(R Z4586 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1718,(R Z5754 u106 106),Z1718,Z1718⟩,⟨Z2665,(R Z6688 u64 64),Z2665,Z2665⟩,⟨Z3430,(R (R Z7822 u40 40) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1118 86),Z5322,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2095 57),(R Z5915 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,(R (R Z7162 u40 40) u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z3942,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R Z5468 u106 106),Z1328,Z1328⟩,⟨(R Z2290 u106 106),Z6246,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7484 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4418,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1496,Z5568,Z1496,Z1496⟩,⟨Z2493,(R Z6518 u46 46),Z2493,Z2493⟩,⟨Z3261,(R (R Z7729 u46 46) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z828 1),Z4617,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1789,(R Z5774 u106 106),Z1789,Z1789⟩,⟨(R u124 Z2700 124),(R Z6828 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3495,(R (R Z7851 u46 46) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3782,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R Z5374 u106 106),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨(R Z2157 u46 46),Z6010,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2917 57),(R (R Z7279 u40 40) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4294,Z517,Z517⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨Z2344,(R Z6334 u46 46),Z2344,Z2344⟩,⟨(R u124 Z3094 124),(R (R Z7591 u30 30) u40 40),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4497 u102 102),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1557 32),(R (R Z5666 u102 102) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6570,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,(R (R Z7757 u30 30) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u86 Z901 86),Z4645,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1838 4),Z5796,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6942 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z4653,Z926,Z926⟩,⟨(R u68 Z1857 68),Z5802,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z6978 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3793,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1202 32),(R Z5381 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2162 u46 46),Z6034,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2926 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4309,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1363,Z5493,Z1363,Z1363⟩,⟨(R u78 Z2378 78),Z6354,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3099 124),(R Z7617 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4507 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5672 u102 102),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2560,(R Z6600 u64 64),Z2560,Z2560⟩,⟨Z3341,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4689,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5826,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7026 u40 40) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),Z5411,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R (R Z7387 u40 40) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4354,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1392,(R Z5527 u102 102),Z1392,Z1392⟩,⟨Z2430,Z6418,Z2430,Z2430⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7666 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4568 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u1 Z1663 1),(R Z5692 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R (R Z6658 u40 40) u46 46),Z2620,Z2620⟩,⟨Z3386,(R Z7797 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4717,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5852,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7117 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),(R Z5446 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2255,Z6186,Z2255,Z2255⟩,⟨Z2999,(R (R Z7452 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),Z5555,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2481,Z6486,Z2481,Z2481⟩,⟨(R Z3233 u64 64),(R (R Z7693 u30 30) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4592,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1729,(R Z5761 u106 106),Z1729,Z1729⟩,⟨Z2672,(R (R Z6700 u46 46) u64 64),Z2672,Z2672⟩,⟨Z3447,(R (R Z7833 u40 40) u46 46),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z5333,(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨(R u121 Z2121 121),Z5966,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,(R Z7221 u40 40),Z2903,Z2903⟩⟩,⟨⟨(R Z461 u14 14),(R Z4274 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1336,Z5474,Z1336,Z1336⟩,⟨(R Z2320 u46 46),Z6286,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3041 121),(R Z7511 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4476 u102 102) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),Z5575,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2498,(R Z6532 u64 64),Z2498,Z2498⟩,⟨(R u124 Z3295 124),(R Z7738 u30 30),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z859 u85 85),Z4624,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1813 u103 103),(R Z5781 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2709 124),(R Z6859 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u23 23),Z4666,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1863 68),Z5809,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R Z6993 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3800,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5391,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨(R u121 Z2930 121),(R Z7337 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4316,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1369,Z5498,Z1369,Z1369⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨(R u124 Z3103 124),(R (R Z7629 u46 46) u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4511 u102 102),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u87 Z1597 87),(R Z5676 u102 102),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2581,(R Z6614 u46 46),Z2581,Z2581⟩,⟨Z3355,Z7773,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4693,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),Z5831,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z7035 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3840,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R Z5419 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R u57 Z2951 57),(R Z7410 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4364,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1399 32),(R Z5542 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u79 Z2437 79),(R Z6434 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7675 u40 40),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4573 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1694 65),(R Z5698 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z6670 u40 40) u64 64),Z2639,Z2639⟩,⟨Z3417,(R Z7806 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),Z4729,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2081 u103 103),Z5858,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7133 u30 30) u46 46),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z3883,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1315,(R Z5450 u102 102),Z1315,Z1315⟩,⟨(R Z2268 u60 60),Z6206,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3013 57),(R Z7464 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4402,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1464,Z5560,Z1464,Z1464⟩,⟨Z2485,(R Z6492 u64 64),Z2485,Z2485⟩,⟨Z3243,(R Z7704 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u79 Z791 79),Z4602,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1761 u102 102),(R Z5766 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2691 u60 60),(R Z6710 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3472,(R (R (R Z7839 u40 40) u46 46) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3761,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1161 87),(R (R Z5353 u102 102) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2128 121),Z5982,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2907,(R Z7242 u40 40),Z2907,Z2907⟩⟩,⟨⟨Z469,Z4280,Z469,Z469⟩,⟨Z1340,Z5479,Z1340,Z1340⟩,⟨Z2325,Z6306,Z2325,Z2325⟩,⟨(R u124 Z3086 124),(R (R Z7527 u30 30) u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4480 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),Z5580,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2502,(R (R Z6546 u30 30) u40 40),Z2502,Z2502⟩,⟨(R u124 Z3302 124),(R (R Z7744 u30 30) u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z885 u22 22),Z4632,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1817 u103 103),(R Z5788 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,Z4673,Z952,Z952⟩,⟨(R u53 (R u39 Z1874 39) 53),Z5816,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2754 53),(R Z7003 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 Z257 86),Z3808,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u86 Z1224 86),Z5396,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R (R Z7356 u30 30) u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4330 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,Z5504,Z1375,Z1375⟩,⟨(R u39 Z2406 39),(R Z6386 u46 46),(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4556 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1612 32),(R Z5681 u102 102),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,(R Z6628 u64 64),Z2585,Z2585⟩,⟨Z3373,(R Z7784 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4702,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5839,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u53 Z2817 53),Z7048,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z7433 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4368,Z618,Z618⟩,⟨(R Z1418 u60 60),(R Z5546 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u79 Z2446 79),Z6450,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3200,(R Z7683 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),(R Z4582 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1706,(R Z5704 u102 102),Z1706,Z1706⟩,⟨Z2660,Z6678,Z2660,Z2660⟩,⟨Z3425,(R Z7816 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1114 86),(R Z5315 u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2089 57),Z5865,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2893,(R Z7151 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z422 65),(R Z3926 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5465 u106 106),Z1322,Z1322⟩,⟨(R u124 Z2278 124),Z6222,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7478 u40 40) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4413,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1472 u30 30),Z5565,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2490,Z6506,Z2490,Z2490⟩,⟨Z3258,(R Z7720 u40 40),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z814 1),Z4613,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5770 u106 106),Z1765,Z1765⟩,⟨(R u124 Z2697 124),(R Z6787 u40 40),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3489,(R (R Z7845 u46 46) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3776,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),(R Z5359 u102 102),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2150,Z5998,Z2150,Z2150⟩,⟨Z2911,(R Z7259 u40 40),Z2911,Z2911⟩⟩,⟨⟨Z493,Z4291,Z493,Z493⟩,⟨Z1346,Z5483,Z1346,Z1346⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨(R u124 Z3091 124),(R Z7574 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4492 u102 102),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5663 u102 102) u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2506,(R Z6562 u30 30),Z2506,Z2506⟩,⟨Z3317,(R (R Z7754 u30 30) u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u86 Z895 86),Z4642,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1828 4),Z5792,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6916 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z961 87),Z4680,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1891 53),Z5821,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2759 53),(R Z7015 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3828,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1244 57),Z5401,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z7377 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4344,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1388,(R Z5523 u102 102),Z1388,Z1388⟩,⟨Z2413,Z6402,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7651 u30 30) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4562 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5687 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2610,Z6642,Z2610,Z2610⟩,⟨Z3380,(R Z7791 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4708,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5845,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u117 Z2834 117),(R Z7078 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,Z5429,Z1296,Z1296⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7444 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4381 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u124 Z1429 124),Z5551,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6466,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3208,(R Z7688 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),(R Z4587 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1720,(R Z5755 u106 106),Z1720,Z1720⟩,⟨Z2666,(R Z6690 u46 46),Z2666,Z2666⟩,⟨Z3441,(R Z7823 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1119 86),Z5323,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2097 57),Z5935,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2899,(R (R Z7169 u46 46) u64 64),Z2899,Z2899⟩⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,⟨Z1329,(R Z5469 u106 106),Z1329,Z1329⟩,⟨Z2295,(R Z6254 u30 30),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R (R Z7485 u46 46) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4420,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1497 u85 85),Z5570,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2494,(R Z6519 u46 46),Z2494,Z2494⟩,⟨Z3263,(R Z7731 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z833,Z4618,Z833,Z833⟩,⟨Z1793,(R Z5775 u106 106),Z1793,Z1793⟩,⟨(R u124 Z2701 124),Z6831,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3783,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 (R Z1179 u85 85) 87),(R Z5375 u106 106),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨(R Z2158 u46 46),(R Z6014 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7280 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4296,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨(R u124 Z3095 124),(R (R Z7593 u30 30) u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4498 u102 102),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1560 32),(R (R Z5667 u102 102) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6574,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,(R (R (R Z7758 u30 30) u40 40) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z903 86),Z4646,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1848 68),Z5797,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6945 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38984 ok38984)
