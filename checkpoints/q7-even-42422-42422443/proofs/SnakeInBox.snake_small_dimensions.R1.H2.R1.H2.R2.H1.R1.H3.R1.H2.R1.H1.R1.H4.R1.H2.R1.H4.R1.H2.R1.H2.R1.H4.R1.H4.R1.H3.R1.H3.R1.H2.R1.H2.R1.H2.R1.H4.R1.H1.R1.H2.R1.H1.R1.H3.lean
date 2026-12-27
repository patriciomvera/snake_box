import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34361 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 8265123228703135580212) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 104464342319116) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 91270471270436) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 837769595174993974) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 9298140900131284402234) (lf 7583703087) (lf 7583703087)) (node (lf 6241689621) (lf 7674566188674247294990) (lf 6241689621) (lf 6241689621)) (node (lf 16980549813) (lf 14765506652) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 1135024762902249558) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 9372081016405773746266) (lf 105015777091763) (lf 105015777091763)) (node (lf 139103322218715) (lf 8560117993903508357140) (lf 139103322218715) (lf 139103322218715)) (lf 3244301)) (node (node (lf 6509830169) (lf 8412535048407959912494) (lf 6509830169) (lf 6509830169)) (node (lf 140200551866551) (lf 15235055652) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003056068993060733092) (lf 7231844337501482516506) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663))) (node (node (node (lf 1597603) (lf 98965106622469) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 9372080995515052818484) (lf 3959775267) (lf 3959775267)) (node (lf 120960239354052) (lf 11811553292) (lf 120960239354052) (lf 120960239354052)) (node (lf 1144046262788341934) (lf 891817190964641830) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783705509597364358) (lf 1135007170581987382) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959873587) (lf 9372080998813587701818) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 8117360104038119899150) (lf 122610110881943) (lf 122610110881943)) (node (lf 15571026104) (lf 999920077514702928) (lf 15571026104) (lf 15571026104))) (node (node (lf 5973155865) (lf 1026943869269082208) (lf 5973155865) (lf 5973155865)) (node (lf 3825655861) (lf 9298240003512342544486) (lf 3825655861) (lf 3825655861)) (node (lf 139653010940122) (lf 127553281785876) (lf 139653010940122) (lf 139653010940122)) (lf 3162395)) (node (node (lf 12013854883) (lf 1080959575597367342) (lf 12013854883) (lf 12013854883)) (node (lf 175925618933792) (lf 15235219512) (lf 175925618933792) (lf 175925618933792)) (node (lf 1908841) (lf 14899429402) (lf 1908841) (lf 1908841)) (lf 3539287))) (node (node (node (lf 1237127) (lf 1008901983103090734) (lf 1237127) (lf 1237127)) (node (lf 12617859236) (lf 9298122883533751631926) (lf 12617859236) (lf 12617859236)) (node (lf 53331750412305) (lf 13959299084) (lf 53331750412305) (lf 53331750412305)) (node (lf 958563) (lf 127555160834096) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1035930177802911802) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 1080990361923141710) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438467608) (lf 999907978457432078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 114852565098911132447113276)) (node (node (lf 10404369013426299748362) (lf 1135032459349426276) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11585104750433446281258) (lf 16845488142) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025179345) (lf 999887088273063958) (lf 123710025179345) (lf 123710025179345)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 8855464071760653877294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576645) (lf 15235334214) (lf 15369576645) (lf 15369576645)) (node (lf 16175145189) (lf 8560118000500578123808) (lf 16175145189) (lf 16175145189)) (lf 3514795))) (node (node (node (lf 1253521) (lf 963869285229969460) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 9372080996614564446262) (lf 97318524477583) (lf 97318524477583)) (node (lf 745555) (lf 7305586271203111387150) (lf 745555) (lf 745555)) (node (lf 2056371) (lf 107764756545596) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 125353386082382) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 9298239994716249522262) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 5903651739295679725588) (lf 122610379350171) (lf 122610379350171)) (lf 140204511576254)) (node (node (lf 14832607381) (lf 1144046255204073477) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 1022405086678351898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 7969876227838769135638) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 127005875364007) (lf 8043618184630142189620) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 882783596853706764) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 999907979665391648) (lf 614443) (lf 614443)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 8486511179185817124916) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 972865486348091404) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 101166076067876) (lf 8523735143) (lf 8523735143))) (node (node (lf 147335430619140) (lf 981884783251111990) (lf 147335430619140) (lf 147335430619140)) (node (lf 11879702697) (lf 8855446063959214129210) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262308438036) (lf 87970459942926) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8523800631) (lf 8560181070686570725444) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198214) (lf 1026940570734198874) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091735) (lf 9371972933313251541088) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 103364025614356) (lf 16980353243) (lf 16980353243)) (lf 3162383)) (node (node (lf 6509830169) (lf 7896044228741662457902) (lf 6509830169) (lf 6509830169)) (node (lf 1144019321196298414) (lf 124807321796646) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273252903) (lf 91269800181786) (lf 57731273252903) (lf 57731273252903)) (lf 3457359))) (node (node (node (lf 172037) (lf 138547391594503) (lf 172037) (lf 172037)) (node (lf 1532075) (lf 8486340043499488362550) (lf 1532075) (lf 1532075)) (node (lf 14765654212) (lf 882808885621522444) (lf 14765654212) (lf 14765654212)) (node (lf 13577312605488510992432) (lf 114360350015526) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 1144014369366392839) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 1008926169741606990) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 855787292823355406) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 120960775323736) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 1080987063388209157) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 90168208162828) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 855768601662275606) (lf 53332555800657) (lf 53332555800657)) (lf 3522847)) (node (node (lf 55528894308389) (lf 8855401021365870575662) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 1130512370738184252) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 6789149504627947126816) (lf 62129454243913) (lf 62129454243913)) (lf 3293529))) (node (node (node (lf 598033) (lf 1035923580733145134) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 9298140897932261146678) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 1818636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 8560172056890246201400) (lf 974931) (lf 974931))) (node (node (lf 936845490254913678) (lf 1080966174210916410) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 93091568025198314593337364) (lf 1144052852273938510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 8117540248023215046670) (lf 14564384921) (lf 14564384921)) (lf 1139548161054572732)) (node (node (lf 14698111115) (lf 1144039658738401380) (lf 14698111115) (lf 14698111115)) (node (lf 11585104749883086422042) (lf 882786899080019988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961569) (lf 7305658333195195957270) (lf 123709890961569) (lf 123709890961569)) (lf 3309873)) (node (node (lf 56628540153895) (lf 9298194936729743179822) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 15235481688) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175145129) (lf 999902482107170848) (lf 16175145129) (lf 16175145129)) (lf 3424613))) (node (node (node (lf 1646745) (lf 1008905281503756340) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 1035930175722340410) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 6493947546356924235790) (lf 14430134467) (lf 14430134467)) (node (lf 1126034062429536434) (lf 118759872987196) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3556974613) (lf 131950455947342) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 8486511200076538052698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 7231844334202947633172) (lf 122610245001371) (lf 122610245001371)) (lf 3416479)) (node (node (lf 120958896783508) (lf 1144052852743716988) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723570860085) (lf 16845586458) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 7969930271034297679894) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 8486322024707362447494) (lf 8855274923874838855732) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436416069) (lf 720657306387382284) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 999913477223612448) (lf 1958091) (lf 1958091)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 8855464075059188760628) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 10737680396) (lf 1794251) (lf 1794251)) (node (lf 8523735087) (lf 8560172045895129923620) (lf 8523735087) (lf 8523735087))) (node (node (lf 5301739535) (lf 1026920779524898870) (lf 5301739535) (lf 5301739535)) (node (lf 132503030849681) (lf 8855464078357723643962) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 855775198195269646) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443580633) (lf 127556503011396) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797335) (lf 1080983766262743130) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 9298240000213807661152) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 8560172037099036901396) (lf 2072797) (lf 2072797)) (lf 3227925)) (node (node (lf 123156108083344) (lf 8486340039101441851438) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094107697) (lf 15235072038) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563297027211302) (lf 101165404979226) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342673))) (node (node (node (lf 1351813) (lf 837765197128482862) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 981884780365332534) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 12616957964) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507191877809) (lf 103365904662576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 963872583899070522) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1026943867054456910) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 936853185627815950) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056411) (lf 127558113624156) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 1135030260460388448) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 127558583386124) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401323098192) (lf 84672461881366) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260709)) (node (node (lf 10773348927599102173188) (lf 8855419035764380090414) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14161633475) (lf 16845865020) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960214593576) (lf 8560036935707285307424) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473755))) (node (node (node (lf 1187975) (lf 1135002772669693998) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013457958) (lf 9298167919530025418806) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16175079633) (lf 855765302590472206) (lf 16175079633) (lf 16175079633)) (node (lf 679987) (lf 8560280143281303289912) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1135009369739460666) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 8855446079352376918102) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 120955809267726) (lf 1794139) (lf 1794139)) (lf 1720444884832141422)) (node (node (lf 12684894363) (lf 1080990363466727526) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648923) (lf 15234924564) (lf 103916399648923) (lf 103916399648923)) (node (lf 8302034753247350751392) (lf 96767089967126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3506485)) (node (node (lf 88858040197222780681601030) (lf 819754093462863924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1859806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007725) (lf 990896382364319776) (lf 1007725) (lf 1007725)) (lf 3457383))) (node (node (node (lf 1006739467) (lf 1035926879268028468) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 8486466146488078221370) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 84671925010446) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 13154893892) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 981902375437156438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 8855464095949909688410) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 87970862596116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 2214780943) (lf 810743595673223214) (lf 2214780943) (lf 2214780943)) (node (lf 1548475) (lf 15235022880) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280612) (lf 999917874599100438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 3288670247) (lf 1008905279020580916) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 9932275724) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 118757993938976) (lf 2056395) (lf 2056395)) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9298194940028278063156) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 1044925280483049484) (lf 14027415749) (lf 14027415749)) (node (lf 16175194287) (lf 855785095410679846) (lf 16175194287) (lf 16175194287))) (node (node (lf 81605370723237347941498886) (lf 1080963973643681797) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9298194943326812946490) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 6936768483318561112078) (lf 122610110882003) (lf 122610110882003)) (node (lf 16376463576) (lf 120959567364166) (lf 16376463576) (lf 16376463576))) (node (node (lf 3825410069) (lf 1144034160575987717) (lf 3825410069) (lf 3825410069)) (node (lf 828762948696850582) (lf 9371981942711529554020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 140202699612375) (lf 118757188632596) (lf 140202699612375) (lf 140202699612375)) (lf 3211543)) (node (node (lf 11208532131) (lf 963865983540903982) (lf 11208532131) (lf 11208532131)) (node (lf 1441184869865881632) (lf 15235153968) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1071984270166999206) (lf 108861986488346) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408215))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 188423) (lf 188423)) (node (lf 12684976293) (lf 1080963973643878454) (lf 12684976293) (lf 12684976293)) (node (lf 1712209) (lf 972886377069330444) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 114361021104176) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 1008908580038639674) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 1144037459110920270) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 12751847438) (lf 6510288983) (lf 6510288983)) (lf 68726792364093)) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1022405085873045518) (lf 12416622745) (lf 12416622745)) (node (lf 12986944727638820388896) (lf 6789122477532624715798) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309863)) (node (node (lf 12148088997) (lf 8486511175887282241582) (lf 12148088997) (lf 12148088997)) (node (lf 6778593349) (lf 2056382) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404873) (lf 7231952427191074488352) (lf 132506789404873) (lf 132506789404873)) (lf 3375457))) (node (node (node (lf 1187973) (lf 819754097288069172) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 8855473083357955145782) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353681) (lf 5903633721598635327502) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007251) (lf 990896384243367996) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 117656804573262) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 9298185951520720978006) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584816600607743361050) (lf 5903633724897170210836) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832141422)) (node (node (lf 14832607387) (lf 1144040758115811430) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150620029098) (lf 124807321665558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 891817189890899990) (lf 827491) (lf 827491)) (lf 3506487)) (node (node (lf 127005875314855) (lf 8486322028001467220020) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 720654007852449804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7969876233336327274528) (lf 909387) (lf 909387)) (lf 3228009))) (node (node (node (lf 10403045515) (lf 1135006071204577332) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 8265123232001670463546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241853509) (lf 6789122473134578204686) (lf 6241853509) (lf 6241853509)) (node (lf 2072821) (lf 13960200272) (lf 2072821) (lf 2072821))) (node (node (lf 3691175955) (lf 1026938371710943318) (lf 3691175955) (lf 3691175955)) (node (lf 11437233557518980268054) (lf 9298194960918998990938) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 68725987057755) (lf 8560027921910960783380) (lf 68725987057755) (lf 68725987057755)) (lf 3293449)) (node (node (lf 157232310435854) (lf 8855247898978539700270) (lf 157232310435854) (lf 157232310435854)) (node (lf 16980091061) (lf 1022418281489170468) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 14899396630) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 3825541157) (lf 8043744285419708792884) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 10066509836) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 14899478560) (lf 7584194661) (lf 7584194661)) (lf 3506547))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 8855419039062914973748) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 882793492458504204) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 96768029491236) (lf 8523751535) (lf 8523751535))) (node (node (lf 909820593553129611) (lf 837769595309211702) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7583703081) (lf 9371927876426256826426) (lf 7583703081) (lf 7583703081)) (node (lf 7852302357) (lf 7969714093854136991758) (lf 7852302357) (lf 7852302357)) (node (lf 16443547829) (lf 1818814) (lf 16443547829) (lf 16443547829))) (node (node (lf 819738705199775878) (lf 1144031962157006934) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957927) (lf 8486529217773582450784) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 101165002326036) (lf 15101305051) (lf 15101305051)) (lf 3260685)) (node (node (lf 270353) (lf 8855256906177794457646) (lf 270353) (lf 270353)) (node (lf 140200551866543) (lf 16845668388) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099004218327990436) (lf 7969714100451206758426) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 100064618266629) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 837769591484006454) (lf 3959775243) (lf 3959775243)) (node (lf 13960298692) (lf 882806686598234124) (lf 13960298692) (lf 13960298692)) (node (lf 1974385) (lf 936853187238428710) (lf 1974385) (lf 1974385))) (node (node (lf 95667176464518) (lf 1135007170716205110) (lf 95667176464518) (lf 95667176464518)) (node (lf 12282405043) (lf 1008923970718318670) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 999895883829346318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 120960238452816) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 1026943869403299936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813353) (lf 9372026979807314968678) (lf 31339772813353) (lf 31339772813353)) (node (lf 139653010940118) (lf 6493947550754970746902) (lf 139653010940118) (lf 139653010940118)) (lf 3408159)) (node (node (lf 8338730055520019054755) (lf 1135002771931119662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441184869865881632) (lf 16845832248) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 127553684439066) (lf 62129454243941) (lf 62129454243941)) (lf 3211609))) (node (node (node (lf 1368199) (lf 1026916381478387758) (lf 1368199) (lf 1368199)) (node (lf 12617908388) (lf 8265123229802647207990) (lf 12617908388) (lf 12617908388)) (node (lf 62127843434513) (lf 1044953867785797644) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 103366441533496) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 1035930177937129530) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1135033558256894030) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 108861181181966) (lf 123709622509769) (lf 123709622509769)) (lf 14020088509751603462204)) (node (node (lf 12550627475) (lf 1135032459483644004) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281242) (lf 1022407285298987028) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025179297) (lf 8560009908611962896406) (lf 123710025179297) (lf 123710025179297)) (lf 3506479)) (node (node (lf 1368103) (lf 9298185929530488422446) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 16845946950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 101165807632416) (lf 15638241481) (lf 15638241481)) (lf 3539297))) (node (node (node (lf 1384593) (lf 981883683739484212) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 981886979388588090) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 8117243010447808053262) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 108864268189756) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 126452897726542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9372026971011221946454) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733373595) (lf 84672327663636) (lf 121510733373595) (lf 121510733373595)) (lf 1148555359906676926)) (node (node (lf 103364831690900) (lf 1144046255673950320) (lf 103364831690900) (lf 103364831690900)) (node (lf 1548349) (lf 1022424877887946778) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 8117459187627968741398) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 6715398561535624495238) (lf 8264979113515059462196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416071) (lf 936826793187459084) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 108862389141536) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 8855446060660679245876) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 990879885126008844) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 103365099356196) (lf 7449927759) (lf 7449927759))) (node (node (lf 147335631970308) (lf 981884783385329718) (lf 147335631970308) (lf 147335631970308)) (node (lf 11879702673) (lf 9298167921729048674362) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 855774098683625486) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 108864805060676) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 1026940570868416602) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 8855473106447699329120) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 990896381559013396) (lf 16980386013) (lf 16980386013)) (lf 3211535)) (node (node (lf 6509830161) (lf 8043618181331607306286) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044470) (lf 138001461329958) (lf 139650796044470) (lf 139650796044470)) (node (lf 65427854647335) (lf 6936768489915630878746) (lf 65427854647335) (lf 65427854647335)) (lf 3490127))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 303109) (lf 303109)) (node (lf 1400971) (lf 8855274924974350483510) (lf 1400971) (lf 1400971)) (node (lf 44535523139599) (lf 972880879511109644) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 118758396592166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 1144014369970962486) (lf 2214731791) (lf 2214731791)) (node (lf 12550856883) (lf 1080983764853276750) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 999902480899211278) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 14899937368) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 1080987063388209159) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 124807723646988) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800609) (lf 7231817313704694988822) (lf 53332555800609) (lf 53332555800609)) (lf 3178789)) (node (node (lf 10773132748219717271556) (lf 9298122879135705120814) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 1022435875286089788) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 7231871362397781671968) (lf 62129454243881) (lf 62129454243881)) (lf 3359067))) (node (node (node (lf 598057) (lf 1035923580867362862) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 9371927874227233570870) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 5903624714399380570126) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974899) (lf 107764488110136) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1135009369000722437) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 8855419057754612645974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272265) (lf 999917874062229518) (lf 15101272265) (lf 15101272265)) (lf 139104999932092)) (node (node (lf 14698373275) (lf 1080990361923141637) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 1022438071625023508) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890896033) (lf 91269531746326) (lf 123709890896033) (lf 123709890896033)) (lf 3375413)) (node (node (lf 56628003266595) (lf 9298239972726016966702) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630151012419) (lf 16846094424) (lf 56630151012419) (lf 56630151012419)) (node (lf 8855486620552901755048) (lf 103364830920736) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457381))) (node (node (node (lf 1646761) (lf 1026919680013271092) (lf 1646761) (lf 1646761)) (node (lf 105015105904807) (lf 1080966172667134010) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 855768601125404686) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 120958896275516) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 138547391594574) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 8855446081551400173658) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 7969714097152671875092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 120958896832660) (lf 1144052852877934716) (lf 120958896832660) (lf 120958896832660)) (node (lf 8389107765) (lf 1022424878290599968) (lf 8389107765) (lf 8389107765)) (node (lf 59930162274341) (lf 8117504223624242528278) (lf 59930162274341) (lf 59930162274341)) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 9297996781644673400884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 738671705165299724) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 8560226086891635212320) (lf 1958059) (lf 1958059)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 9298185932829023305780) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 747687700647411724) (lf 1663115) (lf 1663115)) (node (lf 7449731119) (lf 107763145932836) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 1035927976698888197) (lf 5301723147) (lf 5301723147)) (node (lf 16174686377) (lf 9298185936127558189114) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788950) (lf 7305658328797149446158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443580601) (lf 114362497499206) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410071) (lf 1080983766396960858) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 9372026976508780085344) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 107762072190996) (lf 123710025195735) (lf 123710025195735)) (lf 3277077)) (node (node (lf 1335331) (lf 8855274920576303972398) (lf 1335331) (lf 1335331)) (node (lf 4094107681) (lf 16845684774) (lf 4094107681) (lf 4094107681)) (node (lf 131407277777063) (lf 103364428267546) (lf 131407277777063) (lf 131407277777063)) (lf 3424597))) (node (node (node (lf 1613957) (lf 837765197262700590) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 1008906378532208694) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 120959030493196) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132506789224625) (lf 12752126000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 981886982274367546) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1035951066443415630) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962077846) (lf 972881982646845454) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056379) (lf 15571075176) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 1144037459110920197) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 1859596) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401323098144) (lf 6051252714582900473878) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3309861)) (node (node (lf 125905424130211) (lf 9298140893534214635566) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 16846143678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 91270202834976) (lf 132506789404901) (lf 132506789404901)) (lf 3490139))) (node (node (node (lf 1253511) (lf 1144009971790233646) (lf 1253511) (lf 1253511)) (node (lf 11142328842871013457934) (lf 8855464076158700388406) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 15101206673) (lf 7231790287708884205582) (lf 15101206673) (lf 15101206673)) (node (lf 111830139851395718072385586) (lf 120958627840056) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1144016568860000314) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 9298167937122211463254) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388745191374922) (lf 14899331086) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1720444884832141422)) (node (node (lf 14832378011) (lf 1135033558256893957) (lf 14832378011) (lf 14832378011)) (node (lf 105015911276715) (lf 16845537300) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 101165136543766) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 7896026217641687826484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 2056414) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 122058542678048) (lf 893003) (lf 893003)) (lf 3506535))) (node (node (node (lf 1812045835) (lf 1035926879402246196) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 8855401027962940342330) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241804357) (lf 6051252710184853962766) (lf 6241804357) (lf 6241804357)) (node (lf 958565) (lf 122059079794758) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 981902375571374166) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 9298185953719744233562) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 6125057704176870785044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 1812127759) (lf 8043591159733843034158) (lf 1812127759) (lf 1812127759)) (node (lf 16980091067) (lf 16845635616) (lf 16980091067) (lf 16980091067)) (node (lf 107598382910851810972958756) (lf 118757322850326) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3506497)) (node (node (lf 3825541159) (lf 1080962874132250676) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 828744798566531084) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 999920074293477408) (lf 2056363) (lf 2056363)) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 3154468899) (lf 9371981916323250487348) (lf 3154468899) (lf 3154468899)) (node (lf 14832771275) (lf 11006148620) (lf 14832771275) (lf 14832771275)) (node (lf 17114718439) (lf 101166210285606) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 1080963975053443126) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 9371981919621785370682) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7231916388498450808846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16376463544) (lf 14899789894) (lf 16376463544) (lf 16376463544))) (node (node (lf 5972893717) (lf 1144034161046044762) (lf 5972893717) (lf 5972893717)) (node (lf 855785096552431766) (lf 9298240002412830916708) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1144037465621479638) (lf 8560280123490093989908) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227927)) (node (node (lf 11476967587) (lf 981880382318821422) (lf 11476967587) (lf 11476967587)) (node (lf 175925887434800) (lf 16845766704) (lf 175925887434800) (lf 175925887434800)) (node (lf 8781695141208057757862) (lf 114359544709146) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599))) (node (node (node (lf 319495) (lf 981880385204600878) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 1135007169977630774) (lf 12685025445) (lf 12685025445)) (node (lf 53331750412361) (lf 122059078811660) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124760752) (lf 118759067680816) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 1008908580172857402) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834789) (lf 1080989262411497550) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 7969876223440722624526) (lf 5973401625) (lf 5973401625)) (lf 14020088513050675347548)) (node (node (lf 6107127827) (lf 1035953265466703877) (lf 6107127827) (lf 6107127827)) (node (lf 833265998702641304) (lf 720654013959503886) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025212121) (lf 855771900197208086) (lf 123710025212121) (lf 123710025212121)) (lf 3359023)) (node (node (lf 15369314469) (lf 8855446057362144362542) (lf 15369314469) (lf 15369314469)) (node (lf 11953940559313576148996) (lf 1022438074846249028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 7969822190140798730272) (lf 132506789404841) (lf 132506789404841)) (lf 3408225))) (node (node (node (lf 1253509) (lf 837768495663366196) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 9298194941127789690934) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080987069898621072) (lf 6124994650483552600078) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007219) (lf 122058542907452) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 119855827861582) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371972927815693402198) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 6789077440436839301140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140203773386943)) (node (node (lf 12684894357) (lf 1144040758250029158) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029082) (lf 1022425977131155478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 990896381693231126) (lf 843875) (lf 843875)) (lf 3522871)) (node (node (lf 100617059360931) (lf 8855256909476329340980) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575462789254) (lf 738668406630367244) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 8560172043696106668064) (lf 909355) (lf 909355)) (lf 3309929))) (node (node (node (lf 11476787339) (lf 1144013270325116980) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 6241853461) (lf 855771899660337166) (lf 6241853461) (lf 6241853461)) (node (lf 2007269) (lf 122060287754328) (lf 2007269) (lf 2007269))) (node (node (lf 5838921751) (lf 1035945571099918422) (lf 5838921751) (lf 5838921751)) (node (lf 11437512781245968695334) (lf 9371981937213971415130) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369947) (lf 90169885884436) (lf 8389369947) (lf 8389369947)) (lf 3326217)) (node (node (lf 157231907782670) (lf 9297969756748374245422) (lf 157231907782670) (lf 157231907782670)) (node (lf 16980091061) (lf 1022420480512458788) (lf 16980091061) (lf 16980091061)) (node (lf 134705543946405) (lf 127553416003606) (lf 134705543946405) (lf 134705543946405)) (lf 3227973)) (node (node (lf 7046766629) (lf 8855401024664405458996) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 738678302235164684) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 127554087092256) (lf 8389533805) (lf 8389533805)) (lf 3539315))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 9298140896832749518900) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 891800691847462924) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 7231952429390097743908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206973497100812292) (lf 100064618463286) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703057) (lf 8412724206189379584058) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711205956) (lf 8117288046444081840142) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8523800679) (lf 15570813032) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 1008926172224684122) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957911) (lf 8855464099248444571744) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 7231970434992514236436) (lf 16980353243) (lf 16980353243)) (lf 3293453)) (node (node (lf 6509830161) (lf 9297978763947629002798) (lf 6509830161) (lf 6509830161)) (node (lf 140200551833775) (lf 1022420480646676518) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 999887088541499418) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 1089541) (lf 126452897726469) (lf 1089541) (lf 1089541)) (node (lf 1433771) (lf 8043618185729653817398) (lf 1433771) (lf 1433771)) (node (lf 14765654218) (lf 1044936275599491084) (lf 14765654218) (lf 14765654218)) (node (lf 62129454063665) (lf 12752044070) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95667109314694) (lf 1144014369366392837) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550840499) (lf 1080981565829988430) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 96766553096206) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 14899871824) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 1035951066443415557) (lf 10268893333) (lf 10268893333)) (node (lf 3825655849) (lf 9372081023002843512934) (lf 3825655849) (lf 3825655849)) (node (lf 139652943790294) (lf 6789095455934860443670) (lf 139652943790294) (lf 139652943790294)) (lf 3473695)) (node (node (lf 1351717) (lf 8043744282121173909550) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 124807321976892) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 999889287967440928) (lf 57731273498697) (lf 57731273498697)) (lf 3227993))) (node (node (node (lf 1630343) (lf 1026916381612605486) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 14496235532) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958515) (lf 1044939579503476792) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 1080966174076698682) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 1135039055815114830) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 7969930266636251168782) (lf 15101272279) (lf 15101272279)) (lf 139105000128732)) (node (node (lf 14698111123) (lf 1144039658604183652) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446215706) (lf 1022418280415428628) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025113761) (lf 87970996813846) (lf 123710025113761) (lf 123710025113761)) (lf 3522863)) (node (node (lf 30239724216359) (lf 9371972905825460846638) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 15235416144) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 855787294031314976) (lf 15638241449) (lf 15638241449)) (lf 3375461))) (node (node (node (lf 1646737) (lf 981883683873701940) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 1008908577555464250) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 999881590177972238) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 999913479102660668) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 131948912164869) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9372081014206750490710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066955) (lf 6125039689778361270292) (lf 122610245066955) (lf 122610245066955)) (lf 3162371)) (node (node (lf 120957017735316) (lf 1144046255204073479) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094124085) (lf 1044959918455324698) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 999907978994302998) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 8486285992611741450374) (lf 8412553066105004310580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 122055320256524) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 7969930276531855818784) (lf 1958115) (lf 1958115)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 9298167918430513791028) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 122056528363532) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 1044939578161299492) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 1008906381015384118) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9371954898024021098554) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 7231862345302922264590) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 118760409858116) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1035947767908483077) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 9298194964217533874272) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843421) (lf 1044939577087557652) (lf 1843421) (lf 1843421)) (lf 3178773)) (node (node (lf 15100813465) (lf 8264979110216524578862) (lf 15100813465) (lf 15100813465)) (node (lf 139650796044462) (lf 1022425978204897318) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 96767358402586) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601))) (node (node (node (lf 565253) (lf 810743599498428462) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 9297996782744185028662) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 990895278289027084) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 14899527718) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473615) (lf 102263507501114) (lf 3288473615) (lf 3288473615)) (node (lf 12282388643) (lf 1135026961187029070) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962176198) (lf 103363622961166) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072827) (lf 127557845188696) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 1135030259721961477) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974313) (lf 107760394469388) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555735073) (lf 7674539171474529533974) (lf 53332555735073) (lf 53332555735073)) (lf 3195173)) (node (node (lf 10773348921001831055364) (lf 8265123225404600696878) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624729795) (lf 1130531062436134972) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 7969741125347505913888) (lf 62129454227529) (lf 62129454227529)) (lf 3391835))) (node (node (node (lf 79791760605869320014184452) (lf 1080959577141149742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 25841409253391) (lf 8412724203990356328502) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206729) (lf 6051198666989325418510) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 114361557975096) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 9298140915524447191126) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272217) (lf 118756785979406) (lf 15101272217) (lf 15101272217)) (lf 1139548161054572732)) (node (node (lf 981886983751221386) (lf 1080990363332509798) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559979) (lf 1044959918052671508) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622460577) (lf 6936768487716607623190) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 56628540137507) (lf 9372026949020989390894) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 15235514460) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 891817190561988640) (lf 909421) (lf 909421)) (lf 3408231))) (node (node (node (lf 7379454317793767374980) (lf 1026919677798285319) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1135009369000886330) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 7305604285601620901902) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 14899707964) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 138547525812302) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 9298167939321234718810) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 999887088138846228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 2214813719) (lf 6715425586424339398702) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 1022438072430329888) (lf 12685107381) (lf 12685107381)) (node (lf 64328208785445) (lf 999913476552523798) (lf 64328208785445) (lf 64328208785445)) (lf 3375425)) (node (node (lf 1384489) (lf 9371783757939645825076) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 882786895388639244) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 114359947362336) (lf 1859787) (lf 1859787)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 104464610787340) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 8560262117887677497380) (lf 16175194343) (lf 16175194343))) (node (node (lf 43433863536651) (lf 1035927978779656246) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686353) (lf 9371972912422530613306) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713690646) (lf 999890386271125518) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16443449529) (lf 118760544075846) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893719) (lf 1135026961791287386) (lf 5972893719) (lf 5972893719)) (node (lf 855785096552530086) (lf 9372081019704308629600) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 140202833862875) (lf 108861583835156) (lf 140202833862875) (lf 140202833862875)) (lf 3293461)) (node (node (lf 2617548835) (lf 9297996778346138517550) (lf 2617548835) (lf 2617548835)) (node (lf 4094042145) (lf 1022418282294476848) (lf 4094042145) (lf 4094042145)) (node (lf 128108608413863) (lf 122058542628890) (lf 128108608413863) (lf 128108608413863)) (lf 3490133))) (node (node (node (lf 1105927) (lf 95666437734446) (lf 1105927) (lf 1105927)) (node (lf 11879669925) (lf 1026920777310126134) (lf 11879669925) (lf 11879669925)) (node (lf 12322920481182758518798) (lf 1556492) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507124957392) (lf 107763951239216) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957261) (lf 981886982408585274) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 1080987063388209230) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 990896381156360206) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072701)) (node (node (lf 14563942553) (lf 1144037459580928096) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 2056204) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401323032608) (lf 6125039690877872898070) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3162407)) (node (node (lf 12148056227) (lf 9371927869829187059758) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 127558584090728) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 999895885037305888) (lf 15638257893) (lf 15638257893)) (lf 3539291))) (node (node (node (lf 1384583) (lf 1144009971924451374) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013425166) (lf 9298185933928534933558) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948497) (lf 8559955861018387841038) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 14899675192) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1144016568389681159) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 9371954913417183887446) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388745191374874) (lf 127552879132686) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 210015244730486)) (node (node (lf 12684845205) (lf 1135033558861054054) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276699) (lf 1022405086409916438) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714698912) (lf 999902481436082198) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 88859811120682653817520134) (lf 8264961099116549947444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 15571116136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 12751994912) (lf 892971) (lf 892971)) (lf 3539303))) (node (node (node (lf 5033271307) (lf 1080962875676033076) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 9298122885732774887482) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6241804309) (lf 6125039686479826386958) (lf 6241804309) (lf 6241804309)) (node (lf 7852564533) (lf 13289111622) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691192343) (lf 1008923973201428566) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 9371972930014716657754) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 6789140490831622602772) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 157232310468630) (lf 8264952088618760306734) (lf 157232310468630) (lf 157232310468630)) (node (lf 16980091067) (lf 1022408385884373028) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 120956346138646) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 7046766631) (lf 1135006070466002996) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 936831191234035724) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 120957017227296) (lf 1663147) (lf 1663147)) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9298239976024551850036) (lf 3959808043) (lf 3959808043)) (node (lf 14832722117) (lf 11140382732) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 103365233573926) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 1080963973643681799) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 9298239979323086733370) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7305703364793423233038) (lf 119311441748119) (lf 119311441748119)) (node (lf 16376332472) (lf 127556637229126) (lf 16376332472) (lf 16376332472))) (node (node (lf 3825475609) (lf 1144034160575987719) (lf 3825475609) (lf 3825475609)) (node (lf 855784546461073558) (lf 9372026978707803340900) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269373654) (lf 120956211920916) (lf 123160269373654) (lf 123160269373654)) (lf 3277079)) (node (node (lf 12013838499) (lf 1008901980485697582) (lf 12013838499) (lf 12013838499)) (node (lf 175925887434784) (lf 1022420481854636088) (lf 175925887434784) (lf 175925887434784)) (node (lf 1044962122311188646) (lf 118757591285786) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473751))) (node (node (node (lf 581639) (lf 981880385338818606) (lf 581639) (lf 581639)) (node (lf 11812552868) (lf 8412679167994082541622) (lf 11812552868) (lf 11812552868)) (node (lf 62127843434569) (lf 13288128524) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506722107568) (lf 120958090969136) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805715087) (lf 1026922978548154426) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 1135032458745249870) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 107761669537806) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347516)) (node (node (lf 6107127819) (lf 1035953267547095140) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 1022425976594284558) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 7231844335302459260950) (lf 123710025212113) (lf 123710025212113)) (lf 3408175)) (node (node (lf 125906229469349) (lf 9298167915131978907694) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571876035) (lf 15235317828) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257865) (lf 8117396142730743578656) (lf 15638257865) (lf 15638257865)) (lf 3473761))) (node (node (node (lf 1384581) (lf 837768495797583924) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 9298239977124063477814) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 6493929531958414721038) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 12752224316) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 123154362794062) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8855473100950141190230) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 7969669061156398088212) (lf 122610379350227) (lf 122610379350227)) (lf 140204511707358)) (node (node (lf 14832378005) (lf 1135039056419192944) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150619963546) (lf 15234940950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 122058542596118) (lf 1876195) (lf 1876195)) (lf 3277113)) (node (node (lf 127005338427555) (lf 9297978767246163886132) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575395639430) (lf 792711602964119564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 107762877497376) (lf 811083) (lf 811083)) (lf 3359083))) (node (node (node (lf 13624270987) (lf 1144013269854748679) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 8486484160886587736122) (lf 3288719401) (lf 3288719401)) (node (lf 5973254165) (lf 7231844330904412749838) (lf 5973254165) (lf 5973254165)) (node (lf 2007221) (lf 14497071192) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 1080981567373705302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512781245968695318) (lf 9298239996915272777818) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389402717) (lf 96766955749396) (lf 8389402717) (lf 8389402717)) (lf 3178765)) (node (node (lf 1318945) (lf 9371756733043346669614) (lf 1318945) (lf 1318945)) (node (lf 2072765) (lf 1022438072698765348) (lf 2072765) (lf 2072765)) (node (lf 1099005867797004484) (lf 6493974574551758274586) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3342661)) (node (node (lf 3825606697) (lf 9298122882434240004148) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 747685501624123404) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 6789149506826970382372) (lf 8389501029) (lf 8389501029)) (lf 3252619))))) (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 9371927873127721943092) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 936836688792256524) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 8560118002699601379364) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 963870384875814966) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 8486511182484352008250) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308438262711205908) (lf 999887087736193038) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8523800663) (lf 7674737355146901635140) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 1008926172358901850) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 9298185957018279116896) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 8560136008302017871892) (lf 1810651) (lf 1810651)) (lf 3326221)) (node (node (lf 794657) (lf 837765193437495342) (lf 794657) (lf 794657)) (node (lf 105015844192430) (lf 1130506871703568422) (lf 105015844192430) (lf 105015844192430)) (node (lf 65427989127207) (lf 87971265249306) (lf 65427989127207) (lf 65427989127207)) (lf 3440975))) (node (node (node (lf 106501) (lf 138547525812229) (lf 106501) (lf 106501)) (node (lf 1400995) (lf 8412553067204515938358) (lf 1400995) (lf 1400995)) (node (lf 14765605060) (lf 12348489740) (lf 14765605060) (lf 14765605060)) (node (lf 13577312605488510992464) (lf 108862791794726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 1144014369836744758) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1135024762163740750) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 101164599672846) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 127557308317776) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 1035951068658057312) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 9372081028500401651824) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 6936669408524805292054) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 55528894275619) (lf 8265105211006091182126) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1022424880169648188) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 90170691190816) (lf 57731273498665) (lf 57731273498665)) (lf 3277145))) (node (node (node (lf 335889) (lf 1035923578652311557) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 8855419040162426601526) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540187664) (lf 14764703756) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 12752191544) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1080966172666970119) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 1144046255204073550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 114358739402766) (lf 14564384969) (lf 14564384969)) (lf 139105000128700)) (node (node (lf 12550627467) (lf 1144039658134208519) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 1022420479438716948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961617) (lf 855775198732140566) (lf 123709890961617) (lf 123709890961617)) (lf 3211569)) (node (node (lf 56628003282983) (lf 8855473078959908634670) (lf 56628003282983) (lf 56628003282983)) (node (lf 47834058006599) (lf 16846028880) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145161) (lf 7231970441589584003104) (lf 16175145161) (lf 16175145161)) (lf 3391845))) (node (node (node (lf 1384601) (lf 1008905279020367877) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 1026922976333381690) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 82472901722126) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 114361826410556) (lf 1728691) (lf 1728691))) (node (node (lf 3556941843) (lf 131950321729614) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 8412724223781565628506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 6789122476433113088020) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 120958896832666) (lf 1144046255808168048) (lf 120958896832666) (lf 120958896832666)) (node (lf 8389107771) (lf 15234973722) (lf 8389107771) (lf 8389107771)) (node (lf 59930430971941) (lf 108861718052886) (lf 59930430971941) (lf 59930430971941)) (lf 3506491)) (node (node (lf 8486322021408760414342) (lf 8486340042399976734772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 9529573388) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 8117504229121800667168) (lf 2056431) (lf 2056431)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 9371954894725486215220) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1044923081459761164) (lf 1663171) (lf 1663171)) (node (lf 8523735119) (lf 12752027684) (lf 8523735119) (lf 8523735119))) (node (node (lf 3154255887) (lf 1008906381149601846) (lf 3154255887) (lf 3154255887)) (node (lf 132503030849705) (lf 8486529196882861523002) (lf 132503030849705) (lf 132503030849705)) (node (lf 65426780905495) (lf 90169483231246) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 120959433146436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 1035947770123173978) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841239) (lf 9371981940512506298464) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980386013) (lf 12751896596) (lf 16980386013) (lf 16980386013)) (lf 3195157)) (node (node (lf 15100813457) (lf 8412553062806469427246) (lf 15100813457) (lf 15100813457)) (node (lf 139650796011694) (lf 1044959919260631078) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563847118798886) (lf 6936804518712649908250) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369))) (node (node (node (lf 1220741) (lf 819750798753185838) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 9371783759039157452854) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 122058407641100) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312604388730732592) (lf 101166881374256) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 102263641718842) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 1144034160575987790) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962176150) (lf 891817189354029070) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089211) (lf 14899970140) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 1135030260326170720) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 124809334456332) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 999883789738131478) (lf 53332287299617) (lf 53332287299617)) (lf 3227941)) (node (node (lf 88255274414891845003001860) (lf 8486484154289517969454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 15235252284) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 999890387479085088) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3440987))) (node (node (node (lf 1106053) (lf 1135002772535476270) (lf 1106053) (lf 1106053)) (node (lf 11142049619144025096206) (lf 8855446061760190873654) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16174948553) (lf 6493920524759159963662) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 118759604551736) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1135009369000722439) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 9371927891819419615318) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 999920073085517838) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2089087)) (node (node (lf 10805797013) (lf 1080990361923141639) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559963) (lf 1044916485665652756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1013431976714764496) (lf 999895884366217238) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473717)) (node (node (lf 56628540203047) (lf 9372080992216517935150) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 16846127196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 972881983854805024) (lf 893027) (lf 893027)) (lf 3424615))) (node (node (node (lf 1138699) (lf 1035926877187244037) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1144016568389845050) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 8117261024846317568014) (lf 14698569875) (lf 14698569875)) (node (lf 1024117) (lf 127555966140476) (lf 1024117) (lf 1024117))) (node (node (lf 12147957909) (lf 139647037456462) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 9371954915616207143002) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029609626) (lf 8560009907512451268628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 2214813711) (lf 6862999539014284247086) (lf 2214813711) (lf 2214813711)) (node (lf 12685107381) (lf 1044959918857977888) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 114359276273686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 2751782949) (lf 981883680853704756) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1044916484389896204) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 999917875270189088) (lf 1859755) (lf 1859755)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 8855473082258443518004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 882795691481792524) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 96768163708966) (lf 17114734831) (lf 17114734831))) (node (node (lf 5301985295) (lf 1035927978913873974) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026295952) (lf 8855473085556978401338) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419007622332438) (lf 91268994875406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 15638143161) (lf 999920076843614278) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797333) (lf 1135026961925505114) (lf 2214797333) (lf 2214797333)) (node (lf 855785096552530070) (lf 9298194966416557129828) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 140202833862871) (lf 114359142055956) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 3422871587) (lf 9371783754641110941742) (lf 3422871587) (lf 3422871587)) (node (lf 3825606689) (lf 122057602654256) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166999238) (lf 12751945754) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539285))) (node (node (node (lf 122887) (lf 95666571952174) (lf 122887) (lf 122887)) (node (lf 12685025451) (lf 1035927976699084854) (lf 12685025451) (lf 12685025451)) (node (lf 12322920480632667160590) (lf 13153894412) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507124957360) (lf 108863462883376) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3288604689) (lf 1008908577555300357) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1135030259721961550) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 122058542530574) (lf 1777753) (lf 1777753)) (lf 68727329366109)) (node (node (lf 14564139161) (lf 1144037459110920199) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 1022399588314824718) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 6493974572352735019030) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227943)) (node (node (lf 15369281699) (lf 8412724199592309817390) (lf 15369281699) (lf 15369281699)) (node (lf 6778560579) (lf 1859774) (lf 6778560579) (lf 6778560579)) (node (lf 16175145191) (lf 96767761055776) (lf 16175145191) (lf 16175145191)) (lf 3318163))) (node (node (node (lf 1646727) (lf 819754097153851444) (lf 1646727) (lf 1646727)) (node (lf 11142328842320922066958) (lf 9371972910223507357750) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132506252353737) (lf 81373390077966) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 127555697705016) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8855464093750886432854) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388745191309338) (lf 5682272796012252938260) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 210015244730478)) (node (node (lf 14832328853) (lf 1135033558995271782) (lf 14832328853) (lf 14832328853)) (node (lf 105015911211163) (lf 1022420479572934678) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013430876934635680) (lf 103364159832086) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424567)) (node (node (lf 100617059377319) (lf 8412535051706494795828) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 16846225512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 7674728328156437577760) (lf 909411) (lf 909411)) (lf 3211625))) (node (node (node (lf 1812062219) (lf 1135006071070359604) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 9371909862027747311674) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5570600981) (lf 6493974567954688507918) (lf 5570600981) (lf 5570600981)) (node (lf 958517) (lf 122059750883408) (lf 958517) (lf 958517))) (node (node (lf 5838675991) (lf 1008923973335646294) (lf 5838675991) (lf 5838675991)) (node (lf 65424767508503) (lf 8855473103149164445786) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321755) (lf 7305649324896429572116) (lf 6510321755) (lf 6510321755)) (lf 3260681)) (node (node (lf 157232310468622) (lf 8486313017503677579310) (lf 157232310468622) (lf 157232310468622)) (node (lf 1548469) (lf 1022413883442593828) (lf 1548469) (lf 1548469)) (node (lf 134705812644005) (lf 1044957169407819798) (lf 134705812644005) (lf 134705812644005)) (lf 3547567)) (node (node (lf 3288670245) (lf 1144013269854961716) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 122055857192972) (lf 14027399367) (lf 14027399367)) (node (lf 1126030763894587562) (lf 1044957170078908448) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3473779)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 9372026952319524274228) (lf 3154468875) (lf 3154468875)) (node (lf 14832771269) (lf 122057602236428) (lf 14832771269) (lf 14832771269)) (node (lf 17114718383) (lf 882809991709884454) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174434898054) (lf 1080963975187660854) (lf 79174434898054) (lf 79174434898054)) (node (lf 3557187619) (lf 9372026955618059157562) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 7969786151448175050766) (lf 122610110881991) (lf 122610110881991)) (node (lf 134155989614776) (lf 118761215164496) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 9372081021903331885156) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 14899380244) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408153)) (node (node (lf 11476983971) (lf 1035923578652573742) (lf 11476983971) (lf 11476983971)) (node (lf 175925887369248) (lf 124807321944120) (lf 175925887369248) (lf 175925887369248)) (node (lf 1071983720075411622) (lf 120956614574106) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135))) (node (node (node (lf 1171591) (lf 1008901982968873006) (lf 1171591) (lf 1171591)) (node (lf 12617908394) (lf 8855401025763917086774) (lf 12617908394) (lf 12617908394)) (node (lf 62128917192783) (lf 1044949469739221004) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 14899609648) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 1026922978682372154) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 1144039658134208590) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288921) (lf 8117459183229922230286) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675216444)) (node (node (lf 6107389979) (lf 1080989263820882020) (lf 6107389979) (lf 6107389979)) (node (lf 33539064422427) (lf 15234875406) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025212065) (lf 7969714098252183502870) (lf 123710025212065) (lf 123710025212065)) (lf 3440943)) (node (node (lf 15369412773) (lf 9371954891426951331886) (lf 15369412773) (lf 15369412773)) (node (lf 15369543875) (lf 16845930564) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 999900283083882528) (lf 15638257833) (lf 15638257833)) (lf 3490145))) (node (node (node (lf 1646725) (lf 98964972617780) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 9372026953419035902006) (lf 105015240155303) (lf 105015240155303)) (node (lf 712787) (lf 855766402102116366) (lf 712787) (lf 712787)) (node (lf 2056403) (lf 999906882032795708) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 125353251864654) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 9298194958719975735382) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350219) (lf 82473304375316) (lf 122610379350219) (lf 122610379350219)) (lf 140204511707326)) (node (node (lf 14832607393) (lf 1135039056553410672) (lf 14832607393) (lf 14832607393)) (node (lf 9224218816401005428890) (lf 16845553686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 12751912982) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 127005875298467) (lf 837768491972378676) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 828740400519954444) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 8117459193125526880288) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 11476885643) (lf 1144013270459334708) (lf 11476885643) (lf 11476885643)) (node (lf 3288719377) (lf 8855419042361449857082) (lf 3288719377) (lf 3288719377)) (node (lf 7852466197) (lf 7305631307199385174030) (lf 7852466197) (lf 7852466197)) (node (lf 16980549861) (lf 122060556189788) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782161559) (lf 1135024762768031830) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 9372026973210245202010) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 7231952420594004721684) (lf 15101305051) (lf 15101305051)) (lf 3195149)) (node (node (lf 270361) (lf 8264961095818015064110) (lf 270361) (lf 270361)) (node (lf 105015911309487) (lf 1044959919126413348) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099005867797004452) (lf 855771900465643546) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162439)) (node (node (lf 7046832169) (lf 9371909858729212428340) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 792721498568917004) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 855775199671664676) (lf 1957999) (lf 1957999)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p34361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc75d835f1d7a0ac41598fb28e43200439046f78dee013275dc6b30bea08c41198eba9ff3118c2494fdd8c063f727fbc7e10bc53fd630b86dc9fe703ec6bc4ff1879a33027f7c3cd1d353fb635286870da93ec6359866705620acc7d884f29fd71acc276866706c11ba637488069fd319b47f3c6ef100a1af27f2c22f0bed3f8e7d785f69fbb1aa43df8fdd1f513f863b6839e9fbf08a41b8823e9fbb1eac36886ef0c7e201435d4fdb902a1eaa7d4c6a909ae13542ec8fa89fb31a9c36b4fd7830e14d27eac60f0dad3f4e40388090edd1efe3528813102e1bbc37488050f5a3f4a375c6eb0f7d3f4e26b84d50ba6190c35d4fd181b2042a7e7c4b90925351e07d81cf1a8d3f3613d862a9f97184478a4fc98d4e1aec7e3c7451f8b1a9c34286090da516462ad85908d8719bc3614fc387061b7a7e0c3850dbd3efe10482030afd3ef62af856303c93eee269864d0bc51f7637787dd0bc51ece37587b29f731a9c7db86bb1dd7201437787ab10263baa7dbc40b0c1e1a9c31f86430da23c042694fb590121eb27d9c4171f6310540114faf8826103c0114f019e021eb27d6c5a30b1d3eae7c988189f5319243684fa78ac2158c0114fa5887e39e27d1c6870da11b2e28586ca9f4318a47cfc80710121f9a7cecec50fc93e6e30186d09f33157433f857e9f2f15747a847459efa204a376c6ed0e893e562c7873f1f271ffc3e74ecf9d9e178a7c8c3cd0b213e3e3e887ed0f393e363f687e09f170a841a042498baa1784315824908653e262f084329f0f04ac0814f8588be1242368c6a70da13e0e10e828104a13e06231840b09b53dfe3d58f7d902a20127bdc7ed0e813de6353821d04ae1b647bbc7410fda206a7bac0a50146005c03081049ee7078c30e81e69ee3034407846f78fc61bda7b7c2af0cd2037418b4593874e0f5a131c0430b26098c0f24f6d8062080c0cc81c085df0c2419d42e585ca196c1774f6b8086081412f81e29ed3119c27640d581ae03543344f67854a0d627b2c2a3062d3d8e2a2863a9ebb034c1d78f5c9ec312643344f5f81c23d7627384709eb700bc097806c9e8716541fd8f429eb319f41744f57808a3d5a7aac043044a089c0f24deb9ea217dc358814c9bb73d546ed83e91bd53d5e1d683d49eab0fc41f68dd69ea73ad41ed83f507ee10827a8c6b3045217da7a1c0431e853d3e183825f070d3d36021820700d93d2e1c3861f07153d2627485f69e8f08947a2c4110bed3d0e0f3802107b13d0625286689e7f01141fd806c9e7b37ec3128dec9e771acc1c54f398abe3cde35786689e6b19f41764f33829e05441764f3185b20cea797c8030e593cae1018f2a9e5b04cc0c84f2b808606640f34f2984be3c9e021820503d11dfe400877e9e4b154c2a7818d031e3c8e226806c9e430d240bd8f1f8ec220243914f1d8d4a3c6c26b83430f56191437788050d813c6e352875f0ece1bbc37588050f66135426b86430ba61b0278cc09702ed136632884d89e2f08a412046c78d5a19fc3634f158d4e1a2436c4f13880a01b2788cf0d0d823c3e40286ef0ebe1fc41a085df0ca53c362e785d50ca60d04785c7f50ffe1d8a784c061099d3c1e23386b109e610541eb4f05902a1d7a781c6a705421a241a48ee50da53c0637488169d733ae42794eff86420e7277ec2a505d93bee356837d0cf21b1a77cc4b90a613bde2ae857c9deb1ac420884f09dd71a9c307840b0da219242694ac196463bac5608b211de719e4366c6ad0a221b32364c6790d5a1b22778c81f073e3bbe37687748d9314243644ee987fe1a6276ec13f06913b6676287b89da719e4761c6ad0d992b063538ec3152e2b0437788050cde0d9c7744ac18d4e204c5604ec38d4e3b0c76988050dde204c36a86d70d12184452c837f138d3b4e76186a71da61a9c7768edd02723b6431f86430daa205c0a586e915ee1eb426a4eed8d6608a41af4ed98d4e04e476e86bb0b9a174c36b881702961ba457b87ad09ad3b4e152835506a6285c3388ed306d61afa769c6b309ea13e457b84111d793b0e11486b30d4e0d741ac82ab054a3b0c52c8a171026205c34486710dde1ba440287ad1dba3b4c35f8ed915ed3b7627c8edc9dd70d8c5918eeb0d5a1ac43598b2115ee2a5c09f8ee09dd72c8c3538eeb152e3bb4377880506ea2c8427e83630d7e19c41b68a169ddb204c3d58b231dd62a5c35386d50dae3b0c32486890bb2184452c89c7045e0dfc1b0813909b63b72775c3630d4e0df45908eeb100a1bbc3af88130daa1b5c32585db06813bae1b186a71dd219c41bb8a169dd313f435f4ee78d4e3b9a770c6a71dc21bbc4028edb0ec21ba440b8ee78daa1b5c31f85cd0d793b6e1a186451db53b9640b8ee390121d82770c6a70ebe204c1a1864b0da93b7e14e83409dbb052c57b4edb868a175435e4ed98d660d8c0a5835c9daf1a9c3d587ad0dde1ba440288170d7617343684ed38d661a9c76988130dde201435d85d309ae04e476ac22906b93b4e35986a70da23b0c2ec861109ae271c09c822f06c13b46155838e9d9f20243ef4ecd8d52118427d84d29d970e9c1fa867b07853b26354813f06893b1e3b68ec5902a204a761c2ab14b23b0634486d49d7f1bac40e4ebd89e2199c1af4ac18dae183c5604ebb89e23ae6236846f00453ade2af861d03c2167a75ac3ad07b9) (ReplayFast.packedGroup 6 0x242e35886af0cbe0b640e08021002601b422c8bb907ae0bbc258890aa07f0cd435786b307162ee25ebc7fd0f491c264008708957b1abc2f985e70d660e2c13943a3928606c482b86af0d66195455e869d07460cd41468ba88faf3eac36c43a38b9216dc32a869d074616842ac86a30cbe1f5c148806d1e7e01044ab84b10c121a1481f89008faf17242db86550d3a0e8c3eb8331179f1abc3598ba987122ee23ebc5a10ab21a8c32f86b3052a01b479f804111a2255c428887909621824342821d06ca0a7448088ed06823fec2d8d0190ec90e8e357896b051a1f5c35789cf164a1acc0308335074629841c485b0957b250c2e48abd20ae1abc4b58bd717a62ea45e7806ca09b1a2c2488f8f0b192ea655e86af17ae415c4a185c912d61acc03084cf17522ee25ebc9430c66418255ec9430c6617c45eb8abca07f1b6481f88ec97af2f4c29d84248f1b1e345d6c8030dfd2af63588abd122e2eb255ec9430d2e16dc2e485a10362156482b86a30cc21acc55e8a8b161a18243428bd7099204ac56984630ce61b6440d88190fda1ffc3e887f50b1e194c0e182a1063229425ebc9310fad2af64a186970c6616dc2e490570d462af45c5905517462dcc1c9905d17612f3e35886af0992146a5d6d05712862f4c2e486b10d5e1acc5dc851f17531324826806c971704d456cc0c300d92af64ab86090d0a23b420586d9102e20243d68ad8928706c482b865d0bce195431b86350d362af410880c717162ea40368f4d008a16644a1895697172e2c5d4c03100662f5c5c18569177d2e2e06386550d36084413d8abd00da3d342f3865d0b32011433685fd0caa1a6c18f86a30d66250c461836707363f4c35e494397ae2e4c2c48bc28b63073c5c541b1a0ae19742f3865503622f3c2d885c10c6e18d42be869b0afe0844063803300da3d344a186b317622e1e1b58367037e21724a1c5e70cba166402286b312ae23444a18365037e21e24a1cbad170e16245d445b1a0ae179c2d889430422172431b50578bce19542e3863520a7100c34c4943836217cc4a1823ea08303140364943979e06c4359894317620d9c45f88bd0fad250e5e7894112861f5a2d8cbcf0362195434d85c90b8e2ec45d1839307222dcc5cd86330b612f3e0d886b30caa2af45d88bcf0d3a2e8c09a839316e52f3e2e08339179e2a4c1b28a12979f0ce42e08b6986d60d9c4f24abd8caa1a6409b869a836319540d8869d16d22af409a8b72957b2da432a81b10d36171c2e49041157a2dcc2d8905902be2f3a2d8c5e70c762f1c2d880c300da3cfc01f8bc3168210b44704b698caa06c434d85c70d3a410455e86b11746415c82d8bc720c613148298b68a0c7133c830d05f0a762f4a82fc5f1084941765e386550d36171c34e85270a5a2da65e78bd3099e05642508b6902da2d7a82dc633072e2e6a82cc6b109f6115448450578caa06c434e84cd20ab132435886af1215414e29684fb15cd4146264890aa09f0ed4242504d85220e32485c51b17a52426485890900d9412e02681ad1e5f3cbc379472d9dc61d521d1c0431e4e079419a800b1e9906c60d885b70b8e41041d1872d173618cc2d8828d052a08ec5c181ef17263d3419a8f268e5b07c40fb8b9317060b647b643a383621a5c5e59041157a179c1d1863b20962dcc3968bcf08f6056c5a9504b8bce18ec5e586b10e5a2f3c29584fb08a22b9a396c16116a611f420f8bbe874741040d886330b621a5c5e58bc707de09ec2e3831f157a0d8c35185f10c462cd401380b50e5a109427a866f07861afc1d388071786202401e876f0746047c297804d0896411e82386f4a093112c3d290478ffa1e3a3ebc29500d91cb62f884228b6317c401984228363179c32a86230c6e18d434c8211018e100c09b8bd704762cd45c1802703f6411c2d887d710061cb40d881ad056e065419d8b93060e2ee2823c3e707da2f0c5df8045006601b279dc6af1e751cbe3fe872ea08b25144a4806ca08319742f386550b8218dc11d857e957b1abc35185f10caa2c7c8208159208a1a6c34e85a10b92171c2db8b17157a1092822c94312822ee435785f30bce1acc1c6838b06660cd4183828d0c7618dc13a85c72087030403650418d662a4c3588af3027e2da256cc46109ee134a55ecabd0d0a18242ad894312821b6440d87ed0fa23fec56c84c908aa01b2763cec7073540fe40d90191ff540f609b806ca0770a3430c8276a073044c0908492a06f3b3433785d30d7540d61a2902709b540ce23383af07a940c680084f10bee11bc236822b205f089c011502d818a0644034845a9dab0dc476a4dd182a205646e8502b85660ac47d74fc38d5e187c7e150298d520a8409f8edd09aa409e3b487770f694096357861b0dbd3ff63478ffca047030c0c850218ffe1e6a80fc7c10f15407609b8211018e01b280dc7770ed140663f687d0a02f14542754f8d8bc63e343b2501590261d7c809c6a70da6192c1a04fcd88723f32808c7bb0a65403e78288049f171aac7c544d98d5604fc76483430bc21362806c46309a5402e355813f09ad40261e68bc08ddf1eac0c386ef0f7214d2803c6650bed401640487ba8f0720543c14f918ab63e42801c0bf013d40062f6866309e13ffe13d839e9ffb03ec17f4ffb879a16327d4c7bf1f513eee200806c9f671eb43ef8fba9d7b)) (q (ReplayFast.packedGroup 6 0xb0c16283990ace2f8405c80b1031615a461f8b2d88a224ba2b3c67d10ee01d416280e9058620a4012804d0de6200c37f856708fa15a40458c248acf00cc2b38b2d18520d042b5c3711199159e012808a80eb15640178bef00ea159c2b4856b169e178a2b3c559005e00cc5a48d110ace178a475cd43051a213c04ac09511d5072e36b8955170619f443b80331286250401780310b4e06a467c8e1108fa385434a83271c0d039e5c1867d10ee039c5af81ca97f721dc5afc29d119a222e01886e78452222a073c059000e013c07381a71a860a3405041a7834e00c45ed80b118e5069e0188bfa81cf2e0c33e88770066250c4a08829004a069c5af8c170586039c5f083b708fa15a400286e70ffa1c040448c25984a1a546214be19a860a3402c8007009e00cc63e80b117c131f602c8007009e00cc0508c7c982f00bc0198bef016233a25afc033015602a46018569181d072e67b8033128625045c186d70772255433e88770cd620a40128cef1a0a072c42786190c6e2d7c074804d0de6200c37f8025000e013c018808720062f6a5afc04f001a017c1eb8b5e83971b5c4aa8b830cfa21dc0198943128220a40128245189a03a4073804d0de21bcc40088030dca1bfc0428025006200cc60b8c13076e072c0024c4d80b200bc003804f006202846264d059a860a344278877034e20a402c8025000e013c0198d0501d2039c02686f10de6200440186e50dfe001404283b717c302745f04cef9a0e33cc4274ce999d215a46774e918c2e1b7a683c09711d53416414802f004a00c40198bef010a1bfc40186f3009a0ca47048241045223341b28d050ad2341a704c36306e20b24466874b0d56087440a875f0681350e01886371a6717ac11e4bef805e00cc5f7856917d90ee64aa80330b4a0ee47484cf78dae013c005805d03ca33ce30c828d0c6d2fee05580a917f52e8e01880330b4a0ee470846d7974622845e386150c6a165c027800d00be06c41ea845117961b5c4b44bcb9fea409424f83070d412e8e5c1803312862e8c4a04bc78c2a16625d1c2f10cfa21dc02d803100660174190833b1cae38242b48e4a970700cc4a1894100b60164004804f00ba06c45c189691fea185c34c869b0c6e18d436f854104f624bc0c881871786228419d8103174603ec47f8f61054a0a341c34bc3863e0e041c28331119a213c43b86ab043a0a741b2839906822efe782876c974700c40198d431a7a15a46994b83970623aa3d5c7ab102a1ee42984b93898a1a625c1cb83125e183c3538bbf0c2a255434286d910321ffc3cd8699098a2e4c5d14bbf970624bc5d4c4510c692e8e25b84c511fe1a1c7c24b93879a23fa5c1c5270dad2d7e017803119f233dc2c48cf2928715744a147a58f9e1ffc3c346d791d61b3c36b84110f49250e33d85c10af9222e1b882408f4b24bc02d80590322148437ac1871bf11b5e30786a70066109c36b84f5102e20243d68507122a118420584d2836306c401985f1084606c401889430be618cc11e46a38fda1f2a28dc6090b1911263fe86f500990e8e2249047009906c628d865520ae250c2e485e70d4618ec0d883a311162ecc2db8623178e2dcc3d28697172601b4264812b02622d4c5e58bc307c600a45af8039174604745e380b90bce18ec1468ba903262efc5c181f905863cbe0268f2f03552efe5d1823b177d419633685fd0ab20bac17481a506c6418e2b886bd20c31f243ff880a97970f64010828d17531abc33086b303ca0c645d44b9385222e4a5dfc39317612e4e35786b3071a2ee23d2cbc70caa2ecc5b980b917960fbc08f852f08921e3c3fe87a50982122c35886af0a4a2f4a28dc65520ae250c2e485e70d4618ec0d883a311162ecc2db8623178e2dcc05c851b0d3a2f2c08f852f20c20f6c5df80bf00da0cd45c95061978e2f2c1f7848b20934124260451b8a36132403680bf177e127c5e9451b8d621abc1ed8bbf017e01b45e984cd0a35417612f81e4979f0cd40364bb397162af434e471790021c5a5c9c6b10d5e1acc292838b17652b66266806c957b04cc56c488b8bfa16dc2d08559007e01144458697157a2efc5c947f390121fcc3294bbf978e2f0c2168b409727197c0208045096223645e5848d17852af60208b5e9117010c02086b10d5e198432a869d0632222c5af8abd05ea2e8a55ec0431725222e25b88ab1116225c4428609157a13144438463079a413255ec8ab111e13e47dc46a38362250c82b84550caa1a8c34e86330b6e17242b28bcb20ba01b47ad833516a62f3c55e81e700420f0c23e8bbea0bb2f2c5cd865f0be6179c020803f008601145af8b41172609d45e184b10496123441c470f90061c3a828c04d010a242e5d686f28d4718cc34b86a3018a1f5e5d187d717351a8e34b86330b922e8c5cd86a300da04d43ebc39716e51a8e2f3803f0be6010c13a80410cc20c645d18b9b16be2d045c982f5049620ba1d1c9430b6e17242d081b120ae1ac435786a30cc217cc2f38655074618ec485869d0fae417422a905100d94176266845988b201b23ebc559008200fc021896b12ae09d418c86090d0a214445181cf0fae163a7d9c8091f65416e14e82a113b940fe17e88190eaf1ffc3ab490b92861a5c2f383a30c7616dc2e481b10aca415c2f9903f047e242c11e50598cea41563ff87f50ca5) (q (ReplayFast.packedGroup 6 0xe6c19385af0fb21f6c3fe87b70e021be40428001009923ae0d88075012a222c1b58b491fea0dac2fe85590ce21a9447585a120c523ae4278617005e350c31a82370bee23ac20d8164969317f42ac86710d4a214c469821d053a0d043af88150f8a1d2c4028575059612043604b2d88c61352594c21d12171af47be90148f9f1fb43c4409580ea17f433886a50f9e16dc04a884906d6222c3fa88c0812b013c3e780750bfa19c43528059005e001c0d8836b0e76222c04a8ff50c2e02744278b290bea08dc31d8b2d02ca13d429e86c1100a201c40a88090ebe1dbc4858c5719c605bc678490b86d61a9416182bd12162cee0c3839c965b00cc0ac84269653001c02c804f013a185c1b585a1035217f42ac86710d4a00bc0128031047a17dc13d863311d6059427a86c1101a201440387ed102a20243e5875f0ede15bc2868b29165a2fc462b8cf11a2e02c401b818907d20ee2596c90b053a22e2594c36b05860e6a485c8b9107e08741a048eb8012001c274814c909f00bc004800702d6058c3efc4e1029902562fe85590ce21a9401988d3012a214c10e829d068210243af8815100a1b0427a84268f9f01d43ef85691a8609ec2fe802f06d619c435287cf1a411fd610e829d06823f9c3af47df9a8609ec2fe802f00660dac33886a51a261f3e35e82c30eeb2044777839a8e771a947e386bc8dff126c334409591a6214c10e829d068218347c64075812a01d42f685ef006200cc11e8633084502560c580948b0f0ad433443998cfa0e622b6c1cf0642386204ac033128625042ac80750b4216dc4aa8095109e183433e839911421a340e7858f0f9a1f3c40487ff0ec21cfc2b6409580660254018888b0b0e08f412185f502be109a2c3c84f119a1aac10e887706ca0a741a087650fda1d0403a85b712aa183413d8d0704a502560c580948a730a941b782ec831700c4073c28d044a08f204ac09500ba013c03a85b70016079442789550062039c43b867d073222840e78e0081cf025402e804f00ea16dc00581e5109e255402d8031056e039c450833b039e0c846fe40e78066250c4a080950cea00c4073818b0a72380c1cb8da68a7300c411e82430a7208a41b1875f119a205414e874b058d039e0d8809500ba013c03a85b7001607944aa827b0c66062c073884f0c1a23ac37f869700b2001c0278031013a1f7c639418b909e341c03a86930cb60adc0c5456d8a72213c018827b04a2086410e824106da233210fc29b06420bea04ac0e7012902862f5863a812b213c03a85b712aa18342d08033128625042ac873b012a228434681cf0ad6163c13d87cd10121d8429c4095806202842c380a10066250c4a0821f0e760e6443b856d0362213c03a85b712aa183402e804f001607942ac827b11d61bfc3fa8dd5109e18341cc887711d619a422e8059005e001c0278bc3013a25a46258b3b0d0a025415e87750ca61ddc3fd46ff8dfe1a72475c29905562334355821d06ca0d0412988299ef61d923fac6970fbf061c497827f8a1a155a050c0331286250410f873b073221dc0d4856d0362213c03a85b712aa18342ac8059005e001c02780310c6614e411e82430eca1d8c10c82290fda1ffc3a087f504a6095c13f87df1052028463c82c3189520a61cc8877119a0a7442785b712aa20a4012831f0d2e38244758c011b9e046c1f583b891d7233414e86ab00b2001c02783010cd21174329809d071a1a2c2c58ff511fe129463f47df830e2cb239dc84f00ba013c03a85b7001607944aa865b0cfa1a4c43b818b1142073c1908e1a8317213c02e804f00ea16dc00581e512aa00cc018831901e61cec2118429081217d420884f5047a245413d86a908c2134c3d887ed0e82062a39dc87700ea00c40198633047a08642fa8229084e233428386ab053a245409f8f20843f039c10f46ff80b6002402786690632127408246e787de069a36bcf0b0ca50e6601780310731161e699863a87330a8c1cc456b8c1a1a340e78f9504a9062e306818b04a5159e40a873a8a7300bc018823d048608641148363119a1aac7c5834111420a6414e887707330cc4175421f80660164003804f014232f203ac07500622e0403a8033128625045de856917a9072e0f78b8e834f242c026407599e633bc36b8955109e1834019894312822e0c33e81cb00ea069c5d18877189a03a4427817d105200940198d43031609ec129873b102a1ee410f847d09020e641dc80b50a7224bc228850d08510ee6026890b01150e6602c8007009e00c404e8bda843f0164003804f006200cc04e8c8c834f255443b8d4304f60a34427860d031633bc0be8059005e001c02782530e7620543b68095034e15a404e8c54834f01640178007009e00cc04e8c52831700c410c821d0ad60902073cd07109d025616182c5073101d65c1867d10ee00c403a8cf301ce025414e86e71199039e02c8007009e02840d340958396039c42780950396039c427821f0dae2554306805d009e002c0f280750066250c4a08b83077219f443b866b0ab220a40128031189a03a402686f31a86200c13d86ff04a61cfc3ff87f5031611dc0458c1918262ca42c38652831700c40198e1280eb072c0738033128625045c186d70772255433e887717f6350c13d828d109e183410f88eb04a61cec39e881510121db43b087df00ea) (ReplayFast.packedGroup 6 0x405a1d1ca3f14b20f6c51c83cd1d361b6c73a41c794b22974372879b1896042451f898314be156c3458fc510361fb43e8878b038e18342c68c131ff6070c44d82470bc6294c2e2806d07460e3c44880bd0f8b061c6ea43a3814e227444c838f1abe39e407b83a28bc73f1440d87ed0fc2204c40a87c50ab61a942fe866d0ade3f242f183b509ea10242104c13871e3a123cdc6af130628fc52c83db1472025c1e68cc31782304c05246e58f36310c70b81e900c61b92621c5a11886018c0f48e1b072e36cc61f8c4d871e3892621c983147e29641ed8a390146025c1e68cc28dcb260c51f8a5907b628e40518097079a3272002c6e500091e6e2d08a5914ba16243cd8c4318970e3c7194c4394b228fc34589830c1a1abc621869b0432093432b85f71d6a327403e80a48f37168435084b714b2162451f868b1306183435282471886297c48588190ffe1e6c7c24c438d4212dc3528a3f0d5e1b7434d867b14a6133c2fe851508be28e45238491081613ec7d98798987f1a8435786dd184b150c2674c199052095a1d1c3e30745305e04e8c1380f601f42fb4c019b1236cc0b78c9697f733540b78da297df0f642b083af0cd12f8633480e317452f6e2f78233046219a45e5c46908d6008a5e1cdcb1cce14bc7344ba38bde17b40418fa6971f372c72183971c611e2e304858e8db31a9c30784330db23afc3c54b8381822ca25afc225018209d4795823c969f0eb41eb4b498cae1a62594c07d013d02562af81e101292c5e35486ab15012b6633d85c10d3124f635486a7160121864308921808a12ca485c60d0d0a1b6247cc5630bde070411e48df8ab2156c58b48d39caa0e5c6fc48bd8d0a1a1c56f48959c5a092c66948919972092c712483f866a20fa445c33501fe0c622bec67b1dd215f2440c4af10e3196434e48698c2218244e44861896612bc1d783d690b7132c56c4857825604a434e4853899212c2424c65b10871a6434d8137067520fe199806c90771724199869a906b015400981c0906332dc73b842d1ce520ae020804306391f662ad860d0d1a1f623e5c5fd0cda08743e54807a00a201a3ecc1cf0b1d1f2e30887618d4a242a35ec66d0bfa15b635286bc8733157c04a40758a7a0592000c18b0001013e7058d090586390a000c0750066250c0d8800111161d842af804f070e2eda027c05b00b2001c027839910d620ac3e585fd0cda21ec7fa809d10c215b40c8476180ea19c444580010abe00cc4a1805b00b206c41b58761108620c442485fd0e76214c7fa87d9032220fc3fac18716e11f6628a883b106a04fc20584fb1e391d8600085ef0062222c03a836b047a09ec33886a50066250c0178b5117020b0c1cd876f1012201c3b086bd0e8217f445e46d388163b3229cc02f00622d1c5bd82c317390d5e0188240800301d40198943036200041ab888b0d9e013c005805d0f960e640f18389012a389429c8843106221242fe866d06ce1cea29cc53906ce23040e788808a73184435285390d12073c369893d102617f47f447cb8d4a21ac415885b0bfa19b43088367165116c633e8efc8a732244336889486af0d5c027805d00161f640f180950066250c3fa804f00ba002c0f180310066229c429894512b20e2446985590c1a1a340e78e1f1bfe0d9c10e85691f1616c42c7435780b6016401983570f9621a21abc7d910d23a44017803106ae14e44154357809e017400581e3012a00cc4a1802f0062215c29c886b10e2156430b83570c6a18ec42f85a104f6025c2b54857805e00c429c885690d300bc018887b0a7319f429c47d98066250c1cc886b10f617f43368ff5004a21a43ec886090d3185c027800d00be16dc2cc859717960f52430c85b06ce001c02c804f013a20ac352800b00ba07942b68869030e1af4644880710121dbc6d9824b073d15b6438885b0012001c027800d00be145428b8863029a0f64430885f027e025c1e68c6c800301d40198943009e002c02e800103c602542b688df0d9e016c15b805d06760e24338836b112a23ae1908e4691bf016c15b805d06760dac338889506420dc47214895912222542fe873a8adb013c02e800b0002078c04a805b056e0cec0d8888b0fea229c1c488530ada25623fac3871d211d7e10e8f8a8d7f1a9435f4741843a3b7a1abc02f06ae0d3c1a6874102c90d5e017816b02c60d5c3a0c41b0bed02562db8bc680030adc03a86a50066250c000809511161d7c42188bd16d21d023afc17d00ea17f433886a500620dac39d86bd100a201c40a88090ebe1dbc1cf827b047a021410c8edf118102560d880010fb200cc4a189450362000404a87d980b6016401987cb9fea06442a2853f085108de11b85f6812b01d41b5888b0bfa19c435288530fea234a000c0750d4a00cc4a181b10002210c1b58095128a1d0444588bc8e8318440198943043a0a741a087650ed21fb43bb8741103e3f1449e85b7178e02140e1827b04a102561b586a5005e00c47fa8025117a087414e83410ebe1da440a87770eda1ed404a8921030e33c41ce82c31b4d025602d805900ba017c28a8517121223e446f813f1f0102162db86150c6d00961c08e90800301d404a88eb0bfa156433886a5005e009401880330c460dac39d8da71c2633ec60d86bd022e02c440688070fda20243e5876f0ae216841f68d4304f6)))) (q (q (ReplayFast.packedGroup 6 0x1b9452f87871471200640081c69d731bac2984eb589fa3be2400ca4f1306116c51c80c50182025c0c38c888f0f200440d87cf0d0a183404b86d9086a102420583cd148e28fc28984671d211b960e3898314b21f1451c8a3f0d161abc21c860d012e0f3421a87871f2616342d086a10dca15042f486dc9d23140c27548d3930628e404b8cd30146029405e801700f237e4081889b9b4205b46bc41c7838e162e77d8a5c848f144436241c7838e091c3e28a4f130619bc27e858b14a617f435d88051fb6225451c809719a6380452784fd0cde294c2fe86bb100a3f6c44a8e551d5e38fc1c888d302be39b244ac51914723864523458b89fa19bc352898314b2227c44d855d0cf61a6c34e85c500da07a444a80bf0b16334c04b8a388b171abc2ad8519093e3d8451c8a470532025c2308e191986325c3d7858b20a922567488e3f112a02f44694e91896e13f428c8a39148e38647ed87b91cef061c2994e2d8cf21a6a70fc2130b9538662308c4b8816134a3e2c517098a0e8c44083d70bc7007c081458f81b2040a285c51314721b4c52343a3896612b42358102848f071c4c18a5f14b2200440e86eb0746091c52e866f0a16227c44d821300da172c061867b0d3a13143e242479306297c52c8801103a1bac1d18a5d0cde091c285c6a10d36131433d8a4f14a613f42fe8fc8874719e4362869d09ea142c25b83a3149d091e52c898314be200440d90190d0a18342d0858f103a1bac123867b0d3a12dc2628a4f09fa0e8e299817d0745091e2d0898314be29643068a530bc6091c6254e158cf6172a709c5fd0d81384610e83489c0f12346bd4c4d82e237e20e3c1c71306313451c86af14b228fc345860d079a025c70385a10d421b9425b8409086e117c704c78720421242703ca59147e0f34357868b0ab62af43e9901f086e102437282130f131e242e54e01817e028a626c1c71e4e29647008c4d0b120f6c1c78e749c03260c52f8a591002206c80c8a3f0c1a156c55e8a388f8b293c1d1c38f0f89071e44f83a3038d37fe1d383d8874719e434e869b0b4229644c184b7147e183422f83a31a0d37f61ba8a2a9b13001437843b9804e0ee26a1c6a520c934ce35890309a431aac81a42498c26092268bc50d1e4934463528f10982f00fc60b4b5f85162d7a47cc55d11f1341e2ad904c9a0b1a9481b4cfb8d623ae22e8c5d11e192cb63528eda8afb15742be456b8ab615aa55ec68b1ff5242e3088f78902b01147a94809808a3c1a401c6ab1db92006353890a804b1abc01247ff8d5e3f023a0c6ab0e81146e2ad851a8ffb010c82e47fb84222af23fcc6a716591fde354900c85df04a417747ed80823dd23f5c6a71d811f8e24c8f5c8f8f12647af47c1841a3cc21a2c6ab068915be2ac856e81d700a4075458d8ab616320d6c02b035906be01581ae835700ac0d543bb805a0eea044c0270111021e01380868117009c04540fd807203f204cc0370131074e01d81d283ab00ec0ea41d1807607421e7c03d079d1b5635386d48b1f156c2c7477b90121f1a37dc8150df51cc63f187308e071f8c38147778ffa1dea39bc7fd0e6d1c6e3fe871a8e231ff4388475b8eee1d6a3a9c7770ea51ca63bb87288f3f1f043cf47958f821e52393c7c10e4d1f6e3f68ff68f931fb43f5474d8ffe1d323c9c7ff0f251df63ff87c88ed71dac3be47918ed61e423c0c76b0f011ede3db87da8e931edc3a447398f6e1ce2399c7b70e651de64018778800b2004002473590021cd2329c7fb0ca51fc63fc86528e3f1fdc32946fb8fe2194a091c71f0245013637d804c8df31be402646f38de60132378c6f100991da63b48777103e1b4267cc6010ab63eb267bc13f0686194435383450bc2192c2ed86d10f5b205c40487ad09b533be3538fd486831aac1a043498d560d221a1c6ab06850d1e35583468d771a9435d46c18d4a1b0226bc6a909ad136e35484da89a71aa426944d58d5213522b8c5590ae115ce2ac85728aeb15642ba4b4f808a2d3a594c03f165133a60208f8699c71abc7484bc7807e400a356c55f178d06c635681b0991b01148194c7f8d663b5263ec225207531e63578ff484c708141314c7380863dca636c55d1f7d31560178f708b2701142c94c5380823f42365c6ad0d95310e3078fa298271ac47b44b838d663d9a58bc2091e85078e02181e283cb010c0f241e78086079a0f5c04303d50f6602283d887bb01141ee43d7808a0f5a1eac04507a90f6e02283da8dc31abc37046df8d5e1b7a36ec6af0db91b8e35786e283d3010c0f444ef8d6213ba276c6b109d90d86359836089e71ac427944eb8d6213aa278c6b109e1068e2b181a2876715841d940a5807e02922cfc55f0b3d04160208104820f0104083410b8082042a084c0410211028e01f80a2813b00fc04e409f807e027a078c02f01e1040e02081028aff15742bf45818aba16022cec55f0b39166e2af859a8b33157c2cc45978abe165a0e0c03103810f0e01983c286b31acc1ac435b8d660d6a1aec6b306b90d7e359835e8b0715742c146c58d5a1b1249ec03f170520d63528b1690271a9449e47e1806220d23e8c6b120011e6e0218fbc8f1700cc76543a3879a28e20e3c1c7074618823c4c55b0cf61a7425b845f20991b9651f86a10d3612dc32c84cf08be12443ce87ed0f1210dc2058a4709fe) (ReplayFast.packedGroup 6 0xf541d783a71e72160416788488d97142c51c851714be183c5238f8714ba1b2c3d98f8d903a3f627c3c60f1fb2205c7da86d29eeb05b46af4f278a1e1b1252ccded1bc610b4644450b94721484285851c91a7157c24f8f610b2e167c0d088958412078a285ca4f148e102c28588d314ba19e434e831f030e13dc44a87b51dde0e741b186cc91a7065c27c88d3094a2964335867b14a622542fe8ebe9d83203c35d4a5989f21abc354855f0d3219a42da8f270532294c2ac85fd0cda1aec405846120a9234e0cb861b0b2e16d452985fd0cda1aec4028fdb1129142e0cb861b0d5e157c24f85970b3e1a5c34885bf1d823d840e3c1a103c5065e51c819711a6142c0e38a591eea28fc1e68e9b07f20fdc7c0c5030a9d065e51c8a4711a629647ba8197147d3dd646981c70996142c035806907460fec3508f698d323d9e33e833a9c2b13f475748d39472293c28581c714b2234c52384111c2a01a42638467095e163c27948d39472234c5274e15947e0f3474d83f909723aaa3b5c76b0099234e2858a5911a6297c7e284f7102e3ed470c451b8cfe1b12285c50b14ba071c28d867900d601a470a86cc8a1729642858a3f1eea3da452f8fc51036406430481c70996156c51c8525157a1684350831f14b228fc7b48a5f1f8a207c77784cb09fe11342ab817d1ecd142e7ba8a590a2e297c7e288171f6a142a7becdf11bc612346a24f7594b2293c7be8a3f0d16071c51c83cd1eea12e427e866f08be124435d86e90f313df60e38a590cde3dd427e86bb100a3f6c76288951f8a297a7bac5fd14a615f62e1857c87830f0477b4f078d4e0a743688ef98fe6205a74cc0790139146e33c8e2d080e1a720e3c51b1df23a6428d81c7098a3c1a7b8c12902053c1e430812902060e8c00f83d69d33293c28d81c711a63c1c52f48d39dfa28e44c188d3012e01840518cd28a373a6452c851b147e3da47b88a4714720f6c1e68f7514ba19e47bcc5010d893dd67928e751cc63dce1b8838a9ee313442924f698a2a291c0cb8a388a37296428b85130a3628e27afc2150b953a660e38e991ebe297a7b3cf2507393d7e7838a4e9e4b0d8c1b5836713b628ac0a582a51dd93c1e52c8fc5103e3bbc18f818707420e7413d83631e0e3bcc52e4f0786ce3f7c5154e999e4a28fc52781c714b23c1c5238a3907b60f340c38de302660644031833b0a0e19f474c850509fa2972783cf25147e293c0e38f07026604dc7aec187097237c2783ca4f1e4a28fc7ae8a5d099e3c1a7aec1871ea713e425c8f439a0a4042792ca4f1e4a162a798c36f06bd3c9628c8a4709f222543d9880f0cde3c92793c4f90c9218fc26987b3101e3c9635f86bb06c617f4529836706d628ac4ed889d845206fc120489984220cea0cbc60b0ab61a2c1e68f21157a1684231819714ba19e434c84b709221e647da86ca832f226444e81969e43102c23187cd0fa63ed480f879f09b610dc0b98496832f0f34305840b08c61aa4345855b0cde3b343d887af0f9e40648109055086e10c455e85910922025c04883f103ea065c25d86f90e72074278ec49120421eba788c22f06b13c2e3b48cf69e0f19e40e38699042a172c70a86c69db701e40524e1586f20cea6fec1bf05cd1e266af848d1cf9146e52f8a471f8a205c7da851a85773dfc36041c78f12071c2668067057534167da86e91a091e263c48a3f149e071c52c8a3907b60f340c384b91bc604d474a47898f12071a61fc0fd0e2e1bc23fcc4fd1ced1e2603384c905771a8470a869c838f071c15d8ef88a371b4c6fe42bb838e1e2415d851a838f1e2452c81c70a26145451f8a5f14723f141e6845f1db5071e3c481c714b2291c7838a5f187e28fc7e288171f6a1a142ad8f0b14ba19e43fc813f14560dd42878ec28ff31fe4786c4f50d893c2e40b86e91f6a3c2c40c4dfd94ba1b2e205846109b604fc6fe86ca9e0f1e240e38a590a2e3c1a404c079178d1f1603c809e8a37291c26288810746040c06c880885771aa43c48a590ab61f142628a5f0d420e8c34e868508c216841e2866b0cfa19e433d851b13b6297452987cd09f617f43bd86e905761fca785c4630d4a13ec337905505323b343fc85d3027204fc3608a2b06c608941af4edb8d16206c40c901920423b6c28d4f07947e28e41e6860b0d16291c292846308163f0c515813f09b61ec43d790192042163476dc4910b4212dc3504c3f8f1229642ad87c50a26131452f8a470d421a74353868508c21684335867d0cf219ec4ed8a5d14a6142c27d85fd0f621ebc3d986a320aa203c15dc57105761b023c4c1c70f12293c52c8efd14be3f1440b881d1db63ed437486eb187e291a77ec61f0db93be651c8a59147e0f6c7f74ee9853a0d2276fc55d1dbb08942fb4c3f88c213dc61f84d514ba04fc33c8a2b06ea1b323c4ca4f14b21e2452f85211f8a3b6e40b881d0dd21bac61f8a5d1dab19e42824c3f8cde13f435d85fd14a619ec34e84b71ced141628286c48f13071c7608a59147228fc1e683db038e187c3058a4f030e378c61f81910b42018c3c44ec1949e14647e18a471456061c09f8ec09d973dfc35f4ec18a32291c27b88950f6a1ecc7ed901b101e1ee429984b70d3a19f433c89db14ba0da45964ebf9efe1aea400c0c101451e1e3e787b08dcb05bc29a41c7838e10e44c18a591002)) (q (ReplayFast.packedGroup 6 0x61c230840b2066184c04b8439086e05e41e280f311a6196c7fd48d3a0ce3f0c3d788d30962199c7fd48d39ff612dc357879309ea0a641528a1d0cee121482383b516422394469507389a213d481d8b11158a41cc4e550a7855619a24edc4b713b5429633e9086a1371ed43d9901b103a426a851c5e1069141ee27a907aa14304fc17b509f9c322b1284ec13f21373f6484cc6d50bb6192c1a4509786d21d0284ac6111fb1424e1518f58a12333bc535508f8cde1afa846c6810d991ffe30f87fea1170ab40f250898baa0d1a843c3310d3942162ea86c0a1070a8c19882e6a103089411f507f844a09da83ec0b1011541ee17b813f1c3229aa833c3810556419c36f503b8a1a023a803c1bf05d90c961b782a514be0c92047c5210a1a023a77fc66f0d7524ae1b78b82864b0dbc81d41c5854a2f6c5c1408f832e023c0e2427d86d63bfa047c4f50a3a04e47e1808f156a26ec04b86131c321ec47bd87cf20ee0f147ef8c7f04f61b6c13e8254811f3f0c04789a10cde38643d9880f0d761afc2fe836306d608a412089c1037e25e2047cfc302721acc0478ecd08120dc41148c7f06be1b6c803408f830e1ec43da8fdb0f9e1ca477787b90a6614d425b83ef125641ec0bc8037012e023c25f8324a0f703cc01c80f502e612c41e29077064a0dc41148fdf0482029c83cc20b052d41de2058613086d24ae0c38fdb0f7214cc25b87b51dde19644959075863e1a72495d031074124a630d859e91cb17a421147f182b20d820e2c19709ea0712179c67d0d3909f60e181cf0b3e2c2a0e2cfc305ee1ec47bd87cf05e6061c0c1817f125624a455a89bb0816025c3099033086e0f8c225878f089209f40e2825485e70bcc17bc46109a90bce35287b50f661ca4777880f02ea3f7c337846104f61aec1d085cf05ee0bcc3f8432591ca111c7ef878f04f6112419283a086a30d443345073830e403282bc2a120ad37f63418dfca0e31aec3a286d4a0df0a8480a506d97b60d7a835c6831ded41a62ee84d2a0cf17ac1b0815906b115ae04b856aa0cb183c78a506381f60f3424b505d824a040a82bc7b50f66406c40e88030bb63c52826c1bf0afd411e2ad868d20a940ee152835aa06f1efc36a500b8ba61754150813f0692409c8055035812e184c12946fb8df62012818c27b1fbd3ff61508ffc9ff3073c7124fcf81f61a3c22f8fce830b272c54e821d08c240a20c0c4f50302061221dc5f5047d06164c9866f08c213543d887af0f9e1e4c818817d02c60394243852f206629aa0c0c9930cde118426a87b10f663dec3e7880f206206040c286bb0baa173421d48c781f61a3c25c8ff88877264c4638edb14d6025c819825304ae2f9c21d81f1077140ce20580970c2610ca818d00d14d5405e1508342a02b3c6c1a1501182560422806c40b012e135c0bb87290f6907a610381e8a00b187c36f50038bc2136a800c2a505d13fee1b88eec9ae310e429a4ccb9ae205c46654ff7824e040a7fac14b1d793f9e20884249fab052c7bcc4110a0e13c27b9c2a50cd13c9633784b91daf1afc70ac8070a65297e1af822f071d291e40b86e90d7514162fe866d0d75091e03d80a4838f08a45c141978a0a196412381c7032e260c5234197838e14140cb8fe91fce297a515c4611dad14160cb81c71456291c7f4850514ba3c947418f731cd928ae2828a5d032e071c51c8fe91f0e297a4c1c4111d2114167938247848e28ac12381c7032e3fa452f8a4f130628e2123c247149e071c2828a5d0a0e38523fcc66f0d0e12e47ea8532848f291c0e38197149e3fa452f8a390816118427b84d31fb61ee41238a5d1ef21fe452984b70b6a1a627f4c61b0db93f9e33c867b14ba294c27d8f789f7f19dc82a4ed78cde13ec6828ed709a6205c7df4fd58f761ee43748ec50d7617343684fc79d8a134c7dfc5d90da13de633984611a0a17f440b86bb100a3f6c2698a3f8bb23f624edc5a10d3116062d083c50b2d142e3d984d4838f28e4285858114be071c4ed8a2b8cf229724edc983149e144c4c18a4f0c1e28fc22f86870cd6196433e867b13b6294c2ac8f071f7e28aa4c1c60f09fa19ac33d8a530bfa3f1a248c0971971071e28581c709223de452e44919472160452f850b038e144c51f8c43102e1ba40cb84910b6a294c2fe866d1e4a15b2248ca390b02297c28581c70a2628fc621881f1dde205c37488192042206c7bd8687032e183c34c869b096e0c7c337845f0922124c79283c50ada0e742cb859d0baa05c430e81c304ae260a0e3c1971472160452f850b0d62157c29184670cd2071c7ea850514b93f5652985fd0cda3c946778fd18e8a15b27e3c6bb18db20147628fd8838f16d434c849f0b2e167430e8c6d038d3f0630e85969f7f104427f8ebf829613c22c0c50b0a32145451f8a4f1d7e16027dec29d06d23eb275fc66b0cf219ec52e8ebf14a53ece1d383d49d733ae440745818a16145428c85809f5b15b47cad00f068516060cb858114a628fc527850514ba19b475fc5fd097213f435d880f0dd639da365c5bd0d9516062da85810d971b2c34c450b9472291c285866b081619e433d8a5d1d7e294a365c61b07f2101c2cb450b832e1b2c2928a470a1628e47ca858114a6102c3398f2714ba3afe2fe8ecd09f63afa7cac4cb0b7a1a622c0c61b0b6a1a6c2cb8599040e) (q (ReplayFast.packedGroup 6 0x4654644812716822cfc8cd919da26a040a8cdd1951912049c01d8c97007a330c5a08b3f06260c441858f6f095204128cac03b192e46541898cb8a32b00f46618b3f232a2d0489a810b095312a433451958076325c8cd803d19860c440d0919503cd466e1028207233332941cb8ca6a32f081c0f351958b2a1a62399c733020531560928c5486b307047b6820f0b3108c6158823106b122562cf88950b2d464e1df8582a323031c2114ebd8296141c75e4fb18c6217da67dc6671f6108ce2fa8231046633ea8c7c46309b5463620884eaa31700740e051898c2a16dc31a518789b61ecc40e8c429fa33f44368518588c6460a55ec55b15793aee093810486c3199c26e84e71d760d828c1c4f923031aec7bf8c4a8f571eac625517f887e102c30285fb09f21aec4068805101e1f3c7ed86eb08661b9426b41ad83f606b28bec5190dc545ee0948108a2f320343e486269f6313cc20b8fb0a2ef139c75e5175827e34c2609c51318251d1e2898982853f0a7c6c4428783fe02cc0438287175a1d1a8b9c6d10bb60d028b8c2ab06b145be28a86dca2db16d434f516b879a310c40d87cf086145a609f80fb1a61459e09f90aca2cb191431f86430cd61d5c81082fd09260c7c25b869ca2c70f346835161977e0e6a8afc6af22bb0a8c334515b8332078a8acc20f0b95455e09a9155818a06428a9c2a901da0ba28a8c5a30add453e0798316a29b0cc47b2514b8ce20da42b651498262133a8a3c14b228b119c7bc41c58d6607128a1c4fd1dfd2b065608b0aa2831f640e787d50eb60bfa89fd13b02560414674849d061e44e289ec5c9000201b289dc0db01ba44e6348866883570b0c0d55137820e44d606e80db0cd143d609590f4a267167c2e55131856208c41af41d38b12074a897c027016a1bc2896c5f5084944ae16e80f08e931be43a482868b5b14bc75541ad807600ac0ca904b03a61cd439586f10b5a06b27b4c405080601ac0348f68a25342ac267512780d6019c26750ab80ce42aa892c1350321448e14b821104261a8288dc527223544862838fe6a23f0fec1ed511d8bd2109288dc06903214446311902ca217188c29386f5205a1bd4888827b0dba17a42f5910b08494466782876d0739445e3128eb2a09700ac2d485a320954456035806308b5444e2d183baa223188c71f81871bf23bf4293910f81860a5c0338190a21b0584120510b82be08fa7d0c5fb1f4144261f38448a20f031c22d8fd380d60a5a13ec27d1fa644162fd867106d615b2881c2a30629440630e81e10b311a063408ec2a1ff07e4015803902261bda38fd0190e3d43f638d80fca1f7037c33450f9833a070287bc577038143d62518104a1e719ec2bf50f1860a19a2399c3110cd11c163998704a1df15e41e147158e661c52876c3a71bfe16d41e1470b975a1c2a04cc0710131404e7628f05202543ae3328318a1d3191c32790e78da243967728340a1c7082c0e04fa19f421aea870c29b06420b1a81bc4f9206d437e33784fd0d7d43760618f2c9f7700cc7dd50db8a1a109286cc4fd09f62ba286bc467095d435636b8740a1a741842b750d18c960d02867c3090211433610e82529bff0fd46ff50cb832a06aa864cef7078237fa863c66d1f914316183825f03d13c7e10e8f191e3e0d12047c507011d3b6676c8534a1870a947fd50a78d66429a860c42d092d42a615590a8a0eb41d417e50bf824e042285ec0bd0145023e286808f0a411c66075870f0e3142ee6778aaa98f705cc63d50b98e9a0b22047c50d0a0e023a85ac31f0739023e0478aeb216a2aaa85bc22f125542d60c38fc31362025c1b882291fbe09041058297018602fc64450b383f61bda463c2ab0702231c59650af897214ca047c08f215e3bca858c7030e2542be1be808ea15b0a741b28342a157018414b50a986fe08bc1b0509f81f61a3c839507b86ea3bca3f8c2ab06fe1fc2805c13f2015023e286808ea08f0364082418185560e04833408f811e060427a909e811f023c0c0907a811f060404782ab208e04e47fd50878c921764269504789ea0bda047c4d1011d06062689047030141ce190829b05f91fc611787f11e2141be1989092a0cf08a41b88358a08f1b3c290503b903a203c814cfd90daa173431f86ba830b04fc0c2501581f60bf2806c21d1d91402e1b39014965b0e0436f48c78bd60d820c0cfdb0f721ecc40784d109ea06045938b130cde061c35d86bf0a6617f41b3836b096e2c7454f8a1f0cf6421c81d4181918e06020c2c367165906067ed87b90f66203c27a8181027e2a7454481870cde1aec35f85330bfa0d8c1b584b7152227a433d81bf0d3a090419885eb044a0e1c36f41818f66203c3da872909ea06043ff818516222b144e581871e310616230866f030a2a2455a89bb06ce102c10e8d20830b061c35f836714d640344c94181832e1ed480d87b10d461ebc35484f508c2060454e818520160a84814861f0686086436f836306ca090411f8a1d034a06d40df8f6b163619cc2b890470b42166459041818f66203c27a866f20ce2a240c083630d7d419e1b3906e83031ecc40787b51dde13d40c386bb04fa17f480589e9152206040df88d3844a0902463c4d10f5e40844699067032e40ec58888c715c1234e26887b50e521ec43e786a91f86419c0cb903b20e62c4456289cb0272) (ReplayFast.packedGroup 6 0x105c011529988da105427552978822109a94ac4111ea14a0601083af25013c8e2298f22a5234a4433384eaa52313bc275865908da0b9c0da8b16a4eb4a442b64b2d965a17ac93a529386ce087435e9291a01e3e2a947c3670ada201478286891f16176c7e8526b900a176c935528d827e3f6436a85db0bb21924690528b9d6e4404944c3fb07a94a1e2b692858e8a1faa871c5031fe91d1e233874688b30904871823e88af115c22c5283a296403c84b524b85563fea825c5ab209544f62e3913ca0db1acc83640818be20202523c5fb148d02260f78088a3c307d48f042d1825e0b427a1c4f71e853c9627e8f2497b71acc5ed4bef808a2fba3b4c6890ed145861b29160a3270ddc8c952178bf6492a8fbc6b323ed45de3cd9216a2d7183c8b551418d1a4502874c4dd22ed175e2eb90e8a503186c44a527f8c063c5292fc11524bd1cb6020872ca3cb04648f251cd83de47320e9c1f503a506ae0fc81aaa1db10048764d0589f6341292dc3fb24b549561079254a1ef083c87b51fb824a47ea8f5c54123d5432e0f790caa25704bc89551038662440a55ec60b157902660548098a19f04a486747fd840a1ff23e3c3ab0f8d456e101915a862300dc1884b3f87ea2cfa93ec3ff237549ee1fb8b4e8b270fd42c947698ed23e2a040d0fb0102053293cc3650502458293bc36b05021dd48825275870245c2523ca471e2941061549040a0573ebc815814306bd49ce7bd9034a05f15742088d33084e17dc0a28149077e40ba8b0d16123cd49c61469080a4df0df4769526da036204435f526b9e0a0d028c9c683037e09048c9822b044e008c15480ed05d94236208850709dd0de61bc908ca4d317342ea90e6a4cf095c2f08436a483406c92052658b8221b281ec2112079498e2bf83c2a4c30fdc1ed525f891a033c07e525d80720454224525b8b2a0f5a92cc0c10f89495e26284b2a4ab15e40e0525382421122928c135018a3eea789c2131e2501fe040807f0bed410615380228e5b049c82042ff85420bfc39683409ee71acc7b9524f9ff63d44926c14702863e9a60bc25d017e305a7cfcf9f0c55492e1408628a49319e4793524787ee0f5a129c60704a549162da9100a48728bc4cb8eb71535490640f8fd8a47f205c7719016a46f049c91b810508de13aa1d3c1b703450ac67d3878b074e19a41588022a47b20343518574a4770aac78851518bf2454291cc0bd0f8948de09391d9208e13c291ac4670a3213aa919c65b062d48c61e685a31a0d48be2558104a45b04a41848102a4572eb48e450fb81c243ea913c071244d48a603380630321489e0548086a44b100c036522387f201b2910c69501a9487e2a281908f4f1bdc3d384c0a43b030404f4c2587f204d424f8c24a4371c04043521980e602d40d3920aa42f00740f182af0cd148566398596a427007c1ea521188020f0a907cef7038115de33e8576a41b0ffc267520b816a021a904c21500d9481e09a9205817a0642901c5c10c6d480689a8104a3ff0c3c33451fd87f20f528fdc0d1020947e618086689e7f083c79f5109807a44228fbc67d054a3d828fac009002201b28f9c19d056947c6003800f00d90b7e16f82cf0cd147be030806306020b3419d42e1a26a478a168c0f105a20b8433451ed894247a28f5c4030256128426750ef880243ba8f4c12b208d479e1b287409d8f1a241908ec70da11c161bc868084bb097413485f68113022438290caa3cb033416180ea8aef15dc7b651e38256128408251e180760f9c2c486f90e7207528efc06700d60f0c00f80f0a3bb008400e83c300d203c28edc06500c60f0c01081c0a3b3129c06e8104a3af0f6c1ee806500360272784c0651e1106be0f78195035d3ece1fa8fb29e27031c78951d58ef61f328e9c5ef23a52de619891a8968b010402190ea8f5711843d54b4396862de45ce82c51689474e1208b7b047d47461be86570d99473e05a808a96eb0b0408c80ea83972dd40e58b7ea39b0b1486551cb81624726039808696f715742b190e296872dec5a382bf16852dee16082c316f52dd60fd81f516e93cbe0ca8f2ea38f0b748d451c58c663d7a47cc05911f146a62ae856323511d2e782874a96b700f401c8b5aa387198c2af856107ae12c28e0c55d0ac6083c0e051bf977a11f45e451bd852a18ea8ddc55d0ac20f0a8dcc55d0abe3d7c70f91a48f6f1edc37c51b797922f142978b70a36b168c5ea51b387fa0f0a8d8c55d0abe015c02a85caa35b04dc0368211235946be7b68272a35b083411e51ab8b8e18d2829c657080a414a8d4c20d0381469e33a8569058d46965b88ba1072e2e628d1c55d0abe468603480670b9523e603180c311f1467e3da901b0685422640688050f923c148448626a33710143199195818e116a826c67f1d852c5e0a48145004521b6341904c862300e463383110cfa00ec64b8b170616329c188803d1986315462b9195199a1e2c33d8691197a3db44368cd4a32b315462b847d197a0c4401e878b19852cfe1d383c2962f00f46618b170956334a58bcb17199a042c18880d118ae00f4661878b08fa32f258bc03d198600ec64b8b1719aa0c44095810701a219f43c586950cf6315c65e8ca71eda21b664782c30ad221b2188c03b192e00f46618b41167e465409584a307f244dc020831106161a6c2ca8beea32b))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac308821d0fb54fe607d8acca7ef0ddc4bd43f387e61122946ccf71dca4a329fad01b103e1d9c3d984630da2176426d53ed8c224fb2947c2a1251d4fce1128274a7e318742cc53ef846a17da9f6c60f13454fae06992c88b3718542cd53e98b7218541e88596a7cf104c21242778be609da9f2c229047d041e0928106a7c7025c65b52918822141c94853e1812e41da9efd2691fa14f7610e900ea7a34f4436245b38c2a16cc2cb53d580224f52807c341201e1b029edd3b9205d4da60858c5326d14f661139254a7af17ec35d53d580a603c237dc5590df614129e9c033084d42e685c880aa7a3196427552b3839e1d8c3ab82faa0d3202c40290551fb641a23ced2b30f39421677186e9210a0d029e7d2590849291e3018a46a79b04e47bc5385920a241c2fe9384a7972eb404546d785421aac230813f2792136c2eec5e10bba1b5c40153c9854204fc976474b8e960b2a873c611043a439a9e3c08d04f14f163e7863b087240ca8bed17d0bd248d29a0c13f09f63b243b3901b0f6620449a0533188164cc29a0c6c10ba64d029e1c50723194f0633392ff082a13ca1d9c3bf07654a6e94c929b09d54efe0a4841709e54ef60ed92bca777183c36853b98bd608fa9dbc507252d49b61b4926ca76b0a7437d914aa76704fc78d900ca6873dfc9a153b18bf21f6a9d7c0bd013d4eb60a58ffaa757146437152ff855a4bfa3d0d2350bd24e1a3add3931e964e1a17ec2fd0eb61e82169c2d30cd14ea6275815909e54e9e018802f05d94e9609f909b09a94e7e9cf89e306d62a2a747cd1d1d5211f474753a39e024b429d0c2a502960d6a2ebc6a70bad4a3e934928ea2e70f1475b46538d6218647a345df8ec6177a2ebc5d70ca6415480d85df903245ca2ebc5df0bad49b69368740a73f0d9c1b28a0c9fcb18647f2539d9cd2398423e8d08a73710048dd53998c323b729cbc6af0c3e3f929cac4110a0e48d29c9c5190dc13f4e0328fd2a7231abc30f8f46a71f37c49c6cccd02e235ca9c5c51d0dc14e2622783c2a70f146436e5385a3262b9a9a8cee30d560d9414e93510fe54e0e22f85d0a6fb0a941b7937ca5d3102c97452c786ee0a94114924f048206d48154895a58e22529c0d0fb00fe05329bfc37514bd4df61c18f10a6f713d473b537989ee3862197c2a301de0cbc17453778c36165a850c4f7214239da9bac7bb1f6a0bda850c7bb1f6a4282965c28125954dce3f387e50fde3b8c2b393719dde4bf29b7c2810c0e18aa9b6c0330062160a9b5c1a505954da62378f78a6cf11440805365833208f29b1c12f01e1040620890da81c7040423580e2a6c31d4c40852dd8c320e3a833c38f20cd36261e58d889e1f109496e84268ba30d9c35282a10d1e1744787856ca6bf17b43344d11854219bc688535d87e61e9a9adc67d054a2f6c798535986ee37f29abd0410cd14d5633786a526a7117c97a53518bbe193c1a04d1188be34429a7d0e107364d360d2934b84f608f286bc4c521ad4d2607981c306394d1e33e83310d3d0eee2b483baa68b00bc0b2534389f60bda9a0c4fb09ad430607d868f218205ea99fc6590d3d3cc61528f30a67b0fc422450158d1e405299dc03b006e095299cc38f038d4cde155837f20cd1cde39b81d4a66b0d9c999c66f09f64cb699686bea663184c3ed4d118d1e3442997c32105914cb69938804946f181451b53279e0a3f6c1b39326a657010c022859ea65317d411e52fd8502181c98592fd21994c9e27d84d8a64b052c86144458f1a1112991c37121c54c860cc8318a63f06640f2531d86de438a98dc0cd01d51226014802d09111dde3c7877707754c668b393178ece1ecc98ac13f25a14c4e3028628a5eb156c97a422d855a08b2813d02721594c4600f80210b0d1d463ca8750a61f105c20a9041004606d417350838cfa420a986c23d081e43ba985c21d06894c2680c8abca60f0ddc896823ea60b119c33453039fb63c1426c530182da0e7297fc2af00454bf60b7839ea5f70f0c21452f983c20c6297bc38b25794bd63459054a5cb143497392e4a5e7186c2cc52f181a603c2977c0e905914bb635587af0f6a415480d85df06914bae00d92bca5d304fc6904f21879a3c8455e52e786ee063407792d2a5cb17ac88e824106ae06e479152e38bea090295bd2b702994b860188242a5bf0534069816a8dc7187c1c286e2a5bb11341e152db803e0532803d0fb02991a0e341900683bb07743564ed198fe3b447fd52d9836a090296bc2dd04854b5606c922c94bb297414089849aab35540b88caaa5a714340b541c786da071a968c4610816136a119c23319f60d7a385c70b013134062408d00a59f17a421052cd87fe0f0a965c6070c5148ee2da859894bf0dfc91d435b94be0d6a609c50318254b2609880f0a58f01141e98022a58b081c0f252c38b462c92960c43908514afe09581049fd73fac2fa84eea57b09cc5e38278a577006c04f52b9885210940198fae8b23182c1e68f210b214ade00d8470a56b1aa423087f2a56740642c852b1854606d411652af82520412956c5a10c514aae0b78caca553145c77e52a78d123b1478286d10bb63e2a116c22d03b6068a952d1011d6e0fec646cc8d1eae13c2951c5db0da14a862fe866d0ae14a7e281929c85f305b417c52178c0e485a94ed299162e13b4277846f2537) (ReplayFast.packedGroup 6 0x358e2fe866d0ef61ba42b78505076a13d427c8421082222d265fc5fd020222ec46b8fc5102e1ba48a1424d917e3bec46885fd0d4a156408088bb008a010c01f88c90c0a10fc65f88d71ac619fc2ce859f0b421874a0a8cc71d2638a441987e7085e09347674d638bfa3f142d19417103532fe08088bb119210fc45f805500ae31bc33f85cb0b463a9a340d16b0cfd04062a08681020222d2642c5b50b39318e1e6867e8d031a0429d8c6298df186c9954c6389f649bc4684bfb97f637ea340c8af0a8214ec6318543008a010c008800f007e12dc6b18cbf190a05b4637814d0a2622c41e6867f0d02167a6b1c1711bbe10b46f34c63808a00fc0208d631ad610b46314681807e18743408832a91316dc2cb5361a6c20b2a79fc0311e7d087e344821ea90f010402284b4a90b23a44738022a90706fc70f5481855a19a2a3fc48d1af14f4e1ca8e5c83ab0bd40ea505d81a24172911c04524454f1e2fa93d2a5d3070c9e342558252411a127c2550bb6093a939d4630816087409f92e909b60e5493987b08ebf18343af47618c221d829fac68727e951f628a929ea8f7102ca158787086d51e60b78cb6a547118c9fa90a30692205c95142ff81f60bfa7c8c68b1f214d5e33e86b10bda105c9ab535f8d624d7c279547788be1a1c2eb547589ce1b72a39c0f302f14ace34692b29f7f11847df53b18ab24ec2414c21d206a20a476450e5817e0a5a3b0c76128e6191487254738da218fc3b054718bf615b2a37c7b3103a1ed480d90d0875b167c2cc83ad25111d7e3af81cf10520942982cd5702e232b27c8c60b1f21431e2fe90c6a4d71ac49825269a4d24f7c935856ca8db19f4018802f05d5499e309809724cd51ae6538d5302e2370aa34c4fd152d38463558e10a8cf185c31a5449827e5122a30c37704854cc6a3084da9c2304fc20593310eca1ec47085465830e518e09f840b1e321c8c7da8ee31c23136c3288e10a8c31ed4394817a8eef025c3bb8e18a8bf4284550545d8bfa453a97cd2f907193326a2e8534990b32142a18cc8a8bb201c2824fd186ce3f42a2dc4f50a095166752854d1bf13f1e7ed8fc69e034de478093baa8af183c3088986a8ab26ac8808a40a8a7185430e89caa8a32014a27cf051d8a4342a26c5fd2285512e27d8ecd0f6640ea868cfd90daa176c8685349a692125a998c21d2661512626a865120150aee36984fb05754bb697684daa883114413f46d78d1e1b5a9a1c81b21291c66065810f0e311e7607981c30f3a125a90bc6032871460e3438a2aa15f201c857514f88c213ec8c050778b462af275ac43f2286201c75a4f218d163c827f9d34322853ea62d194129daf1a942ac84fb266220342824ec188c2460a54dd3090f6106164078184953317ec8a14a97830e0d9c76b4a8f900e1afa3bbc7b10f9e41da242d2e5258d1036230880b100a1e4c7ed848518963b341f48447081a1dda543c61722dd29f632c941a89ff13fc77a4a7186ce29a60c38a299c2a437a4f3d14f02e9085e0dc8216932317440cb48c3901a1f2490b48c188c604fc26d47b78cf6185c7d445af8f6e16ba33fc67f1df62a6233fc67f150e230486f880f0dd6061c27e88c314fa35c489048c38cfe2a1c86f88051fb628a2460c67f150e061c27e88c111860dac4f39193151e14144028fdb132229f4514d37914d126462fe912108723b0233fc67f14e219bc4618a2915361a1c5158a7d14d2310c307881b102e1f243748101276e10e4228844d23762a5c2fd910526de3f444f3899106c64b947a34a298cfe29c4a248a7d28361454237944102163fcc51454498cfe29c422f866f09f629a48c085fb0bfa2a5c54784510c2e50d62e086348cff19bc3a3943514fa1184a248a9b282229a454b867f230151263a38a7d1a0a205c6778a68a2ff0fe41ec50378872448280ec67122fd3ea62e0920315b215f431a901d0d353b0633686bb100e14d23dfc7bf1f5240dc7ec87b30c7e1734760544780f20532a22c42d1add510e2288428a8831ffc63c8991152e29a404b828119a6380471f5209880a4822a1fccd302e235e2a1ec29b0cee1fcaa1dc281073d50e67ec8d05102d50de3018fd8a86b13ec3a38a7c8cff17e42fd8a8f153219fc7934259840a067c12c81e29e5f07bc79754338d2a127433454319c7633f423e8e34a85f37746f8847d19e150b6405856ca857118c62551cba542418428241a7834e472a7c5c3671f1550a623185d09f173b8c3748f8b0baa15b27f2c6b31fc90eee1f683baa84f4eac9454f478d623d1a7a2c6b11e89435e28990d68563011415853d1935627241e689a2a5670a84959875e8a03145428093d1284b17a48b754238a2e1b72834c46109f641a436085cf0ba641543d78ecca84311442128429223a103c9088ba8a83f114431d541d8a2e5062a0dc5152785506636e8f4b0dc11a0604b8cd08a1f0dec2878680a46b118422f8ace8a134e1c2f4850924694f6e97086b10a0e4f6a689c4791a25505e3e494158c0a10fc31354138c02189a21ac61b0b324ddc0e183c504ae10d43a1d01f0e85504628b8c78a81f08741a0540d89660fdc4304f9586ce3e5435f540ba0c21aeaa04c365058d428e7718fb52145501e21c8638a80b10fc31554038c06189aa00c6b10abe18747a350a3a146136a9ffc0fb18bd4ff62f48426a7f7)) (q (ReplayFast.packedGroup 6 0x104022887f12b6215446b84b123ce23bc48193090ec92b6e50a83310bde2de40d3823d04f60c7c597800115b52dfe14a943e96fb1a5c2ab4b4d866a44f25a5c3710bde28545bc8240957f0b6411f4a15957e2854a1f4b458412079250aca15168a2dc45d7839317412d161b881a7157e2d2a50ac1a70abe158c5be8b4d157e2d140d385e50bda17bc3328315142a2dfc1c68357249d2dfe0d3828d16f928560a8924b14292df655f943e96df04d434e4b6d818a44f25b2c5fd25052afe5b281a70cae1a6c0188b450bca195c2e385c9237a18ec0368857157d2d962d28b6516d715348ab4b65834e195c34d8633234920ee32b85a110761a6a5a6c20516990f662af856109460f625b1c5ed09ea10825a6c28d03c92d2e332828d05261e6c50a83149663408c3fa483b8b42069c2f2883b0c6d2cae2ae8949128a17942f6866506ce493c54a483b84f60c7c41d81a706622cbc0008b2a965f157443f894906d61dd63ba86bc9657069c2d08ada963f49341af4adb8bca18d482980c7107d20ee2d081a70bca195c4b589690c6a18dc41d869b20a6031c5e74abf8cca157c2b183170ffa43aa50ac5ef047a0a341c64965a5862c7a4a3c20f1e7e101c89948f9a81615ba0d3c55d0abe25940d38f5f0d2e2de42008bc9177a17bc23c847d179a44345a842c78cae3c9a0d3c965034e195c163869916562f52163c6650cba15742af865716322d2426584c517de2b6c5e083cd157d0af614e8369058d069e4b2855d0abe0af48d18f5f0d2e258420281a7032246da0d3c9650abe157415e8b79066216840d385ef16122c3c50785f90c02474458a9105101a1f24243d34b0c510af60d3855d0abe0af458491b5161d0af64b28bd51692069c2af855d16562c642d48331142a25244a28b79170207ec25b91d1163e4414338880b0f2623e441f84c715b6117c9aa84fd057a121a47cc55d128e029c47c8b7103120ee45994b2b96f22e042b4927d1779259632b834723461b044b0869d080e25940c891b892cb195c34e91a50a862f424b0c55d0abe1f4603280630b951b062af855d068e195c9d345a78c4a2e620d4c36f05cd069e4b181a7153e259c2f285ed0cca493a0d3c55d163a157c59185ed0cca195c35581a7035219d414e83472346463434e8319080e172c8dc806303221f442628549215a2b8c91b923525ea1d8a0d4c1a703520d1e32b869a8353287c0d481a70cca195c1a382eb0b4e101c0ad91b88b4f069c2d2c6570d390d1e2ae85a1163a199432b82e323a2350c59341a9834e505c2ae8b1d0cca195c17381a5035216848e88b270bfa19b4950877d285906a632b869b034f069c1988a1e834f0adc8e9945906622de419a91d10aba2c742af8b23035216942d38a1f053a084418f941712c2259c4b289630bda198c59381a7068e05443fd84f115fe2cac3608b7d0ad22eea360c5ed07fa10921a3c55d163a17f414e8675063e25844b3896512c617b42b18561166204e40aa8b1715fe2cac59786c116962db40588805022e3c1422483470e02088c0434b2b92ce258c5954b318aba2c742fe867512ce258c2f6866302ca13c40728aff1ad62cae27c8b131e46436a0d3c5fd0b4219d427a815f02b21b046b5880b0e9a469c0d3874fa4fa2d220d3cb6b16562d8c0588117034d06a650f8211063e259c4b185ed291601b41ef81a9080a100421141a98aba2c7433a829d063e505c8e88b270bfa25942f68b3116fe06a45b28b6f291a2d3416481610e9e1a8c2b783b5084d2d962f6866302be05442788b65027e2bfaa46c11701620ee2a45c27b051645844e6545996f250fe2f7823ca82f0d9c8e88b26a74f1a742038e1e8fa304e409f8aff0a061f428c6c55d0abe195c104869d2173101c2e550438806116a7dcc5eb0c6d071633e93a703893e6628b86e09e1b100c8214ecf8bf63ee2754cf7f21bd3a866fa8ea90a5e3a8a74fc02103be0f5a74bc6951ec1379e2da90f29bbf14b42958e9e9ad742e43604d6386ce1b0a65fd2ff0cd12e1e2e385c900d922fe7508ccf085a3a5a2d9ccd11aea05c46fa41018b66040401f8045115e22ee7528e9b085a334a2d9c03f020216cc45d8041116b10e4a1f94588b67149c0298057099e04042d988d1116a14440808eae916b13d43fb84f711691fde233918c8b67040402280410b6622d43fb846709691fde293824c8d77119ca4345b3915e13e40808045096e1fdc298843f119231e446b8fb90bfa22fc2d986ba8fef102c02280410f763ed462587f708ba12d44584101820222ba35dc67f081b1a14515424d80ae014c267410182022344337840c8203093408088bb00a6015c25b84cf0d762e1c29887bb0f723ed47629379116a146467788d6970f19ec78646bb887210fc46485c11f3218f411d86c6881b0404206859b89fa22ea206c4b7020222ec126856500a6011402180570d7620144078ec50dd614cc29880b9087e23242e0859b099e19fc2068fc5116a146446b46bb8cf61aec35f85fb119217045c3857e849b093477d88d0849b358c028810100ae093422d88bf00860e6465f867e9ac722fc2fe866d00a204040298045007e0104637867f1ac622c41e68cc31ace05c40c88de29ac714648a788b4849b22fc77d88d1049a010c1cc867f197e19b408088bb28ce16846b187cd157a22c428c945d1169) (q (ReplayFast.packedGroup 6 0x7fc10081fb157e2e525cfc3e30ded2dde1f386f6957f17bc5bb8abf235128be05f8a2e973b48ac3794b5b97122cac5ad4b8d842a3eea5c4c03d00762e325c2c07902d12dfe10a8f5a96932ef493e8bbd27362d225bcc54322492db6381922696c7049c0c84b578aba157c5ab4b5987ca494a5abc6331c3d2cae1858b2a96ab188c2e54b478bfa19b439d45a797aa169c5e248f98cda17f447c43d987f20f625a1d0d9161a13dc57c4b3981a2478a4a2c03f12891e6e10282610f352cde0a8823e963307fc8844a2f84ca3a6250ac0b32391074e03880868007074c2c48003079d24d62a084ce9157029c04f48a9816a1bca452c2651c011d3e01d81f50de50ba6332865704760ba45bd453983e60bd40e843899de23f121a3ca1502da05bc59b41a78e9e195c4528389234a2ebc0d3815f0d89069e0d3855d0a72295c53088a507120d1c2d086bd101a1a8c95081a5287d22960d38539114e22ac32b83630d9a24d45304389975e14e40d3838923a229821c4c74f0cae1a6c59c86330b42069c2ae853914ae19b42fe823b163209ec45288a90e9e2edc5d08b8117221af45e281f9032a203440886a31dde15bc1cf83e9023a02e437c873903a209141b88388926b0d9c49a8a2e91af17945b6863a8a73235c29c828d16731d3c3604b198abe158c10281e6926704d48114539834e235c58c89330a720e2a58cc5a1068d28565aa817316710d1e3a78346928b00bc2b1856100f2034c01149338bca17bc13989331769235e46b853986e214e246bc8d7034e14e43a78389173e0c841bb897c9267157c2b1820903cd14e650a8ba50e9e2e744998b19128a14e449a4945834e1d3c4a28b9d126621ec49a49458cca2e742af865712892c660d3838a926701040218932942b1d3c2ae8b19142a004402987e110fe03c45a14a159632474450a896914420d9449a8aa0942b0dac50a4b19834e157c32b874f0cca0b9c79588d70bca17bc2ae8b1900ae00fc42a8275051a387c1a34b198e9e199432b946d11ae17bc58c835f168e0d9c4cb823f22a62e8c1328bb6968f235c58c91d10e9e1994a36865722a6069c2af82e71e560ba446b85ef139e2e8c11f826520ba2e7c5c482f516b12c660d3855f0cae1d3c33282e71e560ba4a3685e50bde034c7d38079168e2c6419e81571d860e2c13c89ce96331d3c332946d0cae0ba40698fa7034e157c1738f2b16312d1e3a7866528da195c17480d31f4e069c2af82e71e560d9c58cc079034e17942f7924d132e0e2c13c494585ce0ba4795905d1265235e0d3855f0ac609140f5894507122e240e788d716322e941b391d116492c662af8563034e09140f5894507122e240e7874f173e0c8450d8b1906f62c9258cc55f034e158c12281eb128a0e245c4855d039e2c6494988d6928b19947fd855f0ac6069c12281eb168e09140d3855f128a073c4ac924c92672d5c17a8b8491af19fc0e789968e9f235c3a7893296bf01a4035833a95b72b6c5ea4b47871e2e22598c5fd0cda48f42824b2b8abe158c8cb49c5891a1e9a499c9c511ae24cc2f28637047618d40638211034e3da42ae8b49026e24dc82249c591ae195c4e28698942b21ec1b38a14938b04dc4e2893311ae069c2f2855f0ac6158432b86350c6e1b347b48211018e079c8fa91f10002008c911895b15b72e442c48bc0938b235c5ea49459156256c0e788549267235c5ea893323a246a416c80310abe25144e28baf06ce2cac2d1895b126a19fa4e2c55d0abe25924a2c933006246a416c820d23a20b742f685ef12ce2c9c49a8a9f06720d9c11f842315b64644912493797aa2ef42b48b80926724cc49b88d70aba2f545de8b810ad22d245848137166124de499855f034e158c10881e711ae199432e855d0cae2d2426584c517de2f545de8b8117222f042c48569163124ce46b81a70bca15742af856117aa2ef45c08b990ad2251458e8b190c4a0a045a48bc5138a04dc7b48b5f1e9a2e442c483d71781235e0d382151266468c19d893711ae0b7458fc5ef0481235e10a8933234646c44b08fbb11ad2b6e5d58ba708fa2d1a49bc215034e24cc8d1833b236225847dd869705b620ea49ac5ef0cca2c7a499c6971266198c2af8041008a256c25888ef2012240a499cb7912662eec2e382150bca46f47ad493392661794a0f49338abe069c2b1821503ce2dfc56d8935127224cc49b8b8706724704146943e926f17942f7829104ea030431d4933842a069c8d1833b056e2b6c2af8b0f162618042ae8f5f080a0f7c49c89611f762c2449b89330d2e158c0f385a123a22c545e48b91178a2d8c05d8f2d16e2047c1ca8f2f175e1f045c04b638cda2d8c7d04bbb8aba157c5dd4adb96fe1a5c2af81a70ac608540f385e50bde157456d827304f202fc79691b7177710148e24adb96fe17bc2f2855f034e158c10a81e717762b6c31982750182171c34b8bcf2386148c5e84bcf825247d49164adb97761a5c8db90dd15b52eee34b855f034e15747af89611ed23cb48db4b7f976e069c1c74b798d2e15842ae92111075069e8e881a696970d945504b2f86d60d9c4f64adb8bca18ea50ac5e50bda19944f6887f249d235e34b883ba37e2d420d3c1a7142a2d2c5bc833116fe0c7c2f7823d04f60a3441d8adb1542273c8b08a2090772854198883b034e198c2af8697169a) (ReplayFast.packedGroup 6 0x205c7da8a4718ca2d860b692d0948f011402081711aca10b46b6496980a601440c8496380a601440c8896311b6061c4ae4963830e13dc6f9495d808a00fc6f48c87085a378245fc5211272247c47784f7008a00fc45f4959807e01044aaccd3189a35e24a6c25d1c01250679585b719e506ae0ca81aa85d719f4175493f89424042497c0bd1e59245609491d921e2467212cc0011ede3f8a018c2bb0732157c0d88085231200c412c8f571f61244649e80a3013e116c03d86190bed2416000920891ff009c5ce48f58bf217ec52a48f1841a0b748c5912a91cf0fa401680b9023a1bca466c13101e219f489583ff0d2e498c1d582d0918704c41ff84cf0d2a1a5c91082d1225611a493148a1826a150c267922109320b423d2c02708921c04913458d8b1a1e94218488d8636422c18b4889830e3b64a1b487787d20fc4744486b8052009c5f441a98cfa06a2431cdd5072e391a42fc22b0479213e0948f6723390bbe18482ef0cfa4672424c02b21650bb633e82a905d9066e121823f033607022dcc0011e46109202fc00100da40f4109869a80bb00040638f13207a1a6a02cc5c121e500ce00d841327ce46cc21340318c2a113c2dc8634800f17ac1204001800e016402e8001052e00c4019805f047a17d49e384230a1a116a3bec8c322091d86338836927b91d7e2fa842280033bec00045df873216dc67183070d35175e10e875e8b0f073c7c8456fa3f219a416688488ad30a748734477900a3b14a1b44738cde291a1abc36704e50aee30a948884e708743b0418b8cde0aea02dc81b0f92500a003c031000e0894670402f8d120d9c947400784e6161c0c5802f11122edc003943710361f242fc8225000e00c4473934b090500be139858700b6017419d888d0bae206c40c88170d461f243a6875708e60d5c00386890bf2180c33985590d4e0914018803305360c8410f943d005e11dc0748e050ade308c0d682c501663b1a017c5f9005e00c40198cf519fe0b242b48363090609ec97045d7800e49fc239cbb7114109ce13984f50b0e14140c588051d8a001c7e28473129a50042eb4473a86e001a139c18b0b0e09cc2fe8673000e00c4019822508e60dac214856d047a109c21c880d04f610443e485d70c0618aa2ebc6731222517442744838c0618a2239c6730066109c208886328ba217a139c35704e6062c2c38007176e25743018473114244042d0848310363f62241c5f900661f24960862688e719cc2ac80070d120a6c7cd8817256a500448a42738316161c2b2805d00be172c1398bb712a909ce1398357976e21da139c27306ae0d94241435784e6001c342818b0b0e19cc0178bb712ba23342fc85a3053a175c2ef877d0ade11dc2398d1a84e7062c2c3805b00ba09cc19d8357005e00cc4ae88a10b460c847288d011c9109ce11780070c121a142c3803306fe3f1440d90190f924dfc4ae85f90b4633e43148627038609ec21c88e504e5161e2c38bbd10d5161e5de858711e22edc4a048f1800e180c636910491cf16842d1910112a923168808eb703c21a5c87a8318917316dc34c48b384be0c62456c039187d22360c58889976e2572427c18b11cd1dd62ac90588b0f062c49f437b82e63502005cd7f18f634ea003c0070ee90026a248f7f1ac5001e30f805b00b200bc019805f000e45bc0c880091f864e1c45c84cf17dd002619e805b00b2187c003916f0322017c3ff8efd270e213c2678009001624bc44688f5058f19bc9c1400b805e00cc5f7400980b6017433c837b06761a72003c009000e3f0c0a6805b00b2002c2938191268a13d477e884f06c600bc01982c70cde1afc40786eb030e39dc25b942e858f3f0c77e805b00b2002c2938191109e0d8c0048007029a1ffc24182c7176e2452163d34509ea1abc1634483976e2332163c4610a4e016c017803300be061c09f8d8116c213545e482990542133c24c8e97114244e4716400b9dfa00240038fc3029a1ffc02d8059058e120c0058191120a223445c884f268a118409f82a106c613d426ad19f09a9120e241818b1221120e7e1933503162312006c66f2659002e00480071f86053402d87ff02061abc017800d00664aa4238800b1142233447f8915027e1b5c07d8d2b0906335a163cfc30ffe1abc004800d058e241444488b3255211c4478800b08be245433785d0858f3f0c45682c7176e24ba163c009000e3f0c0a6805b0ffe040c357800d255211c400588a1119a45a447f400b8012002c33c82c70a1e161a456c66f09f617ec9eb914f100a3f6c17b813f11591bbe3779378923719bc2fd914e914f17ec75a487ba2ca1eba3bacbb71a8621ec4b4805b00b200c4019805d00be1dd4822867b0b051dd60c58963220a20147ed880d0f9208940188775114e4d2c48d477586d60894018832126961dd248dc9630bf600cc4ac86290bb24edc766891a92b3168488089589a8708940188ce186ee09025f7c187285d2f3e33794289793360c23e8ce086e70f347c2435786e60d5a5dec67b26d925664b185a312b12eee33e82a324d52ede1be8356976b0a741b493de86af08941ab474586ce1b443a2908e9757010c020866706391c56021803f0bea17a413c4445a44e10b422241ab83561c548f24ba7830e3c925d2c135014e06425d1c68905424a8a5cac26501392d5e2028b56957f)))) (q (q (ReplayFast.packedGroup 6 0x3c2814c211041a090a7c6c0cb16e93bce05491c89da7009c05986f69d8f04541f2848d0981308e05a91c897d70da46114bbf8aba19ec334450b8a160dd25d4c3750daa3f643d9908694730a8c17349e78052045c05b86f0929704c4906486984160b9a1bac81d0daa20741ba8fd8900716d43f8c67b0d350dd627b894b0c1e176c344864b103a50dc43487f10a4e1b3c1ba876709a228e429088031cfe0dfc535494b903a50dc43487f10c1e18444d04869903a203c27c90288fe321a43f8881d175121a6434894b0fe220747e28773139219fc36a8fd90fd619242ec8a5b14be42a41bf82ab06c604e40c384db073a1ed418f872913cd2ea66778fd90fd62efa4a9c31f0cd61a6a4a5c81d0ece4272434c81d21291fc61ba926e8d5b19441a14375903a3f1440786ad0fe2254c6778fd90fd60dd45df8869129604fc5d44bbfa7da025451d437586ea3bca4a9c81d06ea203c3f88ef3286e33bc56247f1a87217348a14375901e0d8c86f881d286e1d9c3f8837521a242423f8c80f06c6437c40e8fc50ece43446778fd90fd60dd433f8bbf28ad1ab6356895306e22faa1baccef1fb21fac1ba87f097d720747e2867f286e33bc7ec87eb28ae29ac5dfc09514452ea67e2867f286e1fac5d449538d5a20744a94ba9953a0254516495399de3f643f585cd1fe6254c7798a6c92a73bcc3f8d3ed0fe228ea4a5c8690fe2296a356c81d0ece42647c645bb84064c7a0ecc1d90b761ab249dc39f177e1d0244ec36d11392496406880510223dec78293708783031c8cd83c108b5243697184249127009c015802917d521be2288ba90bd2436a423c20d0675209633991508f2f19ec34c47539d8e2af23a8d1e70eca3dec86646c981aa4b222bac5791b4d122618f86a086f312241bc890d0aea1b244a944898aea0df44a943798aea254c1bc84f7249224921bcc37910de1d4449d86750aea254c28888250cfe0a74015802908c212243cb875305960d8c76947518aea254c28888250cfe0de4437829d005600a4826836308c219dc244875105950de62ba837912a520962ba907b12a51d2e23084888aeb2094015802d005215d4492866f09fa2cc449d8f5710de0dac86f880b0f261d342448651059515d641285750cfe1d2c1b1836b090a21ba3a5c5750cfe20940138fab06e2143448684fb185915d61b38893108e15d449d874b208a21ba3a5c367005600a433891e7053a1d2a449c02b0052224c33f836720a621bc338829d26c2252a829c8930cfe0d9c2ba9045127515d62fe86bd20c215d2822c8251ead224e449886f06da20942424893805619c41b5894b10161d3487093371125252e1b58671005a2d2435f94711296194c8224bb3a356084c5d94575805600b43368574a08b13ec4865041841a0bbe09482ee8e63473416287311e1b1c4c66b4e098d160f34305840b08c63824218400180023c325c3c001170d40f6000947ca05f00049ab502b8002488a65fc001197d3fd60008ff48f6f00043db500980024c72242c00109092256000889484670004119500180024a427f1c00125fd3efe000929a9f5f00049e04fab80024c8a7d3c00126b53dfe000929e9ee700049634f6f80024c3a791c0011e453d9e000929c9ebf000487144578002115a396c0010e593d6e000902a9eaf00048c94f4d8002410279fc00120793cce000902e856300041584ebd80023af258bc001162d3c4e0008f129e5f00048d6436180020d8267dc00119f53c9e00090e89e4300048364bcb80022f2a5edc00117b52f860008be0907f000441f485b8002216a5d9c00117652e2e0008b8a8ff700043fd4d33800234ca778c0011f5d345e0008d1680470004011406d800201b23bdc14f02a241bc76c877b0fb303148de477b8cfa05443bd87d918f21a6c34c85431e591f660a8906f24e20e3a3bdc0010cfa1dec5c3833916dd1dee9388053032241bc77985c10b6e17242e385a102720e1c1c785b1029650440d28fdf04f63bc43bd8837110a238447187d923aa4a823bdc77b11f6221c2b588388ef7014c3bd8897121e212c07d840b08c6242604b93308ef72af46f987cd12121dec9504ef1922e24044768df312ad3b6630b92dc9c2719b47094ed79f223b1e7d58c429d8711b423383dc98db31b4a384ec18c3e186c0f24eb58bfa3b5a744c6a520d12e7e01e8b9e9cef1aa47df49419282456a3b0c29d0ec12d6601e8b58838b0a940e24e518d0e4a8a724c67328b938b6337914e9c3f19bc76046fb8cda1bea461d27d11850af633882bc875b17a41d64e058ac652026f9c60b1e41378633e8f3299af043c66b4b95819a2dd20d4c2a503510abe05f8b9481c70abc071432f8cfa0cba6c1c67d2001360633e8f729aeb19f48ef4d6b8cfa454a6b1c67d22bd0b9e33e82e69a87146435d4d418cfa43da32ac6550cae196416846fb8d4a1bea695c66f2681346e1b793a09a030a74a044cff8ce249b267cc37725ad33d61bb92e4810317b404047f989fa1fe2670c001080e084c5c54cd7819603aa63dc3ab242131368ec8732987f0c2c7b84b9f81722e7a611c6e91dc60a748a585d506812fbe1c2861f20fd2f263439268977b0c7418a80dd255d2ede6ba817319a1291e0b68d7492c713dc27e8916917f448445f495d8cb212c245fc03f0082148445f8963120e23744b4895d19de) (ReplayFast.packedGroup 6 0xb443648471066e005442d52e58cf643cc06a912b0d35146e214851b084a103c1e152e197c214ec2a18164a5bb0ee461e4be18c463c248218be09d13104428e4be19e1244945f085070a39392e09892c9099e19f4203869a9b3f367c7204d918cde3a2269bcd3705060e5c6138e4b1f82364269bcd371c2d2f86214894b02c9199632b86650cc62f828dcc0b72371367e70b85891c6d362e3128e849a9b1a6c06a82d0993332646c581731a99366e02f8055052d35be6638d9b02e635ba5dbcbb71b3d2ffe1c99304971f2e3c5ff4da39e7a368c0b691c11d4e18946bd52db9e7237527bac7ff11193ce67ba8d9683431abc8128f390b3e0d2c137917703414b5e0b78cb89d6319f416d869a9d473a8c71e86251d614b1e71e92c399fa120471a4c77a3aa31dc63881711a614b06334869b059a210a95ec28104a531a663491d5072e51aa69bc03b17da308471a8e2f1b1a07cc7e04c7782de05b46334c6998d231dc0b7816d18b931de63b81731a6d4ad605f805e948f291c6fa4da79b86361c6d98da7035633c2726ce4d1c714abe67883971a053a9e7538d8c948f291c6cf4347868e2d9a2dfc5bf00d93cf679e8db6a547199c18c529fa4fa17da210d27d08414a760a5851ca53743dc13780c8884317b421052938bda109a083c0d1020d4a4612f829698c300e4630528f87fe0eac931527fa5320c32936c1991d8149a67849124a4a7410c211524fa08610a2172c2e505d24fba169c5eb0bca0b4c11e4d7f8426317a2f7c5ef047d336e66d8d7ea3eb0fe41ed4239847217da03ec07d014947c68fa91f10299383630f82749a1b3434706524d911e10fc442524b850224ea8bcc5fb22f248f2704c9f51432281470489fca47f268c4d589c91c1226ca91ec67128e1489633f8a7514da38245404c93807a00ec01b8c92a43300649124bed805200b40138beca41f483c87c9218a27b081c181913c98c300f46304d7f9afe33640898ce6a46b14640a6430d80364b6a15ac3550cd106860d0830d056948c624f859e90ef0f8c43b5225803a0532911c5612621316e01c8c5a9a9300e46a451d382da365266dc11719b5353e8e98d4e80ff01fc01152198ac619a2906c1470045352601e803b1a91316e01d803718b548263009230a3bf010c102806ca3b302f45b151199b6e32940b88d509d4f36dc0b68d509d2732e46ea81711abd36a605a80a9198d35fe08c8117021e34e2640cda91afd310662081d3198d317e01f9118980f187c9c0400b8016317a5ffcdb71c620e4c717432b85ea0caa5eecbdd1d4e0f9c7494bdd87e20f8c74e4bd997ba31dc0548bfe815f476460380b5015e2f62603cc07015232028ecc0b1017202ac5f1400387ce000a8eacd87191205cc6a251d382e2328a8e6ccc702e235ba66dc11d0222336a5eec0b101562f72317c18d031e01b2316c62f0b9a18b28e2c7e50c4d434e35e866d21a52e3e13d8b8ea387187499551c19b3637b40b68d6e971f2e3c1ca83911b85393672683971bd946b608b91ac83a3064c0e843f5808a0fd403651bf83ee0ee28d9c0432365318601b8c60a37302b40598bd8a36f032c07e4d779aee33528dacd7b02e233526bbc1711aed46ce7a6802303323cd28d8c17117ed46b608d810f1a7d3376088811f19b92dde01e8b7691cf09bc8ad470f8e1e239a77bc67b1ded46a609584cea34f04d4906519f8cbe101c1fd84ac9f830fa490c4c87990e040a79dcc550cfa321a16bc67d05ae19a270dc03b006e31d26e0cf3b05dd36c670d81f11c5d36a60fa82011b5135fe6d881f31b8134a6100933c98d740ac2038fc097b70aac5ed450b88c2142a62fcd291afe05c4635400b801605bc0b68c5e990f12748ff437b990e0dec0b68c6484db09b41234c879b0a0dec6434b6f9e5a2dbc0c8518d994a36340b98d508d8b19e48c686c4a32707e40fe8e02a31b19e40af86cc93332a941408998a31719cc95a43c7878e10c23f4c7e92829400e30591629e3b118c78e942a9d9304fc7ed8f0520063b228b4c67d0abe45725d1c13f1745241609980c512090b4e33e82d2a2cb17ac8b7516186d6437a000c03f0001457e05e92bb07a9454e02181a1227a078c14585bd00d9000e39a877f0005098e0cc826300863bc49f75151a26a3aea8a7c135099d35f635293b497930a741b28671179124ee1b2893a9a4740e41ce8111023e124a1bdc16f06f531a66348d7d02e2348a831c45f0d1e418a8a5c55b0d1612e422f87f3879a1fcc3cc8f84a27b06840f351338a5e366a88cc0bf00d944366e18e4f0a5e3932418c6cf0a4220c218dc04100860c6a87bc043041201b287ac49d063143ae30386050c02267a874c0970db116b62d68ea4a1cf19cc2b84da39b1a366c3128da2a1c70f34a3d4e458d120bea686cd0d0586391286cc26d127a17da35bc5d30c861adc26947bf827e1efa866ce770f5d42ce88c90aca13b42fc6af4c198386306284cc46324e5425633e83310d3542461c086e0a1170a741b28340a05f105481748078a6a201c361508788c249ca83fc1531b6d41b691f927ea0d3018419d506185361aa423180fb0fe641663aa907285d70a8c19882ea86ff19dc14e947684f31874117837f03c242a495e807904f1414e107821505d51dd614e87749dcb1b4477290ac874f089c1d3504d87560f0a822c4f101ae)) (q (ReplayFast.packedGroup 6 0x3bf47f48ec117f20f5c5a182811b3d30763578bd90d2a1a5c24c8bf58ade3a4a5ecc695099250cc182919c893713248aa82d30d2a188c6c29115118a126c16dc2db0d91126e16988c50d2a0d4424d48c58a422f4a24dd26f05a614840b286950d2e43ec7588667093a126c757852106222f6434b8df91d0631846a78bf507160e3418381ff118a2d0c2d483b9183a162461e4eb18cd215bc96083051d250b5665f92c085a70b4c0aa82d51c97119c77a42d585a6056c8d282d31d62056c0aa90070352131c24c842920be0b547254eb18c463ac432b927d0d3625849274eb185a6056c0aa8623200e445c88a81a905a61abc263849905aa3ac472592e5259200740e08ceca22f401c169815b02aa14840d45007a00e0b4a210c38d1d050b4e1698fe7099210840c882d3085244b488b867d0cf6476c11e511785a61a6c214912d261a1092210c2d3085244740b284210cf61a44966830d069e1b7c2908df688430b4c21093e720be059487d814d069e218a169cf9f0992455426386231b0a116c88b91470f421fdc25082d30cfa19ec9db91db047a08948ac42d38d3605940a481450f42451c02882d30fa250048acc38d1d250b4e9db926b228e119c3588f33077e32fc16951178c464454264915502ca445c33e867b06e2486418681c1259a33b288bc6231b0a13248aa816506a2020488b43519f3e05941a8834f093a3a4a88bc4c922aa05947cf8427061a1a6c877885f047a05342f990faa18b1324020919d093a32fa16ac69105a9401e1bb8c5485ab44e416a86c89f3f49f49494dbf8cf6171434d44b5a59a2cfc23484b4875310940dd83a892c7258c49884fb120d3696062845a87530ea4966486390c638ca6c2c0c120850d4635983509aef13dc5804ceda652109a5fccbf909ee13f44d94bf9935a13ec4de489b9af236840b98cd290ef36146df8ced1b4a06ac6d7428985160a2403646c18296147a0f5d15b03d60a9c17341bb837643ca0d4c89b1bf1028e0d486c1014647ec31188770dba179435781610bd609045fc922122552fe636e820b24da3bf47e985e50d5e05840ab85eb1fd235dc36494830d3521de31181a901461b0436e85e91dfa04c47e984cf084a4ff4229829710ee19ec6ba46c183521b742f580a30d82058411f46c181461b040d486dd0bd6055411f46c197f2028c8fd81a90dba17942f481310d5e188c2778167084a4ff4360840308a64bfc725869121ee1b2416a836f06325062725ceb125ca4b2400f83c297f306a436e862317f13826536836513e937de75291171c7d35de32d831906be50625e7cbcf11b133e633887f098c335dc6fb4825844a38321d5c0b3016a38e2051c1a90d5e188c36e85eb0bca028c33e882520de50646c082a506be43ec67c83ab029611c226ac46109a920961bb80a3814606a431186dd19f20ffc5fc8efd2156133c969862303521b7467c83ff01463bf485584cf249209ec63083b517f217a47f484b706c60dc486d850d0872031c0b2829723be21dc09c82110cb619ac33d8a7d063220926cdcac308162be2412d0eb0fe23824912923f215a49e43b283210d4629544128a5a8fe317ec7cf9470899b4b3487787f0814706a436e85eb047e188c0d486dd19f23bf426680a310024472051c0a30a1a3c22051cefd014533e62f493fd0846151c97044cd8c4606a436e8bf90bd217ac3708cf9083e4b842668165069e08f493f8f0f037625642dc4d4f9a9e36d267cc1a918c2188c36e8bf9223a056463b4bd9a3722f62630c6af0256041400f80dd01b647ca5fcc5e917f23c248d3925297f315242a6911c97eb045c0888cde87db0fb41f38e8a966f17ac59b4be1822e04746814945814631da1bdc37b1b4121de26684cb1b351f8e20184288d83252c784924e87ab1abc36d8bf483532f8480381a9128a034c3578edb1c963f0c28a94468353401c5f081550c4606a458f85ef238e1b020d4cbe1263e401c069813101e2053c35791ed0c46392c2938541099606a434b82d1119a33e41ea87e3218a473443b8c61015e45640bf8bf917ce325c1dc81f523692fe60b88bf9088a359a8acc0af182232242228de283531abc72584cb0a2a1b6c069813101e219f49c0867d0d364a0444e91590351392e0698e4b253a4adc168531fa00e2f840a7931ea60b4c146e54bf58cd20d549c04be397ea05c45f153119e7a46d488c8625239947ce5df92cc97ff2ffca355007a3e614ec2a0851517c21abc9888695264610849f39006a64747cc29d854302d6150c5f08fc31db647b41a78e92a63f47b4749531197c247b48f985432622187c76d86db1d254c468f985430a7605ac5f091f30a2a1b7c1a7830d0a761504988867b259a10a298ec26f1db54c468f9853b0a8605ac8f985430c464c4436091a4a6231abc5f091f30dbe0d3c87d85150a8214ec9f3814ca61f04dc26740ab815602c45f351f38c4647cc970cf0920854ade27392b6a3e72f8428e84e109d21092169c5eb047a0b4c8f952818d221abc87d8fc306aa0e0489c928108e115be2b7869aa39b47346f6497f9466025c4bf4be197c214542a185410a764b8435784cb08424c44348930f0d914c4621092e526210f56357937707aa007c1d780f10cfa3532988c42902ce0f0c758801f25914c3e06a842902ce0b543349309875611c297fc6952442) (q (ReplayFast.packedGroup 6 0x51bc1ba8ba909a61bac3ca88170bc210242988ee308720d042118645209d2d0e5768b470bfa2d0c13980951359192e0178a430e8a1afc3258685100a2ba47828095281e26b25a7c5c1170e115421047ab89ee2afc3d58615280d2afe9bc8f0128de1a1433f4a9789fa35da547c33700d928de5418aa114533aa49bc4961970e18da4a3cfb71dd61afa462c8c5164d224e1b88efb10ef01ec1b184b710ee451409c8151112623144a384fd1dc22a224a3c8c51dc2190a462c66f162651a454f4893964e2c4454e8ac5030e33bc6ea881707163b8c5dd90ad143921de77d807b06c612dc4498877112619bc4628a7f152e2baa462c461118a4e94321ca89030e190a462cb1321422a7a449cb11153a428457e487789f613f4575485f8c6e18ec3ebc455170d1de628c83b28de33ae486f464394522a22310c4f90c421bc43dc86430c7e3f1a378c4f9151e188627c8530847313dc57e407b80f608e42bac5ed16920ed421144a384ce0e3203dc37d00f5097605f8b2904b910862ba842487db51e46ca4269807e4ad2132c2691c0105260a48cb480f708e489084210c4201ec499823906c6128c24c84a10a423f0c30f86df04ca31dc1f6830d259a19ec1ea44a392663bf426a88c51d063bf413289550256128c60e88bb0cd62ae45fa8ab68c4308e403d86232156408c212837706e217c42f4840f08524b3433d93810d9205922c1c601146d10860ac807b02be10842c18efd0c3e128436f826518ed160e210807b0c4200fc2c146218a0e1484741807b02be05640b084210a0e14844aa812b00822f4c133825b04be2d4c32d823b06e23b740d1838b01c63bc2210c50702c2056403d815f1c020dc421086210de21b82310c23900f63804210823b070e1884378c4a118ed188618886af015e3fa436e88e50b2625545ec913f06262fec5ee8c0103ea21dc5f083b91891108629084208b07132426382888aeb103c97d452d88ce4ea226aceaf1d4a14b46fc43ed82b210a21ecc5fb1fb90ece23384112751096612d82670bed08e6311807b080646520d5c4c900b905266ad81711ba101ee0a4807b02be06ac0ac8b6716e205b45ae41ab80f606ac0a4815f169200b493e848b07b205845cc8bd516e22d445e080b7157e0fb408b8778835705240ac8623029201ec8d1840712c243dc2ae85e5128e1a5c0b08ba117222e045b381ab16a101ee0a4815f00f5082665c8d5f02e6365a0d0cb5318ed01ee378869109922d4c03d81a10de205240ac86970992000463441a180f60326311911480f701ec37886910992101c31182090b96068402084a100da03245e984a3093a13248ce866922d23adc87c885f014906860a486f10412141c0ac807b0c4631dc20381a9093e12642e586910a42186c1bb81a084131bc4104869109922d4a104c14902b231dc3788209041e05240ac816100f61a5c72681a9093e369c10788930412018c11c92bb242108e66a48cdb1a6d026e09f84d480f71bc434884c916a61bc426486970d2217140a4815900f6106c20f85830002141c31187d71a9e3ce44aa85210db608e203dc1490a0e05640b086f10b6a171434886970992101c31185750082127425084a300da0ecc0648b4f17a612742648c1d233a4314702809b00f6188412c4b4f894230f22bac6970aea2d3c63b457599b621ac6f68db719e2370c6088d871a8a308c0fe80390e023f043888ddd23ca15d25a7c69719b616d4264840718da2fb42118413169e02948e08f392536352469b4c6d883a3ce40d4826d0a421abc36d929e987b30f43704b5389422f4c64346f18292057c69884a10de237e23bcc03d0de601343bc87811aa91bc60a48c6d1a62128c25081610916107c74d8b531d6638fc1f686f096a7045c5f08b5317b11bc60ff80b7007a2fb488486f10de61c043bf87791aaa41f461b4d55874a444c1e74c6d829205646364d31829205643118d311e7a353e6c291d49a63188c6368d3102da05c46c28c709a63188c698816f1b0a319a66ed3bf1f5d175e14085d6997f2d241da9292990f30747414c6d9b4612846fb4c3d8d5e04ac60ed135190d2fd63018c6c977b199c5de48cda4fa2332222c3e3088912161bb848483d735546e441e983d207aa5dac20525211fde059808a8a1713dc28547c18bfa434a3dfc3091b811e9627c87be8b231a2c2c845f5821e46da2d3c11719b90ece20783b28b1b049c81141bb8b8a06ea18dc0a90f49096618d8258886b184c21a405d8806017225ac60b0b19126e05888fe888b02d422244178ce22ed220ac37720010ea633e8f6e85631acc15843518bea3d6a16dc5a315cd0b5633f85a315250b4e6d98d4b02e2325a0a4c2d30d2e0b6c2d3869509920b5435884670f4249ac5ec88bf0292119c358819102a2018c27892c1082e105465f41498d2e1a542d386b11a9a05940a49311013e47bc1a5ce331b1639e216ac2db05a61a5c2d386950992131c88e842920be0b5436e86df09323a5c8fc87c1059a0d2c911926285ab0b4c34b82db0b4e49bc82f8bd908524f9c75189630d2a14842129329075212d420782d5036e2f2a16dc4c922aa0b4c34a86970c460b6c35884670fee361488a84a11f3e2fd216dcf9f0992455416986950c46126c3578d85222a0b6c16986af17b216cc169926f0d2a1a5c263816506a248641868c1d0dba) (ReplayFast.packedGroup 6 0x37941f58dd69b0f0fbc1f48dd89b0b0f941f58e869afb16fc2cc4d7b83fe4d726bbc4c9098e01b26b0c5b51ded35561df88e498e71a2481f8f148b7f16f42df4207840e31ca1fdc4b310c212bc1fd933e9a9f0ff46d24d4b80c641a21b9c68b06e51fa67c985d30fd10bee15082fa9a93433470c4d37a6ee19fa698d241281d34be2d18af49a330ebc1ee4ceb8f22112a662c60b079a1f3c80c843725d23e4260fc3cd101a307c40545318ab614c2636c67d18d932ee8558f12990f087495e4c6d8f5a1a72634c129226d317e0e19102987b1aac14e867721a910ae3e48f7b043a0a049b793fb0856094a611c1e122051e7634591030f3a453260fd01920424d247c84c1d864249da60bcb5f0d41303e22f8be0896b0f3425a4c01853a39425fec3c91b112fee07984968e3f117c38f4bed8ce235f25f2c67b22d92f8633b935097b31a3c150905497ab1864146863a8ec317f43b04bcd8bd218d25e0c6590d3528fe51f8dd2975331e477e91229723169c8d68cea96bb07cc0fe8e1696a702ac0548c88847313f411c4b4f86c213c2070c0e1256d17be2f782d704852d0e034806108b52b068998d868e433b7c11291ae8b5b16b46fc41418e42050203bc07300ee2f9a50aca151b412afe49e8631182d285671f8c491a3e39b472a8b9521622852459c0c51e590c5e4598316955f1a7432d8318952f09641c64a3f947e474c6974a8f8d2619a2538c4b913f929a69e98e32947f05b46ae4a37981a46c45f24961996e35740b88dd2928f06e4a3049118902346246bcd6102e232ea462c4630816461a3f1cbfd0fc6303a449c3fd084d016e02d943690ef0ab45df485f8cfa4572418c2ad06311f8e2c48c048eeb1aac3ba47d782e233123e5c66f28e118e631c8ea087130e2475747ad86722a3a3d5c339066e1bc23cac6590d311de65c386988de31154227806c8d87089c011467983fe1bda321ce7d0a56375231ccddf1be214a46f6452da15622621eacbc712a90ece20587ad27750e266fc852b1d550df62e38b4e868f0e2c7414269818224420d5cd671af616246a5407fa4320c3406c807e834f02dc0588c1e82930ffc3f1400b829247440054149898e002c0a491bb0a0e4a4a0a4c00b034e09a40d38149001613241c485e50355069e0a4837d18f21284005815f02b2069c01f834687130f545e6437d8016198c0d38521290d09a64b18bcc835718dc34b88d72349069e0a484c7001646ec2f285ed0cae13242118455035625820a4c371001615742af807b06c605241348b1116162c145a38779034d09a600585ed029201ec25b82690a3214b2134c1a70abe2b047e2881d0dd64dec65f414980f60d8c1d98b1115124ccc575400b86fa052413481d906e2002a0ecc51918f1002e26384c903b2002c1348363051a08ec284884100b224c408089390f96248a134c149228e05243bc887682930dc431c84a1071249bc0ac81d90992131c33c826902910e261c4800b03b2132426383630a1224c408089070f2a237231cc1d9126618e4020803f001e00440a6837a8c73131c26481d90a120e221eac4c9098e258c2844389801601ec1be8aeb15120d8c9998b10829324cc63b400b86e2002c0a48ce303b2132463c90230942185c4529387098e0a4c14a81a1a3e231da0a4c37d00161de41d9400b801649bc0ac81d902be1324263867904d20682005c3d503b209ec26484c706c605244998293051a0a542848c5f20560e34020810105760e24770813900150e264ab8187071105261ea81d90992131c31c893305260a342848c5f071a010435d896b001613f427081488c7324cc149828d052a142462f838d23e20104005428f851e0a44036450985260a5403643d586fa0d8c03d81d904f6142425b84fd07aa01ec25b88c48a132c9c54e8187289e3f821ead0df28a2190a0ecc37103b2142463c84a10932338c30b9387099218dc31d86910b92455c1ea800118ed142631c81d900f62a243618ab50de2142457546f186c6118409f9273262a26ec3da87ff2036405c0cb46c38c7201ec544836316224ccc3618aea8c730dc41be86390d871de40ec463983b21abc2648363096e0ecc30b8c79093218ec31c843909fa1bc231cc6390c6e18ec89c82990c96245c3eb464b89ee026a31cc10110bd0ece03d836306ee12dc1d984fd14d10ece54e8afd143a13dc14e809a83b307648a3889303b210441d984a10a0e45149e781510ca645621bac5e90c7505261c6814886833414a258817147d07661b886c311260df41b1834103b22aa453c8aed0cde00bc52189070c1e33bc325881716862fac5738f5714010766264836303b2102ca258a8b262e33da1a0c4c9098e0d8c25b834106ea061c55684fd0a661bac81d4375830e33bc40b881d0dd21bac86f85330a6e245c27a8439169e4f9c31c86150c324b3c1c680a50b2620c21a0c363096e0dd425b83408d870df41b184b70d861eac58a8a8d26662bba3d5ca97155e12dc53484b728bd1b0e1b186c3162a2a3457787958316175469546c3946e2a5c8508a7116011ade36186b70d7d188627c89468a631a9c3428ef91f890dd655f85b70f55076655b8aa914ca19bc27d908f005e20145198ec51f8a2acc15d86150b6e076481584550c710d061b1834114da28ac3108685087219fc30a85b70c710d0627b846106c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bae64b82f518cd36be0b88dae9a63372c9558d9318a64c12674cd3119d13b8626280a29c1b3fa430d9230976714342a941e7851a08943578ce30c2e18ec7708e0d033e079a3eccbb30fb22dba5d9cf630a8a2ecc31a485790ae3baa492c367124a51c2490c04112413d0685290951e7f39448414f3d88661f3c9a14f3ba14a12640514f37a12a41bc85285c722910bae09885bb05d53b2684685071b391ab6782813f0d5a3b22773c66d28e11f2e1b387ca9c970cc47254c73853a0d943018321254e41b4639876d26013b2e09f8461214511d634486a50ce20a6c1b58321250a15b435f85cd0b9e1b4440c874d20aa11d416448618216036c4304e6586d2513c5f58805102e3b9a72fc4f524dd01f6123807c9b63331c85e8edb0fda4702232c40b0c26025c806821d027e20a4a3187650ece348405b8f7b0f9e1c9c232825727c240cc0bd81f107c60444456471f8ab61a2c38f8abc85ff087434581cf05fd32ae27c83671d96134a173c2a705cd30be2848fde8fbb18143ee47eb90321faa361c22b0d85106620c85f6835336c40d4455d995630bc7328e5f00e2157218ac65b06293cce33e8eeb22993c761e68f1c9b2324547494861a0ba45ec7ac467585360dac6c845e38ab219d42dc42e7836a0b9a1fbc36706d627a21d1c3a307ee491c2f188608977050c90641238c2250e207bc9150d3903a6074832902fe03dc25d81229e432f2c6c04f1786ca0dfa688c3671a213c4e0638ba89e0326cc1408afc9d332b1414089a29b633a644aa44b58d1612d2138c80104e23b820e5c1cb1b61392e0e58e4a8e67072c399407d839601f237fc1cb0dfd31a60e58c68951f072c5474ef9839647fa54bc1cb152d2afe0e58abe85af072c16b485f8396217a03fc1cb00fd09660e582589dd7072c9004237839608da2b7c1cb0add35360e58d4c9dd3072c79d4c078396301a3dfc1cb0f7d3b860e590d89dbf072c8a842638396098a177c1cb05dd3b760e590408d93072c3644c4d83963132427c1cb109d24560e58914929b072c4a64269839609a2760c1cb21e13ae60e58f369143072c4504bbb83962eea74bc1cb1d2d3ac60e5926a9d53072c7f246538396194a751c1cb272d3a860e58f469d3f072c9c84e8783963d1272ac1cb2731384e0e592949b03072c6c04e01839647da170c1cb05c137ae0e590fa85bf072c16f4dd3839647e2168c1cb05a136260e592209ac7072c7d844a9839612a2698c1cb226934b60e58edc99bb072c6b14cbf8396429a65dc1cb227531ae0e5913e97a3072c89c40d5839603525e2c1cb1e812ebe0e58f609743072c7a84b99839637aa2fbc1cb0bed19a60e58668971302342194b81843a3ba25bdc3c527c12dc61b58e1296cf418c7c78abc96b70f349f043cf874a0f3a5abc6030c122c825a8c5eb0c692d3e030809e96930dec1f693f306260e2a59eccdd26bd2a6e54d942a856b072c35782b496670a8c18c4b2b85020e8258fca310ffe266a56dc0fb218234b249bce0104bb072c12e483ba20219fa3fac31327e60e320d9c1b303450fb61f68dd28f37196c34e478d83961a4c48a455d87d21572387c3f11b111b363088d308ccb2d3c7f543038cce3372102c303040915d635885748c6718cc65d466385420d2232ec3671dc1158603485608657044c19546078c0e3e0a32bc659251d0c6e01b831a8bdb05f45ff45e580523f022dcc68f20c1081610291528b4b14342dc45758a0e3cca2b1d0251ee915860358c6a865707cc195455f824e45522aec0b524161e34225454781a248ba1cac0c708063cfa0e5c5ed16920ed421381cb0aea152c8ab81cb02ba20ea174c36510f1072e174865703961a6c5ab857483970e540e58b1e872b072c0b582e90ac60e542af8331232e195c2d282110d2e04dc5a483b50bda4644211805d16920ed42f684230a8e04dc81587f50abe2b6c493439585d216940e5869716f63c5c32b86cd16920ed42ae8baf16a22e0449b8b69058a284a174c1cb072a2dc20e5ccbf02c2072a005c4c50015072e32b81cb05d219745ab869a85d30ba432b81cb0d350ba60e585a505d205642b042e98bca15742af82e9041e18ec85c45618396169432e855f0ac2198c005917f0f362d245b88bc517022d445b38ba103f21c3c8f2465da34a072e0ac85a50396151c201800b261d072e2d286970cba157c2b08663001645fc5ad943f0cca072c5a4802d16e22f145a88b671666045c7e046638b4a14ec5e845a58cc616923cdcb2b0f362e22331cb49076a4a4c41d8161163d19765a483b50cc619742ae8657041a0b64907439597320e545d74b1fa38e2c7a595c03d006e2cf2332c65d00861e6c595866490772d241da883a9ca3083c85c4e4d841e0b9a725c85f094e3d9270cce790a5e39f26c2c3ef1b09381637880a09b631ac47a44b5d96ba36c26cec5211c96148a66fccdf02e2315a03ec07d0bed2b065608d9c9bcb39ac73485291ccd1cce8bb87329bbf4e2494b4dd980f6028a6ebc24327b208fa6e4c3ef209137060fa8b769b4f11f47384b459d3e2d126d2c0ab16a63042448c8911c65368e43884b09b3f0f941f58e8a833f067c9b24b458b2a2d126cac4af19b2199c7904b918cce12c22d3c5a71721336632c84ae935f26bc1408af6972346b45c8811519b1362e06588ac9b1318942254d879b0e) (ReplayFast.packedGroup 6 0x15ba06ecc210036354471f817d22323a9c71992591c7202bc03c88ab007201341dc931d16b902be1f783e307d238ec71b8e35093e3eca00dce3f030e02bc71d801b0916129c2558e37020a33f4014810b07ca00f402680dd0f4d042e0588c2081bb02bc06e8e2f16ba08048c98e410aee1a7206ec01b094e03745cd8f71187e0c1470b81f5151e3902082cb9b20ba01d642f8c54803703740be8b9b23f60414034801b1c72042c92c807504d1042e0578e3b23f60374082812919fa32940b78d8d02fa2e3c0ac809d88f638f200dd1fb01ba0414094810b015e38ec02683ef013a006c5a78311194a38cc1898b5d0219027671980af1c760fbc05c80dd020a04a48fd8cfd0052018408582f1008201341898e1716ba00ec37c84490e721c0404e8ca5021b02e467e802908921c049138c20813b027403c8c212392363204ec09d004609140e840dd81b236340b78ca501a2037406d8017003e02bc5cd809f00ca50c45df83c2815f01340578e3f1c6647b48f184a1127e363400f8017062605bc70b8b5d194a00ec04f91fd1842030471b8e3907c6126a057ce33219e128471f404d9736047c08e8111022e38ec7178d5119fa417406891fb060a195424e8668809736a48e78c40809314a4755404780060acc00c822906e244c40a1819d173210241188fdf178e04e4120819904f63af4023804901e648b42c6816b0a22106c20e80af0a423a248f684ab165a0e0c2cf86a10b420434025804c821b04340c98149135a26f44dc868d0ce905260d481488327290c4bf819283530a6c8a0414995660524574419388c24cc2086c97513e228242b589d4815f0acc00c822906e244c40a1819d17323af4001804704623f7c024858d02d6107420d8409178e09040cc81b7015e1b747ef858d06e205ac28884f50272061c0868193156e512c55c419389ae1ecc40e880f19de283c5848b71162904361b88a0115da2bbc33b836b17ea1572057cfdf0b1a050c916804d9c3633c46088ddd1b6637b46e183e903e604641e0404986e23af47ef82b3046244c400c8bc7033a000c1148241036e050c5cc804707aa064c0a9804d009249c4030841d021a06a474484c9285d012602490aa809b0dc475e82b3004208a412081b7033244c400c8fdf178e06740a18b990006011c1ea819302a6043420e820b08b214240ea8cdb015e21ac62d89550a423a24245804d0b9638346c383d701160ee438087110e3612ec1918ce703e63392191c3230196371c5ba8db8897734e40f98d348647335c2fa832308fa36ea1ebcbe9180611f4604404d9902376c979804d07720f5c3c08c030fc60f3c60241d580060dc415982311fbe3af40ea445986e23af41598229048206dc118913100323f7c5e3819d02862e64001804707aa11620eac899070214840ea445986e23f7c0c981530452090410580652356012414b43d59fbe0dc420d919b02d643745b586a0832705ac2108069204504361b882b3033a0064114913102862e64001804702fa05ac20d841d03263f7c114837104820acc0be8003003244c40a1819d17322f1c118802104163af40ea85211d122cb41c1848b16be0cec2968d4b1e5e0434311918907ae116425d83d5271912ee0be91cd0a5e4e3222ccd8511ae0fa43eb8d6887ab05f405784c11b921e8c9e58be283ab3f7c159801907a9064e1b882b300323f7c5e385ec82931184484404ba21a0e4c5e14049870614844aa404786e244c47ef8229048206dc0a1815701e204bc8ee92c90852466c35040038566006411483712262050c0ce8b991fbe2f1c1188241033206dc0c9820b1d7a149c286814925a63154078812f23ba4b24034810d0852114400185cb075a1614245845917fe011c6de8db908f236ea023c0470092320c69f8dad244e0bd40f987370e010126260804b00920fac0458dab1a7a1c0417a8736808f1ea43d18739175a022c913804718ea075462c445988b2302c60184791811116622c8393185230b423c8c2a88b32f7c0b88bf28007000c2cc927a80070434855824507062ecc292848b0006311c61b84791889000e5a9808b0dfa11647158e9500063ab222ccb5318b6367c1dc845905a505261b8822904820acc2868fdf0042082c0c6862f1e4610a4877886f031e0dc411482411fbe082c2868149052e297c60b445983e607d472b43c19b520ee20cec3710452090415981b7004217a40ce850d1e1d06762f48371056644c400c8fdf178e08c41148241033206dc0ce802104163af41e0842511ca055c0a990ef23b62cfc1e192cd07be11641338617052d116664980af04ce148483385ad0d420c242d38bf718c228dc1dc81f51b5e32521e0cfdf04ce0dc411482410416031c318829685670f040a1c2b302863fea1e0c371045211641a88f9704823f7c10586b3078231fc7fd825905563b646b643c186e208a422c84bb06a23e5c1208fdf04161acc0a38d55004649c412c83bf1e22108c32d83c089770dc41a88f97045209047ef820b0b4a14340c693fd02ce0efc25d4d558286051c6b680230c6235526b6c35121560a5c07880c32322058c1df920c9acb0a7427d900a81ff20fc07f8da298cb010463b4bcf910a236c5e788ae90df21bc2e0850d28412fde6328bf71aca11146b64f498d2a374a795cf2b033248527a3c85f054643d27a2c5171765)) (q (ReplayFast.packedGroup 6 0x404044405980b2329c0288f2d009632b40ad8c5702be33440558cd280ef012c656807702b6057c62b8cd119a625a4055c543011311ec66640778082319c6448111067a012c6568059194e014c028805500ae2d0463b89551d26060c0c391f102aa139c62b802900ee0cec33e82cd0cd101de02c8ca7008a330c0218c970082319c5a083110602374c547869519aa33340fa848d26b9012e0558c890096053c638807717ce01646538043192e02bc15b82dd0112323a057d3d500970d8c0228cc30086325c0208c670026315c3988c8f009602bc3f092550d8e33542c4859d10e60dac4ab40af802a015c1e18c570082319c0218c970e62323c02c8ca7059e0d8c341404b8156322405782b7009502be0208c670086325c3988c8f02921f82025ccbd0082319c5f38cd70e1a1c4c3bf8703009602bc23e8ccc815f15340228cc307c201646538043192e04a41268cd5091616241e740ab8082319c08880af019e323c3f08be701564f5462b80fd029332f402c8ca702523bda07ec0451986010c64b83110af233540fa83e70771033e0678c57015e4f52067c043192e01043988c66815f02ac15b804118ce033c62b8cd70e261c0c0148111008a330c0218c971b82335402c8ca717ce012c0c980ae819f0adc02c8ca70086325c16e8c8f01562f9c865872f0e02022a02cc0430082319c775819d03a201640cc8c5680b32f9c013819d008a330c00a80fd19122d4c06783e707c2335465e90ef2422323c2b280590329033e0ce80430082325c63381130292033c1c98c7102aa32b207ecbe7033a010c0208eeb192e07cc633811300a60c440ad814f195a31c40678cd301fa1c5c1c8801b204615142a18cc7199a0fbc89741d58722006a0e8c2b700260744647819d008601047758c9703e6319c089804519860c445f3802703aa315c2fa82c10e3a32b411d801b01663b4c5bb83e119aa495465e41d5856e4f520e8c04105860afc62b8cad02b606be0aa8c76833b067415b804118ce01146618cd3091a3334245831f00a6015c26793d50a86315c64482c305824664647823b195906760ce81af0082319c0218c97033a07443ae832a83a301146618cc707c6010c0208eeb1046319c669848d199a325c0f9811306222e7c37b8c890a86223c2208884835f331c0228cc30082010c18f8c6719a612346668c9703e6044c19583190eba0a8c4108b9f1912150c4b4419d808a330c0208c67091a333402b8053091624d466941958086325c0ca804118ce014402a8eeb033a315c9ea82b7035e1cac39787350e0214e43fb824503530a5c00d419d8586066638c85f4832711f423d8cbd083e33420a4c1f305ea22b2094c47d015f1a5c666404d8c6208da01dc00b1e11006e04e804d003636dc057803b231a048605e811d825a0642057cc2119fa006c6db803b013a463405e804d015e057c89281211c7902be67e804d003636dc01d809d231a35444978e2f1c623e3438687130e2e02bc2fa848b003636dc01d8d51013a36348c680bd009a481c0c88e3b00d2497c8af8e36815f013400d8db7007602748c68d511c6624bc7178e3f05e20bd470b826f1002456c71c83ab1c0602bc87f409d9c7e047471e801b1b6e01340a78cfd013a32949038120813b047471e801b1b6e00ec6a8814f19fa30842408e3502a238c4087809d009a2e6c9138e3308f61c0471d8711224a1f1c0758b75056e38bc7a48d4a824311ec71d409d803602746db411d803641fa085d1fb20ba3154082c49d10bd037608f83f2813b00ec6a880cf019606646c6403b807633f40148127009a2e6c8ec8311194a38cc5b1922922aa029c1778e39184238bc08c80dd1b1a163c189922716ba1c0404e8d291c7631ac72040dd809a47646528c2101ba1c0477940dd807633f45cd8e33009a48a41778e2f02322d8c09391551c72029c8ec831100521c44694810523ca4c6c7208e311c060adc0af92c70af2476a043c243277210ec390403b810e38bc5cd80d11c663aec82e8ee90626308471d8e1716ba048401d80dc813b02a4013809c81bb009c093804d16c6455405380bd1c72329404ec6e7244d021e5cd80d1024e03c433e89151c7d0136026811d010e354404e8cfd096e03748fd409d813a006c0c98db6820b2e6c98d8b95058a38bc76e8e02810f01340c98105010e0eac61040878a4e05240858e3b1b1a04a471b8c2100e6021c3808bd71d8d04a671e810b1c7604a467e84791c6a03747d94199829e33f20c9c53f1c7d05260a9814f19fa04a671e847b023b38ec085c5431c7d04162a28e3e81bb38ec5cd80dd1aa2417462a885f094e38fa06ec01b1b6e053c6c6812d091603cc08a80cf231a38fc719851701ba09b49d7801700de308407883ab1e62021c1c5870105e243f206ec545009b36dc00dcc2101ba05f400d8ea72232354471f92591c7202bc03c88ab007238cc02681050772034c8958e0303de4c7470b4105984205f400d8ea72232354471f92591c7202bc03c88ab007201341dc801b1aa203740be91191d4e01e44558e33009a07b40828e3d02b233f40658c21021603ac38987030115042e71881ed19fa0b14701810b1c8207d470b810d860e239a085ce3119fa0b1470182b70d2e50c42bc819a820b006c67e80dd02fa38fc7538e33173613d40b592c308f638ec3e386970d2a) (q (ReplayFast.packedGroup 6 0x15bc25d84ea8adf003c008814d18de010433f890f027e102c231918f0f5e1ed4810872915b6225c3ff9273109515ae022803f117514e602280410a2e495a275c49b09d614e441c44eb893613ac29cc52f1df913ae42680a30ad637cc41e85151f0112a624d8011001e00fc02086e10a2a0534104449b98de010c02084a90ade13ac2b2858f1f32169c24d88e31a8e236224dc03f0082126c04b93ff0a71169e0228041109620e441b83cd01f635622c7c4eb0aca163c2d388411f4a20da2d3c58f09d631bc01f85a7124e238c04b843f1961169e275856f00863fe22c7c4eb0aca15bc637804312a23fe442644eb8ade31bc1c1858f12a221340e78011001e004c00a84eb2909163e028838300a606a42c7819109b220da2c7c383035215bc022803f106e22ec296851701f620e22b7c4a9113e15bc1c181a9105d15be254889f095215944178c6f112e011401f8885012e126c6578cb1079a49347cc853889530e04254456b8b42168c34c867b1089159638a8ea28abb20cc0d488c88a73221c0e788fa89370114021803f093514b601f804b008a0104a228d668a5339e42168e7487ab010c02083d487af0f5c2968efb11d90f5e1eb803f009614a4477809717aa2152294c52d0a5114be01f804b00a60144022804100aa015c26c81910a2a47c46b7842d1ace05cc6cc452d80a6014429684d88a53011415d88e300a60144021803f008214a44578fc3004a20dc44281cf05a614b643781908a53185ca1a88e106ce1af440286ad11b62a1c6a188dd174e2362275c03f009601140218e27085a38a226cc03f008a29640258041239a05c42168d66835705cc0d544bb812e012a1ebc045007e12ec45d8efb11da21bc1eb88dc89771b3c43784ba8993236c68288ec89770f9c29044a9855620aa239c4731109126e6488e21085a388a22cc011001e1f7a220c04500822e4220dc967081b25ac48d891e87e70f344ab43e78a0e22fa080c1390296197408043d78a4e014c01f804100ae0f5c26788d90ff212e466543d7808a0aec35d88e3081a236a1eac33116650f3e19883188787011402186150b3d0f0601f8c648353188c0288055048a0a040d443ab8c0a50121adc40b0c8a1944655432b88ce1ac45df432382ce4fac0b542ef893a1cca167d0ad12d9093633e8f4d0cd10276281809c83eb19dc9a941938a2a5094277409d8a2a3fa494c87a107ba45bc2f4861f09de3b6c30b8193153a29b44ca80a3050222ec2a9809d018a448a0c9c0a50a2a45bc2f484ef027213ac0c98f050eda1d8c355861f1db611747f492990f420f740fa829d049a028c590867725ea2b82126c55310e205f485a41f59fd228744fa8a1912f627f405188bb079a0a047898e3683270d0c856930b032506669b9936e814b021c16782e9030a4e7c1b19367049a094c0524185810e0b3c1b288790332149c1b18184833306640ec82cf06ca07d20ccc0871c12061c167836510f2149c1b18a71224206643298439027225ec1778f18863b185c74343058c223e8a167c08706c627ac53682cf273e061c18282bf0c1e3f6440e872714da234476481850ca604e478c8994860b4e540438a75010e0b3c9cf903714da061c468836303323a7c09c8995012e05dc25c82ef8e521f0c29b42cf810e0b3c4688a8706c60932167c087059e02920ccc507082244840c281ef1a65021e1778b2f06d60d8c0fa81992242094c21c8087273e13f444442ef86ce0dac42e8363224209349b3843903de4e7c0c3857516d20bae27e8cc8849b061412682272079093674f8249a242114c11f9079048108b630780971e79021e052836b06ce277c052836b06ce2cbc043896f19de4d9c40d81990f9217ec81b936e810f0d9c1b5850306c6021c4ef8c7d0c1e33bc0cc881b0bf61f248908fcd2101029611680a506ca0acc4fa850306c6183c0438c7d033250dc40d87c90e8e27f48909401210210e450c827b22d6174c31540a5849227d4124897b10f20acc1168097014a144c9b389fd0332310c7bb8c8684930d9411640a59efe0064052422d93d62a8446882491efe00641168995014a3822116c8d113d609247bf82270032140c94c8a6d049a08b49de81b70bd23c3a167c36304a70e343588411152e4202124c36506d629b428a82bf0a2629d4621881b0f921f3c7bd836326ce2a7416782eb132a025c1408253206e0922175c5030a26021c96991fb1d250b3e2a29120810f1ac4043828b178e20245948b8502ce04b482242bf965e2d2a159cb2f1441029605293e2849b28b4344906510321d5c839909f01e6435c53a41f583a20d8c0fa89f51442141c208927122424d9c307897b03de4e7c69981391fb220740c387271e3107d60e8836306ce2cbc4ef912126ce4e7c67788170dd207bc2ba944d16d107be31893b883a321e41b3885c835f2de473e419d9ba61a720cdd05d02d106661fb8a1c832b47d488f86988327416c3ff897a830b44849db83fd222a46549ed819a82931d9440d90d0801b13e400641299e3613643d9818481fb0d6c1c540d99c323752067cdd525ae365a057c519014502ae1c28c22811319f43578ce318f20e1c19882a3212a42942e38c6b175e0c6417584ce80ef03647fb405989520c72025c041009632b402c8077035e315a03bc05900ee012c656804118ee3a4c0ac834f19a2) (ReplayFast.packedGroup 6 0x15446888ed2776205c77190ad10f20ddc049896116d6012a049c00f0d9e094a02ac011001e04e436780450cba0404457804b071a0e2c75b8fef0cfd012e02280411ce635742468e7a8087014c028805500ae47c2008c01309ea04e4008814b0a2649bc0df85410a8a003c3678045007e010401a8e9300963df41c6838b02e23adc6b380430cba318c457404387e623b201ac8b10cba240200ac8f309f62402008c01309ea06fc2a2805500a6015c02891f124de04e401f804108a200441b79305002a1ae401a84fb122500d60df800f0872180ca1b881b0f9240c43154015801e245c01a88ed274650da008c05500a6015c02891f1001e1b3c0df85250a821104022804112ba1514359801101e22e4c6d18a8f06762eac1a792d28027004c0df805300a2487c00a803f0082004c27085b2802b004c00a803f008216ca01ac1bf08a241ec4af4015801e1b3c0df853d0a41004e4ac81531d5d003e01a80930556003c028805500260a5c7ef401387061592007c2ab249231bc0df843900a60044007804100aa07441b1837700260cec00a8957013a257c45188d110f2245c2eb832110a24aa40a68901027e03ec6924015a4920aac0e8836306ee06fc21c801318de00544a8889f119221d42ad867106424acc426861f255223f42dc916f1225005692482ab03a20d8c1bb81bf0872004c0d4805500a60ceca0e8015008620b4417838711d5010e021803f10490056051836318de010413d83d7002a23ec439832101f6354a00ac6010fe219ac34e40138ffe31bc0228043007e01041ec80130bf643ac02581a9105a212c4198671053a45e47d685a10355004e3ff8011001e004c00a803f109a12eca4241d187aa492415581d105d219f4637895712be228c29c8ee10d3223b448083e78b422d9a1eac1bf24920aac1748c6f0872011402083d525520f9c051840d06ce19fc44188b101f6359c6b9947f079a14545e7440d807e012c0228043008238747318d571cd2123447d88b1110e18042c48173054242243e543e78022003c020889f119223f41b3840d01f60534489813f1a4d0f56637804307aa254444f884d1192073c1b38e1c87ab06a44198367070e3972174c7ff07ce0ba41b3855c85d3257c0d4885083a30aac92482e907ce07441ea836511a10f9e02880550ffe0a5c008800f007e0104206814d07ce326446482811065103628a8e6c87cf0044007814d1b2604fc48981a910790f6604e895f122e234442888ed050220a2174d24900a60044007805506760f6404e8917114623441748879029a04fc1908d8e87b3507492481bf07aa00fc73685451a610f5e44f889710b2180467c43d586d60742155c451037d064e2818192839b15141e041c98a8a31da049c035249200fc02581bf006a07242a08093008a010422888ef0836144c48180971efa21540b88d67079a50044ad41c992b2024e01a81bf0a9a15144908903008a010404981a1a8fe3a6a049c035037e15142a68eaa806b06fc0298051007e015c02582ab006a13d422d86170a0e144420f86dd0126236c04b883d1f86064422c83c08127014402b845b1286024c21c803f0096068447088ed099217f43dd86e51fe5068621c86ee812724c446e89071c92248a01ac1a118de00fc025805300a20114021803500820f5493788ed104e255c04b8091012621443ff81911146061c1698d451bc607340e480f501f22ff21eacefb1261068601f804b037e014c028804100aa015c1ea83d71a86116c46e8ce3012e21041c1819103410f5e63783d5124e00fc0258045008223dc46e83cd1ace025c07d88410ffe223a1eac4fd07a90aae49c82ab123e3bec4b584f907aa0f9c206887f1df625ac49c81bf0872259c20f85fb228620341eb87c920d60f642d0941312b5103649c82ab123e3bec4b584f9037e10e433883d707b2256c1f38967083e4f5c2fd8601101a1f2431385a11ded0f9e1eb81bf07ce107c77b43e78b820f5a1ecc1bf083e35821ebc9390556247c77d896b09f2252428288051fb64de447743d5807e06fc029804122aa16ca155c1bf00a2015c22d88ef007e012c04b865310a906fe0298051093606fc15583d511dd0aae0df83d709360aac1f384d90952103446d88dd0f4a13e41ec88af027242a423944a9807e01141f381bf0936015c25488ed0a4222ea26cc3d709360aac0d4840d106d12a6288851a87cf126c0df83e6881b14bc0dfc49b0a1a06fc206803f009649bc890891711da14b4677817327451036937896a837f0f5c24d82ab0d6a06fc4779121081906fe0df850d00ae10820dfd12107ae126c155850d242e19bc5fa836306d624340df886485570aac4af92490022003c009801509510aae008800f0026005415584a98a5e52121eac19109b10aae4748967008a00fc45d82ab0a263e1c48942ab92ce011401f88bb11fa12a444f83d510ea2f2446482ab275a1492254c0fb0a59126e1eb84eb0952126c02980510022003c01f8041032223a44aa8c7708b248d4051863911b913ae1eb84ea8a5f25a426c44eb8ad6126c29744a98952126c008800f0026005427594850ade1ffc0d488368adf14e446c88af0022003c02088851e9603ec8b7814d22ea236a275c539093631bc2b585150ade23f447d88b111e6156c2758e110bf64924480456f893615ac28a8539007e)))) (q (q (ReplayFast.packedGroup 6 0x15dc1058bb101a2034c06b917704c2097c1044647890a0ed49ce4641823600a41f788a880ab082c02a4263a1de007c13146018a8a09a22b3c213020114f6087802900720f944e2425d84ba2002288cef9070d143e1408ab4895f1c2c91344598512420221acd8110be0e2a1f3c46f00450ede205813f1c22193432086470c9e4bb215fc0970502181421f83ab0fca159c3c18f8920690ace15f82b285271aa420587dc800b0edc0024259812e328a0eed2a3095d00c654e8ce30c2e1abc53682930ffe28b44378a8b03ba2a049c3841114ea00c412c867f07ce18da149ca6d153a185c123886f1516077454093871d0e29d410c86130972117c14985a10b6e458c33f4293812e185c31b946704f610e481a84350e7e180433f41dd953a31e4268852719c6185c0c38a6d0a3a077412383870a1e025c9bc84f70f621ed43bb87cf0e520f148198179087246f414980f328ce14f422c8da283bb2a7463c8a6d09a2149c28e83d91526156467186170ffe28b40ee867f0d1a0a3431b863b0b8e172422a853d0ade27ac14d84f71a9107762db81dd07323dac042450f848e4de49e287b0885f119c9df800e80d315bc0348510849313e435b42478a1e091c924898d030e1b1433a42478a1e265c1c689950d7221bc4c38cef102e1ba47da881b28ae1a9c4c991050bf625bc369866f131615b43a3836304924edc0e28219048e3ecc4c793b1197210bc73a46b9930e143c4cb8cef102e1ba41c6898d030e1ae44c9843f0cea40b473c46b9932a4584a26896f24ca263a287c9870d86263443786c3131a143c4028fdb0d8e1ae4369898a8a1f1ae44c589930dca25bc28789950bf613ec77f450f8d86143c4c646e58d8626344c991050d8f49244ca46c38d72262c9bc87b3101e1b1c4c98a990d851b1e35c898b26f21ecc407852719c631e428e86c7010a0aec1cc85b7093e3d3c35046c78a4e02244b791610d873bec4ca46b9a72a26243618515131a1ae44c983d9131e061c25c8ed5132a13f470a944c8d731b0c28a898d130e4e544c486b9272a028c3618515131a3d744c446b98d8a1ae2361cc7913261b0c885898c8d874e544c4898722de3fa42f4867f079a3a447618e9a8d772a6427e90ae8d73229c4ca468388be156c34587f28ceb0e346ea4665844e4b6232ac3071471191696f81668c7303546f581628c67059c0b4812d22a918c613d90808c5f024c42f432d865a06e451c4601a0420dca2f6c0d501e1086e81a93e1012e110c10d91e1049d175e0bf90390741161e0e78587079a1f4c3ea901f0dda499a2e5c5c70b11171615d85b70cfa22e434d849f224e3c2419c902a837b17140de90f28b7f061c1ce8beb0edd0fce3ff808883cf338c1c38cf30b9216dc0f3400387e6000a0d3c1a71b6a02cc60645ad809634b22d3c2810035093606a9362801f003c12640ff801e03fa001c00f0005169600787d8808f003c023459b801e1b0a2c7c00f1e4116260078c2e8aeb003c59e4395801e0e522b7c00f18d915ae0078e048acb003c482455d801e35f22a5c00f0b7d14f60078d768a73003c6ca452f801e18ca296c00f0cc9146e00787aa8a23003c3bc4509801e1eb2275c00f0de101fe007807e851f003c147437d801e0df226cc00f0a110a2600782888607003c18144c9801e4ae225dc00f0c5d12a60078b8c8937003c2d24485801e338202fc00f00bd0176007805c88e7003c5bf4459801e2d3222bc00f170d1106007903c8837003c8174415801e3fd2206c00f20110fce007848487b3003c3db4233801e08ca1ebc00f08290f560078fe28787003c7df43c1801e3eba1d4c00f17b50e0e0078faa86f7003c7d34361801e3dfa1a8c00f1ee50d3e00783a885d3003c79142ab801e33d2129c00f1ecd09460078f5e83a3003c22b41cd801e49420e4c00f06a107160078f56837f003c2ba41ab801e2c5a0d4c00f06c1068600781c482e3003c67d414d801e3c9a080c00f1f75024e0078bca80db003c41f4057801e216a02ac00f1715014e00787fa80a3003c699404b801e3bc2022c00f1a2d008e00780228083003c036403f801e185c7b94015887e201a009c5f91f51003e0298013001e06fc01f804100aa011402580510a962edc8468014808b004c00781bf007e01040e4803f037e004c0078045008212cc2a6837a80ab492400940538026003c0df803f00820724007803f00820dec00981bf0a9a011402081a11d55014601f804106f5012e009800f039a06fa009c1bf00a645540094035a1523b42009c00f07810046308825107223912007c04b00260044007814b12c5003e00780110026166c468400f802204e400781bf00a2015c01a804b012642b480d881f1f8a01541e1845a812704e4007865d10f1015600789571cca21ca025ce5f0025010e09c865c806b0cf4008801309ea1c141bb800f0d9e00fc020896912c6094c7494011a492004400981bf007e010402180350096240201ac4fb037e00fc0208035009722d449040358272003c479814b0069010e021814b0272003c02580552306236a02ac00f1886206c40b87c90dd20154007860f037e10e42e9840b08a2244c882936f0c56219441e827b06de08bc11f4055801e310c40b8fb5037e10e48c7916b045a243c8e1883c8097245c46288ec8087003c3438011027206fc01f80410086) (ReplayFast.packedGroup 6 0x11ec735939d002e355c736853f0a7a05cc068892f195901ce03980171aae015468480391cd201e49ce847b1cd6107c73383ef1862043c26081530f4648ac6c9407980aa00e49ce8e691a1211ec73580171762143428381631f661e2c9828e6d0c72148403c84a5056248d2039c0391cd2005c6ab848d1cc6122c02a82ae8073013c05c8dcb0c9e149c00b8d5700aa3424087802900724c140b68d931cba01cc5178e670036035c05883970892390c3c786970e1e39ba058c0b91b96005c6ab816d1b2601cc73380b11cd9035e0f881fd03ee3874721810d1c1502e60e6804e81630f8c1f883e91cc639bc730849f21d9013e0588e67002e355c02a8d09021e00a40278dcb260a05b405c8d931cda3974517801b02223c24245849f1cc60f8c06b8b9f1b161c4c1788cd7056e352c5c740d783fe07f406b8e6e8223005c6ab8dcb260a05b43e28d9281af1a5c721404f9cda2e9402a8d09022239ac2408e6107fe453c24580b11cce005c6ab80cb021e00a46128e6307c6013c2fa88ad0e3a035c068404f8162399c6128e6307c6015468481111cd6120473083ff229e126400b8d571862044c705868d009d044e1f18e5d05e22ec408986970d2a083416f88428227005c6ab80551a12043c72180d105ea0c6c6564111826a02c473380171aae0154684810f005200e40a98d93186205cc05a8e6d195a39746129023125e398c00d8e4307c607f402786f7024a382c38e848b05ea17d206bc0171aae0154684810f005200e40298697003639bc05d83f10cf102c620180b11b26005c6ab8bb102e61ada058cb6b00e7005c92c930480ab02c402a8e67018a04b490f8e6c80ab01cc21c8055016205747368543129610a2039ce6907de30c405a81211b26472400b8d570072009c08a87010892364c05880171aae05cc65690bd1cba229413780d700350156058814f1cda01cc73080551cd202c4088853f08f239aa088c11f1b25015602a84c300ca047405840558162053c6c980731cc200b400b8d5700722ec46188e6d0a86228408886b91c861b0c8e481131c161c04224805503fa006a039c0b100e6059c0e6c5431cd9059e5d880b100e6230c736849902ce007c964867d05ae3534242824282cf0ffc0ae92cd099a19ec6df92630d9207349f3800e80e701cc7364121829e02c208fc0b1025a005c6ab8173240a32b2039c0b1029e364c6188027002e355c7348115007205cc6568e5d023e04842a280731cce42f44528701016a09bc00d80d70891048609080b0823f2ec41ef83ef0c02399a039c0730a8a482c733411187d60f84734849f1cc502c600b8d571b9607cc08f8e69002e355c6e581110072034c61880b1260a397492c8a2f1cce006c1f783971c8644ac8df8e0a823f372c00b8d5703e6059c7308e6d023e1504733853b0f8e0c8c0fc867d002e355c5d88d4d05ae43b47058e6307c60d520fcce6d01a6005c2898d81288e4c120b3ce6d023e1504733853b07d2372c32780171aae044401c8c3102ce4c1472e8a2f00360e5c7218b7d1cde07fc1dc411f802e355c6e581f9026239b400b8d571b96044401c8bb10402399c05c83090cb21264267894b07be0fe42038e611cc639bc34d802d074a047c70581fb0ed60eea184cbb1083a0c24721441d82622ec420e84cf080e353433e8322883b372c09880171762131c191867d072e353432b8e30840304c473680171aae372c5d88403099e126418482012592034c0f9420182620802184cd8905a1080633e805d171d07e60ab81f382da364a08fcd892255046634a8ec119d103f620191a8802f005c73640d783e2387203ac2831739005e00b80fd1c8601d46c9811f0a86128459c91e31a1204646128e63007a47ac73380d7024a30c206bce4303e607f410081f901a238747188e6f1c16035c73041258bca469c730411f802e047c61880b51cce15142af411f9862047c73184ab02490abe7d9939c823f01d46c9802701fa390c734811f16b21c048e4411f81fa390c36280d1273903f600b8bb1122a196c72e87bf219e0c2496a92290a2e03f203ac01723da053c0a98e691a1211ec7354017802e398c03a811f024b3ecc8fd939c823f005c73183f900ea484c8f140179b96047c8f68d93024a390c0b791e3195a397400b82af04c70e5c00d412580ea049208fc07523f639a41f28dcb007a01d4327811f024b433c72e411f9b9639a408f939d01a20ee461840d19c8607e413140759b9612842558e691cc601d468480d11c8630c4092839708f638c420e8e6a84c7098c705441d97624e7420f841d1cce11144a68cac824b39a46e58bc30a5639ac20f939c81a301d40b192d51cb901d609280d1094e2ec403a81028d8b04940688bb103e608040fc8e1d1cde382c2bb8c4c8b77097c3fe8f290b76007432a92c885eb0bc417a88e71c39098e7218bb103e607f41008e1d1c62098c73746c3822600e40fc802b0a86053c6c98c31173a1ae65d880b50152399c35bc26919591a360d2805304850d561ff86471b962ec40798355026205b46c980d3119a03c433e869b171e195e6bf930486ab34241ff86471b96044401c81a50c9e2ec402786971cde195c34a884924c619a4389816d19ae39746c982b71e920d54911404f9a120694721804f21fe3c32327c0b11861191e2a1914e84c3054c6c940d78c8e)) (q (ReplayFast.packedGroup 6 0xab615693a9277e094c27183c086bb052c1ae43a383fe16ba1adc26527710c4e151909323f64be47b2430fa19e47ec84942e386620b8c1bb909285c70c3c1718f36861f0cc41bb8a3883670ab499040838106131428b8fe9212206341ad83a281074aa41c384c5217a145c7f484cd0a9e5034189830f0106508ca0884c68107145c7f4854f281a508c2f485eb02b6054404184df0e5a109c2c984ad012606cc82644df8a9e0ff412e44cda84650440af84c7a772030c00343a38746153a261c7ed1db628fa260c377210112ce40090bd0aad129e92c92390aad12960ed8830893f05740a784f088d311a432c84b324b61a7a239c1471ff5012675780491d4911c677d80fb14c10fae3ff83ea88d713dc21f86ee888b0ca4977442f8126003a20ec51f1bf10b36166879a822b117c3398114882b148473f41138a32044a0b8c415275a052c26f817085c31a4417043f98d6219f45dd885722990fae33e85df01110f8e7498edb25b5016e21f805a87c30a741a143df86ca04fc85943c38d5208d21ddce4f1ca611ec681425d84ba3a3c4888e8c8763168c38f43ab82fe0ca41ce43a59076091a02cc2a322d23adc0f0805917790d7e57e8a9d1396421c562435b8dba17ac2a4818d02be054c1af85390cb601ca1aac68b1e390b5e1bb8016856b19dc7834291827e3002147d26104fd09de1e68097195d037e33382ad01be0f0a003c61f20f2001a0cdc2d70335044e94c8112846b0a8423185dd1182118c9e4420d86ee0cb40f6d2e705d2199426441d9838a280a0e9c3ef24b907460a9927e83430eac58c941482c7025c535412990363e6a069c0291b1502862f38276808706840218a45014229340e88043148a058c51e80d303b2294a021c043144e058c51e80d314a604fc0e98a572822293427c83670251074e0218a2701a6294c43787a51499010e0698a5303a6295c437804283a7034c52986170205010e0218a4c8143058c51e80d314a650440508a5683a3010c52b416382c6061c0b18efb14aa12e47a18f25148a0d9c1b58a27264a275a0b1c1631499068677d8a5482c7034c4378a5281a706845228ed501a6295c0b181a1148a14545268519147a061c35d8a54834328d40d08a4d2492295447a8e2c8343034c52b8efb14aa23d415f81ed203a2604513937d13ad058e0b18a4d01a6295c7708efd176626040c782811752006a0b1c0d32216295a069cefb14aa17ec0508a451c5a28d2050c0a1144e010c526866f06ce2fd49b38a528143010c1c18a4c8087010c5138a350142291427c86211d9e0d8c5298229008e040c76c8b828143010c51385270d9e052c76440438a4e1b3c3d28a4500863b22035d329084900fe035806320a601042398e4c8003000401f863b000200fc0508b8301a6429476c40d3800218f42e386971b0603bc2c4403f854a3bb40b180ef0b9600fc0008b51179a42545c18ea9071d00fe0b1803f0296034c33e861719c60ad423883b1174100fe01f81a10cfa0a9435980ef03a6131c37f828f05760e3c2dd83311e8d058e01f8163054a3cd40e88235170507460e881d3a14a0e3c148806883a30a947ac81d10d6619f45178baf25aa25520e8c1d1054a3d64000906f0d2e0e3c5e68ea883a30a947ac800104fe1b0496a8a2f12a902b605681d283471acc42f82a506be2e0c32a81a3028e024a000c001029b0ce40778d82800313ac19b80010b921a8202ec14d0cd10006152867d0d6601747ac8f35026e0e5410681d1000241bc34b86691f7225045c1835f1db209d41c786dd28ea0d465d7851c80bb04c433e805d27c90b1610888688477343c1628e0e805b01f41f6402b8052009c5f8802b004e306c11d82e3002e19f41aa8c27005a30dc1a880ef07260d6c0618c108477219c1aa80270056306c1a88efb047624b41b5801686b7159c34d4355804e00ac0168c3718362cd4478912b0af603521a8c0270036309c1a8839718210d460ad8391002d0c6e20685248613188c5a142f58266211a16bc07720ba05aa158d3b90db90abe09792f084bb09747474261887245aa12ec47b1a25084e2948cb88407018403184f506fa13ac88e863484033bec56641fb83763bdc0fcc5c3097507ce76d8cd283db13e41ad900a839b373c69d848d1b9905b6109944109761004a2141678b3e4a242cc412589ce217a090c68b1879047e32d869a80d319f4034411d86ca16fa08ac6ab17b1044e358842e813b140404e411186ce4342043c6b5010d04361018f2a821301942b0410386a2011a06dc68b183d035e7e18c0681a3377c7f340b98096224c21240b18a961a8203cc0790d3902a63cd865b00f3121434d40738206042423580db1d7101566b18bb48073002c34e4017802e00e465680a9186100e600b8bb1186202d40598e6704ba38c200bc03900e601546f28bc300f232b400b8d5702e6098202ac0391cd20154684939d08f6107c735407980e6149c01c8e69176201e41ef83ef04d2399a03cc073007201e45e180bd007239a400b8d5700aa34249d7806f18624e7405880b903da03440998040817300a492e921a816302f488d807280f300e42938055176209a41fe939c80e700e473480731cc6015468480171aae01e46e5816d1b264c1472e8a2f0036035c29e4079807239a402a8d0908f639ac13080731cc600e473480551a12) (q (ReplayFast.packedGroup 6 0xa367da86e9049109de74e8e071d59001e8028ce305f2001c8128f9907f614341468acb13622bdc1e68097051e42f413b428f882a47d414744159986378c3f68edb1e710fee17c8007051a2aaa17cc0031f32409400382f90a1a13ec74043e9827e32e476d8d9685f316ec2e385af0a7a15842058b5b0f0e230213bc81504ed0b2e123867f02c629ac8718a7284ef2b2c4d88aab04ee2bda164ca7f053a280a003cf99014609f400380cf1d263e6412a90472156218a003c6df031e0b240a8800685933e64051827d04123aec00e86af1dbe063c37085450dbe448c2f5823d1a820d2a003c00727710a3628a86e084fb143425940839f321314041426784ce171a041c0831e89099e0cb85af0b76161c29e4087810e2782111c6710cda2792110cbbb19ba148a0d6c5a1212904b60619122800b00145038549025a2a0c1b382d6825b0014503836f035a4cdc4da822115fe0a0444e832d025a006c7e98297018e1082110c005140e000686181c706de1dec00041ad800a281c99c8005140e42dc0d3c10304ce3f7a002c0050a920dac073c371002d00162a480e715fe4414405874d101a1a8c5418415043a26d414e836b0ce200140d390e11496005c0058acf035a16849508af5248a4d5457d41ad8e4244049a98afa834f15240738aff220a20343e484150bb6175410c81a5090e069c16181a50a92039c57f9105100a3c1440587571506105410e89b5053a0dac2d090f315ea168c57d861d2202166452581c3202e0be413e41a78a92039c57f910510161d3440687c91506105410e89b50bb6175410c829d06d619c40e482cb1496069424385a1220243cc6978afa800b15240738aff220a20343e486a31506105410e89b50bb6175410c8671034e2bec0028a4b220249142d08af50c524d342b840cd834a08f2002c1a715f61524541829d082a1754338836b01ce3eb457f910510223bbc40587570e9a0884111821d0bb6246448e832121c2072413e839b034a033408b82850506379c57a8005035a0be2002d1790f820fa400289e6834f1524541829d082a19c41b580e715fe44144088eef10161d3411085db123a069c18f839b073a0af4164828502fa045c8259179087209fc08e8aee834f15240738aff220a203435181a70a921a74350867b0b424a8457a41a78a9210542ea80e715fe441440687c90bb608640d286a10b42121a073c4451506105410e89b50642292c04a8afb063e15241b586710baa15b4405874d051a0a744379355159e039c0d282cb01ca420400581a707f5039e5418415043a039c4da44458a920dac33884150baa15b4405874d150608744da82bd034a039a20aca830a92105457f9105100a3c148454415a116152480d881110de458457741a78a920dac33884f50d7e202c3a6829d088a201478291e7136a20447778aef0c46246448e8187023a0e7c193927102be09ec29081a71bde12f43a443fb8a920dac577818705122a0c5f5876f073e09ec14e867109fa3e5467f8139136a059430c80950a4210541fd91d90fe90a2615b804683930a6c997412d802e11c42a484f505120d9c1b581571506281c0a385b1113a19f409681a5036a2bd48e58b310b420ed4286858f0d323c240e4925288e315240af8153002e0a261b3836b1506430c503412d802e00041b38a8280bf11c42ef403f807e063c784403fa24a015c265812d02b6017c32c865f0cce17b4284803f1781017e892815b099604b4144865b0cc2017c2f785ec851344942a1814f02b604b44378289098e1b72144c5430a9a149c1448ea518922f4c6d080b517a24724759870707e233aa144c543099615341448e830f5e0e32144c4cb051237dc5e98bd08f5f4f941448ed080d7181435187c90ae2189c98981a5087209ec03547ad880e04dc02045658d3a159434c47ab8cfa15bc7b4869c89cb16bc4d8866d0bfa46121f3c5610542162a119c36f0465003e35883e7001d106e272841a86bf3bec1af40319df600c2159cefb0565029677d80a4830b3bec0c247a99df63c023d2cefb1d311e8e77d8b5684733bec11c47839df625923c0cefb273d0b5677d82d48eff3bec5fc47799df6366a3bbcefb1c111dae77d88f48ebb3beca2a473f9df6514a39ccefb27a11cde77d93f88e6b3bec9fb47339df62972397cefb11bd1cb677d88bc8e573bec41a47219df6204a38ecefb160d1c6e77d8a5a8e333bec51647179df6292238acefb14811c3e77d89b28e173bec4e447059df625ea381cefb13551bfe77d8a6c8df33bec55346f79df627d2378cefb16211bbe77d8aec8dcf3bec53a46e59df627aa364cefb119d1b1e77d88ca8d8b3bec54046c39df62be2360cefb14391aee77d8a508d733bec50646b79df62c3235acefb16291a3677d89848cf33bec51d46579df6298232acefb1515193e77d8ad28c6b3bec55b46219df626f2300cefb158517d677d89a28bcf3bec4e745e59df62b7a2efcefb15c9177677d8aa08b973bec59245c79df62b822dfcefb163516ee77d8ac48b5f3bec4e545899df62b222bdcefb164d158677d8a9c8aaf3bec55645499df62c0229fcefb15f914f677d8b208a773bec4ee45399df62882295cefb13f914a677d8a048a2f3bec50c45019df62bca271cefb1385137e77d8a12899b3bec54944ad9df626745328ab7124a2ad21e0c0b320a1) (ReplayFast.packedGroup 6 0x1e44225834b08f212a47384099803630d4059802701420d8c5348dd5009e39f40998f2d116602f473c8311197202b438086fd0e0e2eb438487911d06026410980a70c82074c68785471abd029e5dc81f703fe07c47078e851c4a15dc2ca911f227a2f1204cc3ef003602cc04c8281088d02860ea8e4680e30d9412340638cce0ab2027c063009e150c74140638142029c038838d2102018c02740a78142013c03193e481430dc402784cb00e2150c0c7806d068d01c602780710a86000c199941880e3013c26584ba80c7030c1088056809f455c9348697026a408c31e80630322481c053804f0cfa006c1888071048a02841988ce91cf23a1461a8d5f07e207fc013834b032e03d43a44071826a408c027867d056e1a5c031834b026a408c9039229003604d45dc8e85186a32e403880ad050e1c04448871105de08246af814f19ae343a027c1350322408c0318d4b0d2a002c086804f27721b7a086c3a922e1013e02780a50a423a0a062c3cd0b75019607d868f05fa1252031c063009e002c9344063826a0644031833100ca030c34b80c5021a50643578363028e0b7c1214147893249a2086c3630562380432340c5818619f41b1892f07160e3c3598d81064a0a94117814f1bd6051c6f080c504ea04341d791b2818b0d8c9dc406380c64494061801a80c709ec34b892f026a44940328d4b0d2a0c0418380c50d6649a474b85ed00c503161b180a527724fcc1c686af06a21b72031c053125e0c4400d8d1f1d66334c0c881ff0052018c06287bf1d4a31246bc83f100e2043c1e0423b8cfa01a434d84030a1108a60c685668443054400b4217807e005a103c23b002d08161e884b081ff222c5a280fe83df16d43cb408998f2171404441ed807e51c20f1cd2d0826103c332842e836b070c0b341b38702001a0d1cc55214a41720a6cb0513762ad457583b71511044e32a86ef210e188201bc28d0f7614d41f781130e5219bc86f8a291016111c3c9878f0e96112492e803702f1044e3da8811049102a630b8fff0c75024e01283ea80e708a4359885f034606d4049403f82260d8c01f80a900e6042e0a686b3066241bc84190a5212a042c20381b3099e0dec0a3858e80e700fc03981a7854a071c0d3906682db0a5411f41418452430c44e8157047e360c0818fd30a1217a4826919080e700fc039804682474c249fe810280e700fc86180a9007e0d8c33e8181029a01cc0e381030db60d6c4aa9023166d044e023803e8213114c26440cb8b860ef477b40a9800600fa043c139076500fe089808706ce00fc05480cb000a071454a8e4914dd032e065866f09fa0d040848a7f24ca29ec2fe944d218e41c4402867f0d123b141cc8a251fb20784a2b410988ee2a62065c34114f102a60548113010e0d8c19b8339066221bc06584f5038a0aac0f682e908424c1c21493e7225a03b41768fd3167e100408692f68197021c08980a9066214341c58e808153143401f808706c6032c05480d1838a00cc32240cb82260d8c00d83911c8e42041c640a9810e0d8c6b581ed01520b12037c5bd02121a6201fc03f26ce00fc089808706c60714938850722424edc019866501a2113c0f78b3f209a094c00f82210a46066c44a81e9089e115428d885306fa010426c8216807f044c043806f0d6200fc19b8331109d01be0898087007e0cc41c58087022600fc3588d5f00de032c09180ed05a1048e35882df1a1e0ce433e83631e6a383c39886991c4a081412140cb86620cdc33e86971a9a19a416f8d0f05520a9c70787311c4a081c2d681e280df021c0898367007e0dac1b1846d08de166c091846d0cce134479a8d0f036a335c06581ab001e1c346cb806f0281048e043836305ba090201fc67d06c635ac1a781231c8e0e4c1c88dd5003602a47588f59093e00fc438412387160a8c5dd9083214a425418993591ca1044e089816d010e31e42e283f303cd044e0b68123010e0d9c544818702260fdc0e282eb15210fde544843914e644847a98a7e8227048c0b683671512021c089903714fe071454885fd1c5a29aa089c3f714fe141c08943f7830e13e429a8d050f7505b6091808706ce0d8c0e28665088205b4147ca6b1522392453f416d8cca11040b64123810e0d8c332812308721abc33e828f0a1a132407683f6851f0d9c043866f024610e41b18415087e2a644028fdb09fa44840e28a6714c60a3c766827b081217642118fa1167e16842d18d36882b44842fd8a791c5a2992091c66f06ce021c2fd83630246091c140936f0fce1ba49eb84f5003607143118fd32156108488382e90a5e0aaca11902901461a82091c6650d5e19f474f82252102187c2d685f701da102409193d709ea0fde6f58168824709ec2fd880d100a1f247ed862b0c0a3b34531408782460d9c1b583f713be17ec716808682470d9c1b5808706c6105415992710246091a20ac36706d602941b1841513c605b630b850d08a2519ca0f93e70c8a12140b6441586ce0dac4ef84150bfa0f645b4441586ce0dac70f808684470f6411142b588be1a1c15a41158ab2045216cc67d0d3a0ce4112856f0516116416c823c85f30d9c30882f90e8a201431f86be876f17f41db43fb89f6423a19fc48b01f64272149cfdb0816312c26b864d067e0a4a17cc21d0c22404a147c23f28c21d7c0d283b51661))))) (q (q (q (ReplayFast.packedGroup 6 0x31660786c080cb0bc4065857b018a01947e182670c363fa4709851c80cb031403240cb85e2036c2b080cb0fd5036e2e380db0d9e0bc468d83250a7e04e422f868f076616ea06dc5c70d82427c3ab87ea8197065c2e385bb0eae3ff40e1902101f61a3c22f9063022a125c29e85bf078a3212062c5bb0b8e065c062853f0a2a45bc7f4861f04cd031620580030d5203ec3478561046a02fe43d88c080cb15841f386ab00ca171c37881970d1e007c2b086af0c363fa428e83871f9e1e6460786c1083634b2032c6f10b76065c2e3853d079a12e45b3914b00ca16844a940b7a17a130a059c507064502b666f8cf0811f2cfc5f28592803f00a48028ce3003e006c85580ad025a023c1f19047019d02b68028ce3003e006c8558fd30052001c267401f803e00a48028ce31332007c6718029200a001c0568ad11352025c0c38dd5217a32e2056c01f005240140038281134e10fc014801f200a1c0c01f85fb000e269c0c384fd100d023e05f9122803f02cc8128029014602dc056900519c6001c357938b003e005c04780a50cfa0fe442b81e91a8e065a047c01f000e00a49c586df0bd60d7200fc01f0dc2001c014938b0352028c36f85e919c6023c75f401fa04a00a48fa80a3016e338c00f80c51ce9007e67186df015a02dc01480a3204a47d40658363000e4e2c00f85e905fe39d40cb83cd07f227cc0c3811d1baa0c7c0af9229246e158a065c11714d502de8128ce3005202cc051801f200a001c065853d007e253c8fa83791e12449c82182971e4a2f7400d80b703120e8c74240cb99c600a40599005000e1a5c20380cb229e218a065c407225102ce00f84b91cf9007e0568029200a338c8128007003e2c2c05180b323ae0f741ed911f00421a849628fd3112102ce73a8029000e4094671801f1616028c55980ad200a025c73e8cb9091a1fb46af401f800e007c31a83cd1cea00a467180070de240941ee83db223e032c38e85a31d09007e01490250d5e02cc27a80db223e007a06dc007204a338c36f85ff0166036c07b810509ea13ec0868117879a39d2086c0290dbe17a40038aa9021a1e5413b825509e1043636f90050dc21abc349878d07c6159488e41058d16156c357879b0d3a1a844388bbf0cfa1f448d0845f09f604141e68ab513e22aa42fd8bed1faa2992082c45f1a0e11e423d8e8b1a2a35d408040f781b600a46718007096e028c55a845f2005036e05984f500521b7c2f48ce3204a001c35785a101ee0f3400f80db1e12410c88e40db8b4213d434c87950d421e5c74a867d09f611ec68a82af09e20b6c575401f87ba47d468c8dff003e1a84168825c81673a040148ce3000e117c05985a101ee041406d84b706aa141c57540db8d16338c00387970d322c1432d867d0a0a1bec06d8a0b0536293a082c00719c600a405980f70b4219bc22f80a30bf6168c3cb91810a0e2b9a07bc5a1156a028c2d18797156102ce33780ad0dbe17fc3708ce3000e1abc0598ab50a1e3e82059c66f0d4a2af454d87cd0dd2141438f93d705322bac58284dd177d02b601480b30146001c0569005204a26e44ce80f7157a1f3437483cd020a447c73a41058c421e5c74e89b728b6205207bc5a10b461e5c4db40ad805202cc0519005204a02b407b80bd0b42168c3cb88a709c503de453870a817b10fc25a87e9157902b680280ad048e00a405980a3204a1abc4cf80bd12e219f485281950d3a31a406cc7891ce902f6345855b0bea17ec22f8bec816740146719025000e26ec4e389a1016616bc4d884e509f227041aa8a9b0cf6276a059d00519c6268481289c7079a00a473a8507102900a6014900507c642f4104815100eb014c00b402980ea1abc37084a101ee19ec01480ad27261b7c2ff9005204a001c00b80b3017a091c3bf84e30e1617d438786210bf2168c21f8293238902f637080b30052005c35784a101ee19f405686df06b612443bb40b38052085a03ac6af0dc2128407b867b0cfa00a40569393200a338c00b8075051e0da44bc821d06d227cc5088eb5140501d62d785610b7614fc04b83e880531b8435784a1034602b49c9900519c6001c014835f00ea19ec0a682391a1e39f4740815f01b2107c6d34075922a00e2014c6df19c6001c014815f205a4472014c6e1095612840d180ad0dbe401467180070052099488380d91a1e39f4109847f095900a637084ab0942068c6878e751cfa006c6ea8029022e00f41f280b70166190c7408159186a01d46cb40b3816e1b842558e75007a1abc25081a31a1e045c0148e7d09160e5c6bd8e470f1a3a12056c6df0bd624ac02340a7a29a4294082885680a7014c04c8bb9126d014e0538dd50726391c029867d1772364474140a78132053c68781531d02030c23d81af1d05028623d8e7c80a702b40a780a1014e014a056cdd50726391c05682af00a502b61b18231014f029490c40539a1e02641b180a7040e0b0410581c11c8e02b42be8052815b02841b180a7007e0d946ea92d3030e1952053c0a1014e37541b1803f25a6061c35c40a7815a391c04c8133014e408a056c0a5007e14a41c98dd502a63a0405384f70d71029e01f86e5014a14a409c80070a721ddc84d93148143071c0234099986a02841b18a691baa02640c78e830a4e006c059804f1cfa04cc28685451d0239e48e783ef0e0e) (ReplayFast.packedGroup 6 0x423c4028ec51e0a0442032c035001e01dc575803f211e20147ed86d3156900d600784fb15d601dc0328035001e13ec57584f51512021c56887a10715021e0078065058e293a032c00f09f62bac0328a8900ef4c940234065810e2c2c0328b130c12156c00784fb15d613d403b8ad1056a282c8529095038a0ddc79f4065810e2c2c00784fb15d613d403b8ad103021ffc55a8a89137600fc032408789ea003c27d8aeb006a01dca00808680ef003c3d0914717762c4c03b8a88810f26ec55a809701b6186c06580871415036e764852303e5032e007818100a62a245b28b04810f1ffc358867d214a337442b8f0924d251d44a2406588be156c3458c3d1416429484a84b70b42400a029c61b10060c1c91d4035801e13ec575841109ea014c54480871626019401a8b0a810f003c27d8aeb082213d40298a89007e005c1bb80779cca282a032d3b7076a003c8be861b1f66165c0df85a1160a00fc3e04035801e13ec57584f50cde156c01a8b1322fa2b4455a845f079a1a2c305803f0ba2065c3ce8a0b1d3e30f44dd4035801e1a143048035082e17f450581c5160900d63048685001e19bc5158aeb082200d427a80531fa22a22029c14b0a5900d67e4800e805310946a78426801f032c2b080650de200d429f80530af6003c2d794650b75003e00786af0052032c2b080650de200d429f83850c3e0f9c11c809b06c60d940f186c080a700d429f80cb010e1582014c0290196158401a853f027e365a014c13900ca1bc40c380530052162c065856100ca1bc401a853f001e08e428582f70af61ed4357901b06be459c3718e4b0d81014e03286f1006a036a014c2f100ca1bc40c380cb001e01dc6e2802900a501de065856105420bc403286f1030e04e401a853f02a6053c03b823908c239646ad8c331a16428c1b280f901ea03ac391871316da05da06dc2391ba1032e02380cb0272019437880350a7e036c285857a81b7032c09c80650de2061c01a853f26fa16bc11c82f70f6a1ca40bb80970b75032e007828906f61b02043c13f21364c542dd4065801e020c2bd80870a7a1a143d18065098a429436080350a7e032c023856081970d947854087806a14fc032800f0b76102c041857b0c1e13140438649019609fc21c80db078a10c43c28fb509b604e409f856104f23b4206dc065001e020c2dd80870c9213140658bb304fe036c6d18333066a0ba206dc0350a7e102c00780f309563adc2d78097266204e409f8ed10ac1032e262818d031e152c3ca86a100da0f44102830b0b39021e032800f0b7600d429f80830af64eec40e872710361f3c205860f098a021c13f843921d210c48b985ae810f003c03285bb098a05f40c6818f0a9644043ca86a10b5e01b404b94730409019601a853f001e162c041857b0d12019404386c10b764eec40d88190f9e1d5c10f81c3031a063c065853d0aba152c39f8b7b0b39032e14d8689006a14fc2ad8e76810f16ec00784c50cfa1a745c9821500ca020c2bd858b0d1200d429f93bb102e021c25d85bd0b8616fc397918a80cb003c041857b0b161a2426280350a7e09fc2dd84390c1e102c9dd86d9103620643e7875708620f1403290730d8219f483a80878b161a2401a853f001e19441f3808706f501960798173096211741d94035801e01942bd85bb006a04e406d8bbb0d8233bc40b8ee3215a032a06dc035027201942bd85bb0c1e065c78a88171dc6036c2b0901700a70e2c02940db829600d600780350a2601947644035806a003a065c14b0ac101969ca800e806b119c9e1400f801e04e42e385bb00ca15ec01a88c50a7d00d601a814b001d0196032858b030200d62b085bb0b8e003c09c80650b1600d42d780cb0a7e0c34231840b2516230429e87b10d160ecc2bd861f070a089466240cb806a16bc2b085bb00ca162c06586f10ffe1ac42e3800f027201942c5857b0d0e183c77286c1256204941b040cb8b76036c00780650b16149c0c380cb0a4637e474d81d125160f72065c0650ffe162a01ac5610b76171c007813900ca162c06580970c2608742bd90990a7e00d437881871e323c7c39281851ef6337407b825708da186c0da40358b8e16ec2b090990a7e032c2bd800f048a3b6c04b85030a2a3fa493f853d07ba3fc2007c0650b16171c01a857b001e1bc40d980070ac20e142d785bb0326426429f400f806a15ec007853d021a1b042dd85c7079a1a2c032858b08be12e433b8f850f3206049a88560821b003c01a857b01ef171c032858b19ba12e422e853d0b7606b4801400f801e16ec36080350af603dc29f80650b16186c3ff88c70b5e158410e91e7012e184c3b28f7b04ae070c0b3846d1ef1003e01a857b01ee14fc032858b0c36149c33e8cdd08da059c0ef800f0a0e1b2c85293e71686133a07bc0650b1600d42bd85c703021584062c4b9214100d62dd80650b16171c01a80cb0b5e03140e181e11dae14f2062c0350ac2183c2e386870da2205c06285c70c1e1a1c36888171f6a00d42b0881920423b8c06585af01b603dc460853f0d6201942c581058546217c198845d17f60c6207bc0650b16171c2f0908b0d820a8c22f849701e60f3a06dc0650b16171c1e283cd1d6e14f2065c5610c1e171c34386d1102e3b8c36780650b1609148f38097071a1b0462f890a806b1b3c03280350b15)) (q (ReplayFast.packedGroup 6 0x80c0074211863a003a034c069001d079e0f3800e841b169400742098c463d02103c6230f51081631187a483ff15ac00741fd8c4626ba0fbcbcd001d0136026800e83e72afc00741f186ea003a0f4c4eb001d078e1be800e83b7499400741d989b2003a0ebc63b001d0756311919483a7188c8d041d18ef6003a0e3d3e9001d06d622b800e83670aec00741b18c6e003a0d7d467001d06b61ec800e83532a1c00741a790de003a0d1cea9001d065e329800e832b188c39941919caa003a012c025001d062e901800e812b0254007418995b2003a0c2cce3001d0216042800e83030e64007417b8362003a0bbcc79001d05ce2e0800e82e316dc00741638c32003a0b0c617001d053630a800e828f172400741458c46116a0a0c623052d04b622a800e824b113c00741178c7a003a05bc0b727c504567e18114822317ec088411580060dc40238fdf1b0207147e9910702821082088c4f90029031e0969123018e09fa087c43f0865042e1b7810a821b069c02341098a1a0832069c10f01a503e601f87f081ef00fc39d405380a6409207ac54d0ac901ce1b6807281d70c3c43040598cfa016206fc03f0eed035e01f8b468197052c11940bb86e205c2043c0df0605019601f8ee6807b08543d640378d5e035a01ad3850ddd003e01a8187001e00fc27e866f0d7e2044777839d063e203c3758535073e02ec0fe8533087212f425f84b7006e01940af815902c21a74560942f18221e2c6f1803d11fd019610b800e806f003c01f8017001e00d427e81871bea00fc33786bf10223bbc1ce831f101e1bac01b853302a2056c01a84b7001e13f434e88710d42347433d85a108fa23e47bc8af0806f003c01a84fd0cde00fc35f880f0dd6061c29984bf0a6a2044777839f073a07f405d8036806b03ac0cb806501ea00d4065800f0cde460c017808681d703ac032803501ea032c00780f714062f24043c08714fd03de07a800f0196460c03240eb80ca03d401a80cb001e0a8c1989183001e00fc7f688170dd21af49ac8af080cb03d403280350196003c1a08aca806b03ac07a80cb00ca00d4539868701ee091c007866f0daa00fc40b86e90ada174c890940114d610e4340403581f2042401a850301ea032c07b8065001e19bc01f8bc91fda197440b81390dd215b435e810d254a25e40e289c0821b174c16b89f3142e098489040f981ea032c07b8065006a003c4d48ea1055603e2084c0f5032e032c007866f005e003c01f8475250e27a42fe81c5152103de07a80cb01ee042418288171dc61ba4086800f212e27cc01f86bd038a2aea086c0f5019603dc084800f060a206c7bd821d0c22091403280350cde025c12b81c3067a0e34007802f0cba065c09c8bbd09fd042607b80f50196019400783570bfa2b5c0e280f99cca27ea07bc035070603d41228163071a32e4400912081eb019401a80f5000603dc07c8a7f0882064c28a80211fd20f7433f8a6b079a3bf476d824702c6330207cc0f701ea00d4003806501f20424220851500423fa477e83dd138e3fbc4d0410988be003c33789b1070a264207cc00f042e00d407c8139032603d40018aab0c26025c10e80f700ca003c286837714060b248f387650ec63dec9aa825715ee070c30d859f075a3ecc21340f981ee117c07a800f0cde03e455580970c2600fc98587650ece406c3e78727102205ec2b680170b9e174c1bb84371406123c61e40f9806a01562209165000e1abca0d866708220084281912108a63c3c0db83a700aa08f207bc035000603d40328acb14e611040c985150a063bf401081391fd226a456e8aa50c1a087404b8411283645bc33380f70eca3dec12b81c3074e3c3a07bcb81055627ea07ac00f266a00d4337806509f6000c539803f000e29ac0c585cd0b9e17f454881c513d216e40cb87ff00a60b2a065c00f01962bfc99a8087153d032e06580eb870600d2053c2a30cfa1ac4053909510be0cc4852838d18d611b418c840703ae076c13784bb035631da065c0cb001e039e01f82d681b70cc418940cb953e287c007803500ca2b8c22f866f01ce065c06d868b1646032c4c19121280215142a0844d08a60e34036912310c5036e007866f00ca2b8c22f8a9f01ce065c14e803506d22b1c0758b2326aa036c3b18659279a0d0a075ca9f053a003c1b485030d62032c7bc8139028a0d0c3b18775163a21dc2be8803021201b2065cac708da4a2c06540e7a13e1a3c9a8875481b7003c33786a50d06276c38f40cb953e003c1c689cd177a087484b80970c263062032c0350e8e01940658aff00ca032c007803f07f6201499380e7153d032e007803f006a19bc3a383410196205c77186e90ada1af404385d515e229fc84581d881971d1c85d4087800600d2032c083006b2ad400780eb006a019454480cb1376036c043866f007e0874309809701ea0a74505833107ad021e07580db00ca2a2406589bb043a021c01a800f0cde2ad43098097007e03d414e8a0b19ba137427383770c66448207ac00f210a403c3c285d3206e10ca075c0db0196021c0328a89006a003c52780eb0a32344456840eb93761abc55a80970a0e448473f8271199d036e57580651512032c4dd821d001e00fc69540cb810e003c01f8035211e201474f800f007e0194544803526062baa043c065151200d40078b13007e) (q (ReplayFast.packedGroup 6 0x55423d80ac80a33b84063801b0466020c0be818d031e4cd401f86a5134a25cc14e8beb247a1dbc405839d03ea0c7c05881fc807b3b8485287ff018e1b745d9854f0bd606340c7823d047611341214025832614540a88bb28043003c08a8021004a027428a8ee1214a5062012c021001e045401286550dfe00c411840258042003c012803d00a21c742fc8053275601bc35c806300b901be9d5864f070a187c33986350d560a741d886b7044a509c0f092ea80c70e1435780ab03a63cca029c6350c0a18841248281190e1cf43768ee30fde479c35c92ad00b9014631a8605022a1abc33d80510146193c34c845f0b4216d435b83cd0d162af43e687d30faa2f843cf86ed0d7204143ce81c3070a181c31040518cf61abc233851927562eec1958575014a021c0318edb02a6396c28881ea807b003c01080251d3e00f49ca818700a610fc018870309c612e422f85f9241214dc38587bd0f76186c3e480511dc650542f0908b0b420174382403180620afa029c03d030e17d492586f719ba017463d93b6807b4e5401e87ff00a60afc33d80a30e061a6425c845f0b4216d4801870a807b3a7c029843f0079014e0c385f52496071437b403d9d3e174c2e685d5006200f42188507037e1e8430d8738807b1e14771908b038a1c12018c5d30b9a17541408097206a1d0c08740258cf21aec0c38e9f0d1a0afc925876b038a14ea010c00f022a009400380831dc2008438c87170cf20e1c38a931502b61ec433e90190d32168455e871b00de0b62010cee1010604543ff90a504fa031c0108fe9007a00c42ab86f90bea081437b80df0c0211845cb8120807b1bfc123828104b1008677087ff018e09f404181150a1a008437386ff048e0a0404b8ca1193e11e423d8c9b189e3ecc8fd8c9d091a3172010c0070db6143408a8ee1214a1ffc06380830e5600c42ab86f90bea1bdc06f813f08c208748f3829d0cee34843b2876325ea3dec3bc860700a6070c0b3892900423ecc1ac8cec80631ffc30280310e1e081c29480970ea100c63ff8461262a49cc3da87052036459a012c00f022a009401e86350dde195408993150dc61ed4018901b22ce1ae201ec115030e00f42ab86ff018a428427b813f0df212dc17b87b50e52406c0ba916701e61bdc1988cdd0062077201ec187022a11ac362803d0dc601a4387833105460afc2fc93590a0100f608a86c5030e00c43ff806880633cec66e40258d761c5c2358678801f0584012800f020600c2007c1ad001e010c01e81a70bfa19b4044802b946638b45214025867a079c007c1ad02ee069c04987ff004a00f428e848b013602140b086af00fa00ac0c3800f0aae1c3c294809706ca24ec644801704f648a4106800b0362075c0f4865b025a049407f400f830e13dc00780df06ca518c382400f8d5a1db43dc800e805718d43c0802b0dde11943104085834e00f401f866f0112021499a877f14022d94573409b835a00c411181a7007a02245428a791c922992044c4fd007e1afc40788110dd63bbc0074085810a022414e809b135a1d84377408992ea1ae49d98a00810b26dc38e93b315cd01a6103870f127614a202ecbbb01464d1a028c43f0c0a1f3c3e484310b025052026c50d02c900f60d4805d02ee00f486e804d02a2053c02884e90482058435782e4807b00f40bb804d09ce017403482f300a20294026822100b901a691486af026622cc0c281d1022e0cec3498dd280bb01440bb804d09d2139c01e81610d5e01a41b18155030a064411b81b1039602141c38147044e07940ce865b0d260c640798177009a138401e805d04c60eea02ec16102ee01340e5821909d21abc0c88edb007a138402e813902ea32243918ee30dd20d140188231012e29948b089de80d3014401e8177009a1384120805d8cfa01a434c806103c501460a5804c801f061c6b8800e809b0584208850700a100f60b086af270e3c248928411007a06c40d7804d045e02ca01ec211030a05dc3578691007a0d341a9805c807b05849c391271e1244940bb86af05c200f40da81311d3e05c40c2821104da086420880890a0e059409c947517a24edc7aa82550532375c12b801b28d60b4c1cb824b1911095e12386ab06921d8c80d88110b66097412b89a709fa1c0a12ec977137245843854257a6aa07d439a4255846e05aa05ac027016a47245d6874e83bb11a40ee42498c42025c31a42438aa61a8403682f48483029400b423b880a0104107823c83db30549138c8a834719bc0f640bb82963b4405d81a28467091411942398ffe091c119c0c70b4d08c674f8246820f04241bb8d6a80d7020c00381a7022a50641c385150a1a091408382310bf60c7c051869d0cf619ac35085a1022a07b44068233163e01ac0214233864227e49c189e0820f0c7c051869d0cf619ac08a8107046608d637384cd0dca178c38c423382b60c8436b852a82b704fc33c853b204e4c52083c115063e028c34e867b0cd61a842d0803f03da085c40688050d4608cc190804325420b0c27d8d1d020e056c0aa8a4684673f6c23084fb09a6312c2f08d2b13bd08c629483210e2d04563118114818f188c06340a98c46443a014c6230051003e054800e81130224007422f8476003a049c093001d05b60b6800e8003000400742238446003a10fc62321c9084e171800e8407) (ReplayFast.packedGroup 6 0xa8433793351f1601944fc402b807e17ec0048031206e066474f802a806300fc2fd82a10cde3e2c93a8fad0f0a176c2f0813f140213f403189ee8043003400a80470062008435c803b0a5211ac37b403b8d72061c00482f10a0e104474f87a126d24edc0148387014614ac7d981cc80430024190836524f20084310818716760f7c03487710a0e1e843ab803a804300241b283210c3e01b40c383df06422cec3b986eb0ee21d340c38ea10aae10fc33b8fd7004214da036c61f00da3a84377406da63218d201dc32124f2427c381403180120bc404e941d000e0e1c0288409001200ec03780310df100ee29482010e6e1a3c22f807e806301bc98c852a802b003400482f1008e00543728031013a507436286ff01461b9c11a909f0eb21e7c83181ef0cfd00c600a86550dfe00c423582310d89005600485fb007e00ec03689e3030e13f400a89de80db01544ef8e2d13c100ee01f8671220a3074190880b1022091c3a68eef044a4d3a006c03b008e01b44f6800d056629bc882880b0eae20343e486e90ce223542fd86051c5a00143a38a7701d2427c89093b708723ecc8bc936f01f2490c1428283079a16a496e406d8076003402382b300da19bc492933512fa00143a389ff08be27dc30289ff28e22044777880b204220343e4887d0bf644849db940108723ecc50d80f90c4e1a2c1e685ab0b520a1469192dc80db00ec2fd8047056619c4882829d1f5a201409c813f1e0a001484585db008e0acc006803b0a06003c882880b0e9a19c489093b71dea10e422685450cb245e482681650b4203949b5857e8077011c159800d0a72177401d8221027242b43b187570bba0a743558589263200143a3800f22424edc2ef8fb30a82113422981f5213e172c32b8eb700da0e34063886280770034023850d0bba14e42c49319000a003c8908ef50a82151432c846f02ca03c4097869c801b011c1598017001a14e42ee86b5053a00ec764864b000900ee0c3815902aa05446788df5090211ec27b8ddd1be200141ff803b028a4482019d3351519003602382b30cde51c44028f05001a283c5468d65215a001409c8ec8801b011c159866f28e2203c375880d0f9217ec00b8187001a44849db850708720ff4044904d00662cfc77a921d02aa05449b78da5191233c44358c111bc614dc08d84af244e0684380400d830e011c1598005001a04445374089a2424edc28381bf08720efc2f585ff01f209ec11e81b704a606ac6ce4083887a020a043c67d06ee199431c85ac80a7014c2cb401d8a0e3a0489093b707fa10441bb81c503364134019921d1d26127c5b5801c810b0ddc197832d0935020e20583c680ff2f8482c407d8a820362037c68f01f602fc1e140658eaa4052031c01502de043a02ec6030da2303c40b405388522cfc0de83f480a31abc30f8d2c809b10145aa403d8be608ac113862e804b0bc4004402188f6072200ec0a11a1d006623d8cb2801f0084281800f034e020c0518a7d0aca153a007c36100320944010801d014a140c012800f05cd009600c825100420074052854d214a0d1a00ec017003300841b08019275e00740a88c131d76226a010c0210a0613142a9402186c200642818021013e03042aa402192aa140c1b0801d257e154a007c04f0a9d00260078115004200940268009009a00f40128021007e003c2fd811500a248f440688111ef61f3c3e48eef00a60a04941877d26de50ec0c3817f14ca22dc10d8a7880a7045402987ff048d014e01f8051247a2014782916700a61ffc4d6843f1335014e028803f247a2014782908b0bc2176c10c9167101a1f3c338917901f2168413d8053030e047418f823d047e376434f867b1eda13f418a8015070a266a029c9ad15522e245f74051822a014c028866f1249014603189e2809b00f40128021001e0454026805100ba278c11880638062277a02ed037007e17ec0cc80538ffe00ae01f8975005625c2028c00f0042009401e804d007e48f44028f05101a1f242fd8051206e04549b7862b0462176c845405180a2168433881150bf60a0431282311f7a04e43ff805308220c248888507208a0592029c115050208c42fd86711f7a00fc91e88111dde202c3a6805d014602bc233805280bb00fc34c865900a614643508db1063e05bc1ce4053827209ec27684f32652069415e83971bd2057c21d40518efa00fc91e88051e0a20343e481150bf608c484585db206e189a026c00f007a0094010803f009a028c02880430cf61a642d085b50b06014c81b917880a727444ea89d3017a2762028c065206e04544028f0500a220343e485fb26de189c2d08699046219647bc8e9f02720b3a028c5db0c0a288c84589d0809b003c08a875a8057061c27e8014801300fc2fd802b030e13f400a8a23001228c200ac5fb002900f60738020804b003c01081150d5e020c7708217004a506401e867d059a1a6434e88570cd20c7c10a804d04fe1eac06080e118ed013601f817d073a1dbc374806503f2010a01ec00f022a008401280071dc2020c01f86af00d600f40be839d0ede1ba40d1403d8a1a09fc01e83871e96085c0268155094e02b49c7847b0b65013663b893d1a5900f6629905d02c9009610b8ee10106001c08a86af0ffe429411c827d0a1a009401e86db00a2014c8fd807f0099014e63b938f0b66)))) (q (q (ReplayFast.packedGroup 6 0x1bca016d28d21161bbc2ab85d500b500ae112802d047900760018009000e003400a827b002616843018fd910361f240159403087244843e485a1280610e411286a3003900c6372928d0a5100762d0823d0a1a069421483b50af215cc00e402b8006002400a827b044a17e411e850d005a0074015857903f500b6107912128024edc2bc804c8057000c004801504f6089411e86cf003a149433d85790852109c9fe893d01022d2200ac5a10c063f6440f8eef102e3b8c40d87c90d9e120c316839f0baa10e40be81872242005428685250aa9005635c908b0ca9004e00680070012000c00a8281286e3e7400940158e0a091c1bf87028027000c367838d0b42120c31685f90872448400a801d21b619ec2e181bb0be217a40408525097600b2006c0070b42002400186031fb2206c7bd87c9001a006c14092cb0baa40d406f400d8012001c00680030c0602947ec881b0f920d8c36785a10a1a234c8408525041609ec145862d00ae10e421482290aa1003600180a506c61b3c3c08015030e0e3420e801f2101001e178800900061b3c0068363014a001c00d822500261e0400a8187083a08fc00fc25f21ba24cc2c68aae8027000c004800d05e2001c00d91010e5a029400f852b0a52004c28b401f80120034178800700364404001872d014a0d9437386c5074a004e23186031fb2207c77788192042206c3e783630d9e143484080df0a4a205413d85910816020c3a983cd22d60ecc2eb8012803701c438240078012029400180070dca14ac294909901bd001e14086031fb2207c77788192042206c3e487cf1ef60d9436386e70d8a1a1c23185d7000e037a00ac0030d9e147c741400d8012000c30186cf0d4e0054006824505020e3400d8f7b267650dc40c8817103e40847718eef0e8250ec1cd86c70dce060c18f83270d0e1a6c335867b062a48cc7b684cd038603cc8fd845f1a1a156412790550926037404682b90e0207b200dc76510361d047d186e6801b000c004801500361cb4006812880370bc4880875d06fe091a006c003001200543968f9b102e0034396867f181e1792006c003001200543968f9b102e180c00686e7251a3b94100813917c211747bc400d80061cb40048015001a006a00ec501251a133200dc0030e5a3e6c40f8eef1032408480c87cf0c061b3c292805d0d8a1bfc00d84630b22102c0418753079a45ac33d90c90766348c009c0b5187500367cd88192042205c3e491210872004c60784cd0dfe19ec00686988037133483b86fe802b180c372852b1f46052440c8817103e3dec80c90211dc63bbc97e87052202145c00a84df20ee1bda00ac5170a5619ec34c86f7001b12dc1b94009802a0024006800906620ddc1518dfd0411005600483770cfa000c367801b071a00741988d6b0d362eec958822506ee0cbc084823f002a012c290919f152d007600186cf06ee03ac004801b071a08941518331062e08fa00dc2a306ee19f48619325028632fc239906f00e6055c091400d86ee0cb400b8099177201d402c8141043e030c0674009801a17e42ac80090b4221b40019437102e3ed440d83770cfa180c36786a7021a006c00e801f05aa118437f840b189611ac3ed84f50caa086406892e7055608fc06180f500a5008696886fe803f00740019437102e3ed400f93150cf1007e00e8003286e205c1508eca803b006c00186cf021a002400685a30bf215642d0943710321d5c40d867d0e2e1b1436186890d360c7c2ab82fb0856070c9f8870e8037000c367810d07160072006c0090b4221b40019437102e1b3c021810d071613341508ecb003a1402004c003286e206c3e4800904f60a0400681c506ee4204271400d800650dc40d87c900120034140827b102e3b8c1bb86cf0bf2500c21c9121021a08fc8408219048e1c3c09f8662801b09ec1bb90810329002600186030d9e120c31685d50bf210e40e29121021a13340218501027e3c0a003c40b206a08b42ea821b0905001629492d10ded000e001800905e204540028007070e3d2c02a802100190016001800d00360d8c0028d6b05ce002417881150096014400f4005801a000c08a801b06c600241788005003f0e1c00f40058d5e187c002908080370b5c0064005a1ba021a001c00301ce0032001c02b0036001421c800d06ee1434001912101a100ae00d800508720034001802b006e4484018402b8cae006c286818d031e001421c800d0cfa0e2c19f85df06ee24345c984290372040200dc6b5000a10fc2c44005801a00ac35a8187000a00ec00d84c1008a37b46ea8b732336096c2518dfb220210648358782808b408c1bb832e803700ac002803b0d6a061c2f38675050202a400d403b82160032002c02b0d6a003401d9325064a001409c84f726ea3f5a01dc02b0d6a061c1c58e7922223752015c00d005600ec001838b1cf2131422684530add00ee006802b006f1d1c33e8003010a042404080ed01c500ae006802b0062103405340318a1a00340018377020e0cb4068804f0a4a0112015c00d00be00ac9b490bf202214945d9402b9abe35e418d838a80431abc33e805106ee021c01b908125c601e486e82dd0a1a05a200ac37708b100360068009008e005401085fb007e00ac338910517d60c8493a880b0ede08643a6839b269a3402015c00905e200aca0e805500d6) (q (ReplayFast.packedGroup 5 0x4e0e782a10c2208747e28769103620647bd87570021003e001800d801e0004002800d0d6a00cc577400d802619bc006834114f200bc1098a4280270014377864f0caa00545d18291027e1adc35d86b927ea036c1b18cf6801f003c00986ef0002195400a86b70c6a4c540899057012a1aea00ac655027e118434283b30c69004e0098001001b00341a08e6514f1004e3378001068229e40178a43006a0ddc01e80f7065e0cb40b68ae9038e0102007c0050d6a2bbc99a8001151900363c08a01251a278a004c96123d20fb2003c003026e0024201800680130024001869703ee108a004c003026e0ffc003c1a7099d0016001802503ce00060018001008d000e0018005007e2fd43378005800600240038005001a1b3c1c580a522424edc1fe80150822141c00780c906120754014833b10c5003ea1b88190eae1d1c007936900263ecc2a080d90a5500562088507286e205c77186cf0a761c641f08139228a13bc6468ec926d201f438a4013a13e31cc37340058006001c00486cf000a1c5c2948c73021a1b12002c00d0006001ca1b881f1dde205c7718fb510321d5c004800522ce1bfc38c8689064241cc5b08014800b50dc40b8fb50dca04fc0024007803a004c00686c5001214a41b28017001a004c00e86c5001214a41b28003000e50dc40f8eef10361f3c40b8ee307c2422c2f085570042006c26285d504321a8c1ce839f063e09ec01c86a10cf6168428080cd21cd0086009801d001a1b1400180090a520d940039437103e3bbc40b8ee30dde00b400b81870b4201ec244839c803b000c0039437103e3bbc40e8727102e3b8c006848b05e200240528747002e01ec00e8187073a0e7c18f82850506451409c815502a205d49578df1097a034a00ec7470caa1ae41f081392289004e00186031fb2205c7da800d0012004c946931501bd004e004800d0006180c7ec881708c2004c2868527103e3bbc40e87271f6a206c3e7800709160bc436486c70dca1bfc0108677081604ec09e84c50036005418f8329064e007481984310866091c1e280911d6e19fc1e5853107920a7a00ec439088610f421488ad07721e9c0478179085a30e200dc4c502721434001860302fa05bc0b28433086e315421c83c521b6417c9f3895d081e17b406a802307aa09340338061111612940a0819e8027000c00680130a1611ac09f86fe802b0e7459583a106c618c400d40138012000c3c0928d0ca900360048046800f002402380030c063f6440f8eef102e3b8c40d87cf00121b3c00385a1001a004c00a827b050a0a0c00e802b0062147c1d58c49004e022c5d6802d0d921b9c36286ff0106) (ReplayFast.packedGroup 4 0x26002800302f6001c1c484d50002100c0f983952336002408f838d099e04ac18b40118006001c7578203030e37e45b1893319b22dba007c00500020d1a006c6f5000f000c00381970019001e00280190026004400780030036001c05d867e800f0014587803f04e617f45818015000d006e0078003029a4edc0df8b3f03650066008803f0032091c00d82d712e9006e0028e65137d0066001801313720534709800e8027001400780030026006405d8246803300140098011137e035c4db86850c12000c20b81db12e9004e002800f000602ec0078013228a00141c68011007e04e476d8021012e32a40028011001e00fc09c838d1db6008404b801b003a0554005801918a100860028ab90cba299200ec005196a025c55c82f914c9006e0ac84e11cb5004e0028011007e003c29180130036032c1c683771cb5006e00285230022003c03b838d016e29945518bc913e1004e00285230b0a003c0018ad51572025c1e6801301760e32009ce7323ae32da003c1730cf6062419580070d350046007801100ee1952008c0050d6a1884308800f0006087400d86bb05423f2c3b480131036206435b8f7b0eae06040e180108037001419e86b50006006c3c086b91e2e15a432786850d6e06cc0c083d303be06ac8a2401b9776084a00ac2990d99))) (q (ReplayFast.packedGroup 3 0x400681530012226c006800102be05740a98e83114a24bc50a40098002001c37a80032452057c2c6812703fe08fa000c00302f6001c00084d50712100c134800901fa2552004c00302f6001c00084d50712100c13480090016255424e8119171d0006000800f1166157c5b58880801f00240018007022e012409a81e280030024001817b000e00042af8ebb022e32ec0244001801e00240018001116607c42124001800248a400480030022058c252818b1d06004c32d867d06320704135823c80272dbc784869c80230014001838d111a48cc0b8869a80130014007801100120004061858d21ba2dbc919801f0719) (q (ReplayFast.packedGroup 2 0x13a400280a5002e06440058151001a190c00940058012005400084e1001e119c358800500223a0200ac009000245140074013801a3a02004c009000100461bb84f50006199400880ef01da02e426481d9128e07a2008c37702d605a40e88074800b001421a400f800a148a006c0050719002600285208003) (ReplayFast.packedGroup 0 0x181a70006000400486b1000e003c00a84e10296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34361 : (runProg 6 (evenMask 217) (s34361,get4 s34361 0) p34361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h96 h102 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34361 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z5390,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z6784 u31 31) u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4314,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z5564,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2154 42),Z6940,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2979 121),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z535,Z4616,Z535,Z535⟩,⟨Z1368,Z5837,Z1368,Z1368⟩,⟨Z2377,Z7126,Z2377,Z2377⟩,Z3375⟩,⟨⟨(R u15 Z765 15),Z5216,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1592,(R (R Z6398 u64 64) u128 128),Z1592,Z1592⟩,⟨Z2610,Z7299,Z2610,Z2610⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z5417,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R (R Z6828 u64 64) u70 70) u128 128),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z2857 u103 103),(R Z7598 u31 31),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z330 u103 103),Z4362,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1248 57),Z5586,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6978,Z2222,Z2222⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7837 u47 47),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4650,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1395 32),Z5864,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7172 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3441⟩,⟨⟨(R u65 Z851 65),(R Z5264 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z6530 u64 64) u128 128),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2666,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4228,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u118 118),Z5479,(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R u86 (R Z1127 u70 70) 86) u118 118)⟩,⟨Z2039,(R (R (R Z6873 u64 64) u70 70) u128 128),Z2039,Z2039⟩,⟨(R u57 Z2916 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4402,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R Z5743 u103 103),Z1300,Z1300⟩,⟨(R Z2267 u60 60),(R Z7019 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3183⟩,⟨⟨(R Z624 u14 14),Z4686,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1469 u31 31),(R (R Z6100 u64 64) u128 128),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2485,(R Z7199 u47 47),Z2485,Z2485⟩,Z3540⟩,⟨⟨Z914,Z5299,Z914,Z914⟩,⟨(R u102 Z1750 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2703 124),Z7442,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4278,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z5508,Z1161,Z1161⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6910,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2941 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4532 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,Z5812,Z1330,Z1330⟩,⟨Z2325,Z7053,Z2325,Z2325⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u78 Z697 78),Z4717,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1499,Z6234,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7267,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨Z961,Z5332,Z961,Z961⟩,⟨(R u4 Z1822 4),(R Z6723 u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z7471 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5398,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z6788 u70 70),Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z4338,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u86 Z1209 86),Z5568,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u42 Z2161 42),(R (R Z6945 u64 64) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z3012 57),Z7801,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4626,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1373,Z5842,Z1373,Z1373⟩,⟨(R u78 Z2384 78),(R (R Z7136 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3382⟩,⟨⟨(R u32 Z777 32),Z5226,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1601 u96 96),(R Z6414 u31 31),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2623,(R (R Z7331 u64 64) u128 128),Z2623,Z2623⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3967,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5426,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z6840 u70 70),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R Z2881 u64 64),(R (R Z7622 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4367,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5725 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6992 u31 31),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7845 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4657,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),(R Z5975 u70 70),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2465,(R Z7179 u31 31),Z2465,Z2465⟩,Z3467⟩,⟨⟨Z879,Z5281,Z879,Z879⟩,⟨(R u65 Z1692 65),Z6544,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z7412,Z2672,Z2672⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4234,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,Z5486,Z1132,Z1132⟩,⟨Z2055,(R (R (R (R Z6882 u47 47) u64 64) u70 70) u128 128),Z2055,Z2055⟩,⟨(R u57 Z2921 57),Z7710,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z384 u70 70),Z4408,(R Z384 u70 70),(R Z384 u70 70)⟩,⟨Z1311,(R Z5752 u103 103),Z1311,Z1311⟩,⟨(R u124 Z2278 124),Z7027,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u78 Z634 78),Z4692,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1473 u31 31),Z6139,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2493,Z7220,Z2493,Z2493⟩,Z3550⟩,⟨⟨Z926,Z5305,Z926,Z926⟩,⟨Z1771,(R (R Z6686 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u124 Z2710 124),(R Z7450 u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4286,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R Z5537 u103 103),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6920,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7762 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4540 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1337,Z5818,Z1337,Z1337⟩,⟨Z2336,Z7074,Z2336,Z2336⟩,Z3331⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4730,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨Z1507,(R (R Z6292 u64 64) u128 128),Z1507,Z1507⟩,⟨Z2576,Z7278,Z2576,Z2576⟩,Z3596⟩,⟨⟨Z968,Z5336,Z968,Z968⟩,⟨(R u4 Z1831 4),(R Z6733 u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z7476 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5404,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z6792 u64 64) u70 70) u128 128),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2821 53),Z7544,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4346,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1218,Z5573,Z1218,Z1218⟩,⟨(R Z2210 u47 47),(R Z6962 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3092 124),(R (R Z7817 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4634,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1381,Z5848,Z1381,Z1381⟩,⟨(R u102 (R u78 Z2394 78) 102),Z7150,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3415⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5230,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1617 32),(R (R Z6446 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2639,(R (R Z7352 u64 64) u128 128),Z2639,Z2639⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4198,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5456 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),(R (R (R Z6847 u64 64) u70 70) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2895,(R (R Z7651 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z345 4),Z4388,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5732 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),(R Z7003 u31 31),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7851 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4668,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1424 124),(R Z6022 u70 70),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3493⟩,⟨⟨(R Z890 u22 22),Z5288,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1703 65),(R (R Z6568 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u60 60),Z7421,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4248,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1151 u31 31),Z5492,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u102 Z2070 102),(R Z6892 u31 31),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2928 57),Z7728,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5798,Z1317,Z1317⟩,⟨Z2295,(R (R Z7033 u64 64) u128 128),Z2295,Z2295⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z681 78),Z4696,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1479,(R (R Z6166 u64 64) u128 128),Z1479,Z1479⟩,⟨Z2502,(R (R Z7237 u64 64) u128 128),Z2502,Z2502⟩,Z3569⟩,⟨⟨Z938,(R Z5316 u103 103),Z938,Z938⟩,⟨Z1799,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1799,Z1799⟩,⟨(R u53 Z2723 53),(R Z7457 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4294,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,Z5554,Z1175,Z1175⟩,⟨(R Z2131 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4590,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1341,Z5824,Z1341,Z1341⟩,⟨Z2346,(R (R Z7081 u64 64) u128 128),Z2346,Z2346⟩,Z3351⟩,⟨⟨(R u15 Z710 15),(R Z5197 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z6346 u64 64) u128 128),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2582,(R Z7284 u47 47),Z2582,Z2582⟩,Z3616⟩,⟨⟨(R u4 Z976 4),(R Z5366 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z6747 u64 64) u70 70) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R u102 Z1951 102),(R Z6804 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2836 117),(R Z7579 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z304,Z4353,Z304,Z304⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨Z2216,Z6972,Z2216,Z2216⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7829 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4645,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1391 u123 123),Z5856,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2439,(R (R Z7166 u64 64) u128 128),Z2439,Z2439⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R Z5259 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z6490 u64 64) u128 128),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2661 u123 123),(R (R Z7382 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1107 86),(R Z5460 u103 103),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2030,(R Z6864 u70 70),Z2030,Z2030⟩,⟨(R Z2908 u118 118),(R (R Z7677 u64 64) u128 128),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R u4 Z352 4),Z4394,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1290,(R Z5737 u103 103),Z1290,Z1290⟩,⟨(R u42 Z2243 42),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3178⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R u124 Z1436 124),Z6042,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2480 u64 64),Z7191,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3505⟩,⟨⟨(R u86 Z901 86),Z5293,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u42 Z1726 42),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2698,Z7436,Z2698,Z2698⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4256,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,Z5499,Z1156,Z1156⟩,⟨Z2076,Z6902,Z2076,Z2076⟩,⟨(R u121 Z2933 121),(R Z7737 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4520 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,Z5805,Z1325,Z1325⟩,⟨Z2320,Z7038,Z2320,Z2320⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u78 Z688 78),Z4706,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1495,(R Z6198 u31 31),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7258 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3578⟩,⟨⟨Z952,Z5322,Z952,Z952⟩,⟨Z1815,(R Z6716 u70 70),Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z7463,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4308,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,Z5559,Z1181,Z1181⟩,⟨(R u42 Z2147 42),Z6935,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z505 15),Z4598,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1362 u31 31),Z5830,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2351,Z7093,Z2351,Z2351⟩,Z3357⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5204,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u86 Z1544 86),Z6358,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2602,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2602,Z2602⟩,Z3633⟩,⟨⟨(R u4 Z984 4),Z5382,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z6763 u64 64) u70 70) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),Z5393,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z6785 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z225 u70 70),Z4316,(R Z225 u70 70),(R Z225 u70 70)⟩,⟨(R u32 Z1200 32),Z5565,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2156 42),Z6941,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4620,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1369,Z5838,Z1369,Z1369⟩,⟨(R u78 Z2378 78),(R (R Z7127 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3376⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5218,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1594,(R (R Z6400 u64 64) u128 128),Z1594,Z1594⟩,⟨(R Z2611 u118 118),Z7302,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3914,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R Z5420 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6831 u70 70),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2859,(R Z7599 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4364,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R Z5718 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z6979 u47 47),Z2224,Z2224⟩,⟨Z3105,(R (R Z7839 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z569,Z4652,Z569,Z569⟩,⟨Z1396,Z5865,Z1396,Z1396⟩,⟨(R (R Z2452 u79 79) u103 103),Z7176,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3462⟩,⟨⟨Z859,(R Z5266 u103 103),Z859,Z859⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z6532 u64 64) u128 128),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,(R (R Z7397 u64 64) u128 128),Z2667,Z2667⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4230,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u118 118),Z5481,(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R u86 (R Z1128 u70 70) 86) u118 118)⟩,⟨Z2040,(R Z6876 u70 70),Z2040,Z2040⟩,⟨(R u57 Z2917 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4404,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5745 u103 103),Z1302,Z1302⟩,⟨Z2273,(R (R Z7021 u64 64) u128 128),Z2273,Z2273⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 Z631 78),Z4688,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1470 u31 31),Z6114,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2487,Z7200,Z2487,Z2487⟩,Z3542⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1762 u106 106),(R (R Z6652 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2706 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4282,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R Z5534 u103 103),Z1162,Z1162⟩,⟨(R u57 Z2095 57),Z6913,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,(R Z4536 u103 103),Z436,Z436⟩,⟨Z1331,Z5813,Z1331,Z1331⟩,⟨Z2330,(R (R Z7067 u64 64) u128 128),Z2330,Z2330⟩,(R Z3263 u123 123)⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4718,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1500,Z6262,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨Z964,Z5333,Z964,Z964⟩,⟨(R u4 Z1825 4),(R Z6725 u70 70),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z5399,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z6789 u70 70),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z4340,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u86 Z1211 86),Z5570,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,(R Z6950 u31 31),Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R (R Z7802 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4628,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1375,Z5843,Z1375,Z1375⟩,⟨(R u102 Z2388 102),(R Z7141 u31 31),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3384⟩,⟨⟨(R u32 Z778 32),Z5227,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6416 u31 31),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2633,Z7333,Z2633,Z2633⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5427,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1981,(R Z6843 u70 70),Z1981,Z1981⟩,⟨(R Z2883 u64 64),(R (R Z7626 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4368,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),(R Z5728 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,(R Z6998 u47 47),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4659,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u60 60),(R Z5998 u70 70),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2467,Z7180,Z2467,Z2467⟩,Z3488⟩,⟨⟨(R Z885 u22 22),Z5283,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1694 65),Z6550,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z7415,Z2673,Z2673⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4236,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5487,Z1135,Z1135⟩,⟨(R Z2056 u38 38),Z6886,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2922 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4413,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5792,Z1313,Z1313⟩,⟨(R u124 Z2285 124),(R Z7028 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u78 Z635 78),Z4693,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1474,Z6154,Z1474,Z1474⟩,⟨Z2495,(R (R Z7226 u64 64) u128 128),Z2495,Z2495⟩,Z3563⟩,⟨⟨Z930,Z5308,Z930,Z930⟩,⟨Z1777,(R (R Z6688 u64 64) u128 128),Z1777,Z1777⟩,⟨Z2715,(R (R Z7452 u64 64) u128 128),Z2715,Z2715⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4290,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1166,(R Z5538 u103 103),Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z6923 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R (R Z7765 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),(R Z4546 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,Z5819,Z1338,Z1338⟩,⟨Z2342,Z7077,Z2342,Z2342⟩,Z3337⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4732,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R u32 Z1513 32),Z6318,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2579,Z7279,Z2579,Z2579⟩,Z3613⟩,⟨⟨Z969,Z5338,Z969,Z969⟩,⟨(R u4 Z1833 4),(R Z6734 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7477,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5406,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6793 u70 70),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2822 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4349,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u86 Z1221 86),Z5575,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2212 u47 47),Z6964,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3093 124),(R (R Z7822 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4636,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,Z5849,Z1384,Z1384⟩,⟨Z2428,(R (R Z7151 u64 64) u128 128),Z2428,Z2428⟩,Z3417⟩,⟨⟨Z811,Z5231,Z811,Z811⟩,⟨(R u32 Z1618 32),(R (R Z6448 u64 64) u128 128),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2646,(R (R Z7361 u64 64) u128 128),Z2646,Z2646⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4200,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5457 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),(R (R Z6852 u31 31) u70 70),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2904,(R (R (R Z7659 u31 31) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4390,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5733 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u123 123),(R Z7004 u31 31),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4669,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1429 124),(R (R (R Z6026 u64 64) u70 70) u128 128),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7188,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3495⟩,⟨⟨Z894,Z5290,Z894,Z894⟩,⟨Z1706,(R (R Z6592 u31 31) u47 47),Z1706,Z1706⟩,⟨Z2693,(R (R Z7422 u64 64) u128 128),Z2693,Z2693⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4250,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1153 u31 31),Z5495,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u102 Z2071 102),Z6893,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2929 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,Z5800,Z1319,Z1319⟩,⟨(R Z2316 u47 47),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u78 Z682 78),Z4701,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1484,(R (R Z6168 u64 64) u128 128),Z1484,Z1484⟩,⟨(R Z2503 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3570⟩,⟨⟨Z940,Z5318,Z940,Z940⟩,⟨Z1805,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R (R Z7458 u31 31) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4296,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,Z5555,Z1177,Z1177⟩,⟨(R u42 Z2141 42),Z6932,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7779 u31 31) u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨Z1344,Z5826,Z1344,Z1344⟩,⟨Z2347,Z7082,Z2347,Z2347⟩,Z3352⟩,⟨⟨(R u15 Z716 15),Z5200,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u86 Z1535 86),(R (R Z6348 u64 64) u128 128),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2583,(R (R Z7286 u64 64) u128 128),Z2583,Z2583⟩,Z3618⟩,⟨⟨(R u4 Z978 4),(R Z5369 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z6753 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7483 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),Z5411,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1952 102),(R (R (R Z6805 u64 64) u70 70) u128 128),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2843 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,Z4354,Z310,Z310⟩,⟨(R u57 Z1239 57),Z5580,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6974,Z2217,Z2217⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4646,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1392 u123 123),Z5858,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2448 u103 103),Z7168,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R Z5260 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z6492 u64 64) u128 128),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2662,(R (R Z7387 u64 64) u128 128),Z2662,Z2662⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4222,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5462 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2035,(R (R Z6866 u47 47) u70 70),Z2035,Z2035⟩,⟨(R (R Z2909 u118 118) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4396,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1293,(R Z5739 u103 103),Z1293,Z1293⟩,⟨(R u42 Z2246 42),Z7011,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z612 15),Z4673,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1441 u96 96),Z6043,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2481,(R Z7193 u31 31),Z2481,Z2481⟩,Z3536⟩,⟨⟨(R u86 Z903 86),Z5294,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1735 u38 38),Z6614,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2699,Z7439,Z2699,Z2699⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4258,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,Z5501,Z1157,Z1157⟩,⟨(R Z2081 u103 103),Z6904,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2934 121),(R (R Z7738 u31 31) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4524 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5806,Z1326,Z1326⟩,⟨(R Z2321 u47 47),Z7042,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3257⟩,⟨⟨(R u78 Z690 78),Z4708,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1496,Z6206,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7261 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3579⟩,⟨⟨Z954,Z5323,Z954,Z954⟩,⟨(R Z1816 u103 103),(R Z6717 u70 70),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),Z7466,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4310,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨(R u42 Z2149 42),(R Z6937 u31 31),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7788 u31 31) u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z512 15),Z4604,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1363 u31 31),Z5831,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2354 42),(R (R Z7094 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3359⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5206,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u78 Z1545 78),Z6362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2606,(R (R Z7292 u64 64) u128 128),Z2606,Z2606⟩,Z3635⟩,⟨⟨(R u4 Z986 4),Z5386,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6779 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5395,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z6786 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7514,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4328 u103 103),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),Z5566,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2157 42),Z6942,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z3010 57),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4622,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1370,Z5839,Z1370,Z1370⟩,⟨(R u102 Z2382 102),Z7129,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3378⟩,⟨⟨(R u15 Z767 15),Z5220,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1597,Z6410,Z1597,Z1597⟩,⟨Z2613,(R Z7304 u47 47),Z2613,Z2613⟩,Z3682⟩⟩,⟨⟨⟨Z35,Z3954,Z35,Z35⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5423,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6837 u70 70),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2878,(R (R (R Z7604 u31 31) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4365,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5721 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R (R Z6981 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4653,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1399 32),Z5868,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7177,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3464⟩,⟨⟨Z864,Z5277,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z6534 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z7408 u47 47),Z2669,Z2669⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4232,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨(R Z2052 u38 38),(R (R (R Z6877 u64 64) u70 70) u128 128),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2918 57),(R Z7703 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4406,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z5748 u103 103),Z1305,Z1305⟩,⟨(R u124 Z2274 124),Z7022,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u78 Z632 78),Z4690,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1471 u31 31),Z6126,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2489,(R (R Z7201 u64 64) u128 128),Z2489,Z2489⟩,Z3543⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨Z1765,(R (R Z6670 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u124 Z2707 124),(R Z7444 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4284,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z5535 u103 103),Z1163,Z1163⟩,⟨(R u57 Z2102 57),(R Z6914 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),(R Z7756 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R Z4537 u103 103),Z440,Z440⟩,⟨Z1335,Z5816,Z1335,Z1335⟩,⟨Z2332,Z7069,Z2332,Z2332⟩,Z3317⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4719,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R u32 Z1501 32),Z6286,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2560,(R Z7275 u47 47),Z2560,Z2560⟩,Z3594⟩,⟨⟨Z966,Z5334,Z966,Z966⟩,⟨(R u4 Z1827 4),(R (R Z6728 u47 47) u70 70),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z7474,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z5401,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R (R Z6790 u47 47) u70 70),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z7537 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,Z4342,Z281,Z281⟩,⟨(R u86 Z1212 86),Z5571,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,Z6951,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R (R Z7811 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,Z4629,Z546,Z546⟩,⟨Z1378,Z5845,Z1378,Z1378⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z7143 u31 31),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3412⟩,⟨⟨(R u78 Z797 78),Z5228,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6422,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2634,(R (R Z7342 u64 64) u128 128),Z2634,Z2634⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4192,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5429,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,(R Z6844 u70 70),Z1984,Z1984⟩,⟨(R Z2884 u64 64),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4378 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1276 121),(R Z5730 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u123 123),(R (R Z7000 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7848 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4665,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1422,(R Z5999 u70 70),Z1422,Z1422⟩,⟨Z2469,Z7182,Z2469,Z2469⟩,Z3489⟩,⟨⟨(R Z887 u22 22),Z5285,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1698 65),Z6564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,Z7418,Z2678,Z2678⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4240,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1141,Z5488,Z1141,Z1141⟩,⟨(R u102 Z2067 102),Z6887,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2926 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,⟨(R u124 Z2287 124),(R (R Z7030 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z651 u79 79),Z4694,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1475,Z6162,Z1475,Z1475⟩,⟨Z2498,Z7228,Z2498,Z2498⟩,Z3566⟩,⟨⟨Z932,Z5309,Z932,Z932⟩,⟨Z1782,(R (R Z6698 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z7454 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4291,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z5540 u103 103),Z1169,Z1169⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4548 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,Z5821,Z1339,Z1339⟩,⟨Z2344,(R Z7079 u47 47),Z2344,Z2344⟩,Z3339⟩,⟨⟨(R u15 Z706 15),Z5193,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u86 Z1531 86),Z6334,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2580,(R Z7280 u47 47),Z2580,Z2580⟩,Z3614⟩,⟨⟨Z970,Z5339,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z6740 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R (R Z6797 u31 31) u70 70),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),Z7559,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z297,Z4350,Z297,Z297⟩,⟨(R u86 Z1224 86),Z5576,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2214 u47 47),(R Z6968 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7826 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1389 u123 123),Z5852,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2430,(R (R Z7157 u64 64) u128 128),Z2430,Z2430⟩,Z3418⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1620 32),Z6450,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2649,(R (R Z7367 u31 31) u47 47),Z2649,Z2649⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R Z4210 u103 103),Z88,Z88⟩,⟨(R u86 Z1103 86),(R Z5458 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2002 u47 47),(R (R (R (R Z6855 u31 31) u64 64) u70 70) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2906 u118 118) u128 128),(R (R Z7666 u64 64) u128 128),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4392,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1282,(R Z5734 u103 103),Z1282,Z1282⟩,⟨(R Z2241 u123 123),(R Z7005 u31 31),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3158⟩,⟨⟨(R u68 Z590 68),Z4670,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1430 124),(R (R (R Z6028 u64 64) u70 70) u128 128),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7189,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u86 Z895 86),Z5291,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1712,(R Z6594 u31 31),Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R Z7431 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4252,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1154 u31 31),Z5497,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u102 Z2072 102),Z6899,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2931 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4419,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,Z5801,Z1320,Z1320⟩,⟨(R Z2318 u47 47),(R (R Z7036 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z684 78),Z4702,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1485,Z6174,Z1485,Z1485⟩,⟨(R Z2504 u128 128),(R Z7254 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3574⟩,⟨⟨Z941,Z5320,Z941,Z941⟩,⟨(R Z1813 u103 103),(R (R Z6710 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4300,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,Z5557,Z1178,Z1178⟩,⟨(R u42 Z2143 42),Z6933,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2955 57),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4594,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1349,Z5827,Z1349,Z1349⟩,⟨Z2348,Z7084,Z2348,Z2348⟩,Z3353⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z5201,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u78 Z1536 78),Z6350,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2585,(R (R Z7289 u64 64) u128 128),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u4 Z980 4),(R Z5371 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z6758 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5413,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1955 102),(R (R (R Z6817 u64 64) u70 70) u128 128),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2845 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4355,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),Z5582,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6975,Z2219,Z2219⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7832 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4647,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1393 u123 123),Z5859,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7169 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3427⟩,⟨⟨(R u65 Z845 65),(R Z5261 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6494,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R Z2663 u123 123),(R (R Z7391 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4224,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),Z5475,(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨Z2036,(R (R (R Z6868 u64 64) u70 70) u128 128),Z2036,Z2036⟩,⟨(R (R Z2911 u118 118) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4398,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,(R Z5741 u103 103),Z1296,Z1296⟩,⟨(R u42 Z2253 42),(R (R Z7015 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z614 15),Z4674,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨Z2482,Z7194,Z2482,Z2482⟩,Z3538⟩,⟨⟨Z905,Z5296,Z905,Z905⟩,⟨Z1741,(R (R Z6626 u64 64) u128 128),Z1741,Z1741⟩,⟨(R u124 Z2700 124),Z7440,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4260,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,Z5504,Z1158,Z1158⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R (R (R Z7740 u31 31) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4528 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5807,Z1328,Z1328⟩,⟨Z2322,Z7048,Z2322,Z2322⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u78 Z691 78),Z4714,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1497,(R (R Z6230 u64 64) u128 128),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩,⟨⟨Z956,Z5325,Z956,Z956⟩,⟨(R Z1817 u103 103),(R Z6719 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4311,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1187 32),Z5561,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u42 Z2151 42),Z6938,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z517,Z4608,Z517,Z517⟩,⟨(R Z1364 u31 31),Z5833,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2360 42),(R (R Z7117 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3372⟩,⟨⟨Z758,Z5207,Z758,Z758⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6386,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2607 u118 118),Z7295,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3641⟩,⟨⟨(R u4 Z987 4),Z5388,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z6780 u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z7490,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5396,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z6787 u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7520,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4336,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1205 u22 22),Z5567,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2159 42),(R Z6943 u47 47),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z3011 57),Z7797,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z543,Z4624,Z543,Z543⟩,⟨Z1372,Z5841,Z1372,Z1372⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7135,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3380⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5224 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6412,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2622,(R (R Z7306 u64 64) u128 128),Z2622,Z2622⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3966,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5425,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R (R Z6838 u64 64) u70 70) u128 128),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2880 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,Z4366,Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5723 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R (R Z6991 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7842 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4656,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1405 32),Z5871,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2454,Z7178,Z2454,Z2454⟩,Z3465⟩,⟨⟨Z873,Z5278,Z873,Z873⟩,⟨(R u65 Z1689 65),Z6538,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R (R Z7410 u64 64) u128 128),Z2670,Z2670⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4233,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,Z5484,Z1130,Z1130⟩,⟨(R Z2053 u38 38),(R (R (R Z6880 u64 64) u70 70) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2920 57),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4407,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R Z5749 u103 103),Z1310,Z1310⟩,⟨(R u124 Z2276 124),(R (R Z7026 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u78 Z633 78),Z4691,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z6130,Z1472,Z1472⟩,⟨Z2491,(R Z7218 u31 31),Z2491,Z2491⟩,Z3546⟩,⟨⟨Z924,Z5303,Z924,Z924⟩,⟨Z1770,(R (R Z6672 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u124 Z2709 124),Z7445,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4285,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,(R Z5536 u103 103),Z1164,Z1164⟩,⟨(R u121 Z2121 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4538 u103 103),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1336,Z5817,Z1336,Z1336⟩,⟨Z2334,Z7071,Z2334,Z2334⟩,Z3321⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4720,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R u32 Z1504 32),(R (R Z6290 u64 64) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2573,(R (R Z7277 u64 64) u128 128),Z2573,Z2573⟩,Z3595⟩,⟨⟨Z967,Z5335,Z967,Z967⟩,⟨(R u4 Z1828 4),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7475,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z5402,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6791 u70 70),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2820 53),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4344,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1215,Z5572,Z1215,Z1215⟩,⟨Z2209,(R (R Z6958 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u57 Z3015 57),(R (R Z7814 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4632,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1379,Z5846,Z1379,Z1379⟩,⟨(R u78 Z2390 78),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3413⟩,⟨⟨(R u78 Z799 78),Z5229,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6442,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2635,Z7343,Z2635,Z2635⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4196,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5430,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R (R Z6845 u47 47) u70 70),Z1990,Z1990⟩,⟨(R Z2885 u64 64),(R (R Z7642 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4380 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),(R Z5731 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u123 123),(R Z7002 u31 31),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4666,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,(R Z6014 u70 70),Z1423,Z1423⟩,⟨Z2472,(R Z7185 u47 47),Z2472,Z2472⟩,Z3491⟩,⟨⟨Z888,Z5287,Z888,Z888⟩,⟨(R u65 Z1700 65),(R (R Z6566 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),(R Z7420 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4246,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1150 u31 31),Z5490,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u102 Z2068 102),Z6889,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2927 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5795,Z1316,Z1316⟩,⟨(R Z2290 u106 106),(R Z7031 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3211⟩,⟨⟨(R u78 Z679 78),Z4695,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1476,Z6163,Z1476,Z1476⟩,⟨(R Z2501 u128 128),(R Z7235 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3568⟩,⟨⟨Z935,Z5312,Z935,Z935⟩,⟨Z1789,(R (R Z6700 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z7456 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩⟩,⟨⟨⟨Z175,Z4293,Z175,Z175⟩,⟨Z1172,(R Z5541 u103 103),Z1172,Z1172⟩,⟨(R u121 Z2128 121),Z6928,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4552 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1340,Z5822,Z1340,Z1340⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,Z3341⟩,⟨⟨(R u15 Z707 15),Z5194,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1532 78),Z6342,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2581,(R (R Z7282 u64 64) u128 128),Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u4 Z973 4),(R Z5365 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z6746 u70 70),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z7480 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5408,Z1018,Z1018⟩,⟨(R u117 Z1917 117),(R Z6798 u70 70),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4352,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1233 u96 96),Z5577,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2215 u47 47),(R (R Z6970 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3098 124),(R Z7827 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4644,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1390 u123 123),Z5855,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2433,(R (R Z7162 u64 64) u128 128),Z2433,Z2433⟩,Z3422⟩,⟨⟨(R u1 Z825 1),Z5234,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1623 32),(R Z6481 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2660 u123 123),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4212 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5459 u103 103),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2003 u47 47),(R (R (R Z6862 u64 64) u70 70) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2907 u118 118) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4393,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R Z5736 u103 103),Z1288,Z1288⟩,⟨Z2242,(R (R Z7006 u31 31) u47 47),Z2242,Z2242⟩,Z3175⟩,⟨⟨(R u68 Z592 68),Z4671,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1435 124),Z6034,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7190,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3501⟩,⟨⟨(R u86 Z897 86),Z5292,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u42 Z1720 42),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u124 Z2697 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4254,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1155 u31 31),Z5498,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2073,(R (R Z6900 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2932 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5803,Z1322,Z1322⟩,⟨(R Z2319 u47 47),Z7037,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z685 78),Z4704,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1487,Z6194,Z1487,Z1487⟩,⟨(R Z2506 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3575⟩,⟨⟨Z948,Z5321,Z948,Z948⟩,⟨(R Z1814 u103 103),(R (R Z6712 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),Z7462,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4306,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,Z5558,Z1179,Z1179⟩,⟨(R u42 Z2145 42),Z6934,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7784 u31 31) u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4596,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1351,Z5828,Z1351,Z1351⟩,⟨(R u42 Z2349 42),Z7088,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3355⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5203,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6354,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2601,(R Z7290 u47 47),Z2601,Z2601⟩,Z3620⟩,⟨⟨(R u4 Z982 4),(R Z5372 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z6761 u47 47) u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7486 u47 47),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1039 53),Z5414,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u102 Z1961 102),(R (R Z6826 u47 47) u70 70),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2847 117),(R Z7597 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4356,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1244 57),Z5583,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z6977,Z2220,Z2220⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7836 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4648,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5862,Z1394,Z1394⟩,⟨(R Z2450 u79 79),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3433⟩,⟨⟨(R u65 Z849 65),(R Z5263 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6498 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2665 u123 123),(R (R Z7394 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4226,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u118 118),Z5477,(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R u86 (R Z1126 u70 70) 86) u118 118)⟩,⟨Z2038,(R Z6872 u70 70),Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4400,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R Z5742 u103 103),Z1299,Z1299⟩,⟨(R u42 Z2255 42),Z7018,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 Z615 15),Z4678,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1455,(R (R Z6098 u64 64) u128 128),Z1455,Z1455⟩,⟨Z2484,Z7197,Z2484,Z2484⟩,Z3539⟩,⟨⟨(R u86 Z908 86),Z5297,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u102 Z1744 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2701 124),(R Z7441 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4270 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,Z5505,Z1160,Z1160⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6908 u31 31),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2940 121),(R Z7745 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4530 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,Z5809,Z1329,Z1329⟩,⟨Z2323,(R (R Z7052 u64 64) u128 128),Z2323,Z2323⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u78 Z694 78),Z4716,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1498,(R (R Z6232 u64 64) u128 128),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨Z958,(R Z5329 u103 103),Z958,Z958⟩,⟨Z1818,(R Z6720 u70 70),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7470,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4312,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1190 32),Z5562,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u42 Z2152 42),Z6939,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2977 121),(R (R Z7791 u31 31) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z529,Z4614,Z529,Z529⟩,⟨(R Z1367 u31 31),Z5834,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u102 Z2376 102),Z7120,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3373⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5215,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1590,Z6394,Z1590,Z1590⟩,⟨(R Z2608 u118 118),(R Z7298 u31 31),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3642⟩,⟨⟨(R u4 Z989 4),Z5389,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z6781 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z7492 u31 31),Z2806,Z2806⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34361 ok34361)
