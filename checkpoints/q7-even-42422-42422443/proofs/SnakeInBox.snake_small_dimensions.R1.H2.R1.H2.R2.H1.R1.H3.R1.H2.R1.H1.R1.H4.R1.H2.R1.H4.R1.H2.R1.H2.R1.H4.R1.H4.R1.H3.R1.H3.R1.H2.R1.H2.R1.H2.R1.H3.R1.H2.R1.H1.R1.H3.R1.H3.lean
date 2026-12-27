import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29120 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 113258757996588) (lf 286727) (lf 286727)) (node (lf 11745452195) (lf 918833288352202804) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 1022435873675477028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 999917874599100438) (lf 15638077617) (lf 15638077617))) (node (node (lf 1155085) (lf 100064618610742) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 7896125300132025040954) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262308438036) (lf 1022438074980466758) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1908921) (lf 8117450185926272122912) (lf 1908921) (lf 1908921))) (node (node (lf 819738705199775878) (lf 125353251864672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 32439015923739) (lf 8412697199984778100822) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832845004) (lf 7231799294908138962958) (lf 14832845004) (lf 14832845004)) (node (lf 3260711) (lf 999913478834225208) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 8322285612) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1022405086275698708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 7231862348601457147924) (lf 15638257865) (lf 15638257865)) (lf 3227993))) (node (node (node (lf 7158066364012550996100) (lf 9060728876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1026919677798645812) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 124807187660848) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 972867685371379738) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 102263642095674) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 981886979791339578) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 5903624713299868942348) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832141422) (lf 846773497975144484) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10268893333) (lf 125352782102535) (lf 10268893333) (lf 10268893333)) (node (lf 12685099188) (lf 1026940570130219098) (lf 12685099188) (lf 12685099188)) (node (lf 12986944727638820388896) (lf 6493974567954688507918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309873) (lf 122060287737944) (lf 3309873) (lf 3309873))) (node (node (lf 8412526037914533249156) (lf 819750798014988334) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 124804636295190) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 999906879348441108) (lf 1958125) (lf 1958125)) (lf 3424613))) (node (node (node (lf 1368199) (lf 95666438111278) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 918834385984782390) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632502259728) (lf 1022438074040942648) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 990899676335603738) (lf 958565) (lf 958565))) (node (node (lf 11879456911) (lf 112159112544332) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091763) (lf 8486466156383682871372) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288921) (lf 7674566187574735667212) (lf 6510288921) (lf 6510288921)) (node (lf 3260681) (lf 990896382766972966) (lf 3260681) (lf 3260681))) (node (node (lf 10805747853) (lf 918833285130780716) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 1022395190134030348) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 122058408312846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 7969930296323065118788) (lf 3522875) (lf 3522875))) (node (node (lf 6715398561535624495238) (lf 8043744282121173909550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 15235252250) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 846764700942467094) (lf 7315693645) (lf 7315693645)) (lf 3391859))) (node (node (node (lf 1384593) (lf 1035926879402246196) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 963870384271835190) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 138002669486160) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 8117360113933724549152) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 963883578277150798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967399051474) (lf 990896381022142476) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211543) (lf 972881984928546864) (lf 3211543) (lf 3211543))) (node (node (lf 2214813719) (lf 112158508154924) (lf 2214813719) (lf 2214813719)) (node (lf 1026932878649892996) (lf 1044959917515800588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 855766402504769556) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408207) (lf 1044957173300133968) (lf 3408207) (lf 3408207))) (node (node (lf 11342766245) (lf 7527091336166825705524) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 1022425977802244128) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958095) (lf 999900282412793878) (lf 1958095) (lf 1958095)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 8926265388) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 927840487606960180) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 1022418281623388198) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 738678302235164698) (lf 958547) (lf 958547))) (node (node (lf 9887797121270329483268) (lf 1035927978913873974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11363716797751741530148) (lf 918836587021303866) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788998) (lf 1022435876628267088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024123) (lf 7969930276531855818784) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 8322285573) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104749883086422042) (lf 117656066457686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967062742) (lf 8117243010447808053262) (lf 14967062742) (lf 14967062742)) (node (lf 3391789) (lf 108864403374150) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 125352782102572) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022418280415428628) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 846773496901402644) (lf 909421) (lf 909421)) (lf 3440987))) (node (node (node (lf 565253) (lf 837765197262700590) (lf 565253) (lf 565253)) (node (lf 11142328842320922066958) (lf 8486529193584326639668) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8191291231262545068174) (lf 1022425978875985968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 104465416192026) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 102263642112058) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 1035930175722487866) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 7674512144379207122956) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884832141422) (lf 104466222448676) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780629) (lf 126452897906790) (lf 10805780629) (lf 10805780629)) (node (lf 12819316918) (lf 1035953265466703968) (lf 12819316918) (lf 12819316918)) (node (lf 1876195) (lf 7305631307199385174030) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 990899682912469060) (lf 3473717) (lf 3473717))) (node (node (lf 56628540203047) (lf 837765196524503086) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 1022418280549646358) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 792716001010728982) (lf 1941675) (lf 1941675)) (lf 3457383))) (node (node (node (lf 204817) (lf 819754097288069172) (lf 204817) (lf 204817)) (node (lf 8781442908838841073806) (lf 918834387998048310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 1044959920468590648) (lf 14027448465) (lf 14027448465)) (node (lf 2007221) (lf 127558247841818) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 981897977524863054) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8412697194487219961932) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374549144) (lf 846773496364531724) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 999913477626265638) (lf 3195149) (lf 3195149))) (node (node (lf 14832377997) (lf 927841584031383596) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 1022407284762116108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 999906878945787918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 8560262135479863541828) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707295297670) (lf 963865986225324078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 124809334456346) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 7674566193072293806102) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 1646761) (lf 98964973010996) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 981884782647132214) (lf 3959873587) (lf 3959873587)) (node (lf 6241804309) (lf 16846143678) (lf 6241804309) (lf 6241804309)) (node (lf 2023641) (lf 104466222415904) (lf 2023641) (lf 2023641))) (node (node (lf 1220629) (lf 117656670666838) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 981897976786665550) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 999907980739133488) (lf 3162395) (lf 3162395))) (node (node (lf 157232310435854) (lf 113258019799084) (lf 157232310435854) (lf 157232310435854)) (node (lf 56630687948871) (lf 1022408384407977998) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 720657306387431444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211601)) (node (node (lf 11879653541) (lf 819754094670823476) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 122056528912416) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 936853186164686870) (lf 16040714415) (lf 16040714415)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 126450682658821) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8486466143189543338036) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1022424878693253158) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 104464342319130) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 100064618856502) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 927843786141843514) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 1022438076188426328) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 8117540257918819696672) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 8926511200) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648939) (lf 1026938371241181270) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800609) (lf 104463134310414) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522861) (lf 14899724476) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 7600869301964008489006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 1022424877485293588) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 972880883537870868) (lf 892971) (lf 892971)) (lf 3318163))) (node (node (node (lf 1613957) (lf 927837189676056622) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1035926878798266420) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 124809469362224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 107764756545562) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 112156629106695) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 1026922978078392378) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 8117243009348296425484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 999906880422182948) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 8926511228) (lf 14563942553) (lf 14563942553)) (node (lf 21475295280) (lf 126452293746784) (lf 21475295280) (lf 21475295280)) (node (lf 1876069) (lf 8560009904213916385294) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 990906279982235728) (lf 3178809) (lf 3178809))) (node (node (lf 88859811120685952419553286) (lf 918829987938271278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1022438071759241238) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 891795194289274902) (lf 1958059) (lf 1958059)) (lf 3309929))) (node (node (node (lf 1187975) (lf 927840484519739399) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8412643139197063512118) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124809066807384) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8117306070738196004896) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 1035941173053407310) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 1035940071327137868) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388745191309338) (lf 999895883695128588) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 104466222546992) (lf 3162383) (lf 3162383))) (node (node (lf 14832607381) (lf 100063880069164) (lf 14832607381) (lf 14832607381)) (node (lf 6778626117) (lf 124807321583628) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 999913476015652878) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8117540278809540624454) (lf 3162439) (lf 3162439))) (node (node (lf 3825541159) (lf 981880384734838830) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 1022407286104293408) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 1812045835) (lf 918834388467810358) (lf 1812045835) (lf 1812045835)) (node (lf 12282405043) (lf 100063880413238) (lf 12282405043) (lf 12282405043)) (node (lf 6241853461) (lf 1022431477776384068) (lf 6241853461) (lf 6241853461)) (node (lf 16577667257) (lf 891817190561988640) (lf 16577667257) (lf 16577667257))) (node (node (lf 12147957909) (lf 119855827910746) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 113258019946574) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241869901) (lf 5534689832924518449166) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 8117540266714912718896) (lf 3490079) (lf 3490079))) (node (node (lf 6509830169) (lf 117656066375724) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768226848774) (lf 1022425976594284558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 855771900062990356) (lf 57731273498665) (lf 57731273498665)) (lf 3424597)) (node (node (lf 15637815465) (lf 8043618184630142189620) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1022408385884373028) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941737) (lf 7674728322658879438870) (lf 1941737) (lf 1941737)) (lf 98965106622508)))) (node (node (node (node (lf 1597579) (lf 9060712492) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 8412697181293080428596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405666967695) (lf 1022438072832983078) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 972865486348091418) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 102263641866298) (lf 113811198713999) (lf 113811198713999)) (node (lf 99517816152213) (lf 8412679170193105797178) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 124809469722716) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756252) (lf 8560280130087163756576) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972893717) (lf 125353252061284) (lf 5972893717) (lf 5972893717)) (node (lf 1126004373065261226) (lf 1035947767908532314) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12986944727638820388896) (lf 990869989521309710) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506479) (lf 122058945560644) (lf 3506479) (lf 3506479))) (node (node (lf 125906229436579) (lf 810743598760230958) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 1022438071625023508) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 972881983049498644) (lf 811083) (lf 811083)) (lf 3473761))) (node (node (node (lf 319495) (lf 1026916381478387758) (lf 319495) (lf 319495)) (node (lf 105015105904807) (lf 837769592691966006) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750395977) (lf 1022424879901212728) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 118760007204890) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 112158508154885) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 927853679867445324) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 122055186137100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 999895885439959078) (lf 3383707) (lf 3383707))) (node (node (lf 3959644171) (lf 981880382318559276) (lf 3959644171) (lf 3959644171)) (node (lf 175925618933792) (lf 125352782299236) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076771388835266596) (lf 7674638246268285353998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 122060556189788) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360931) (lf 8412643134799017001006) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107521035) (lf 124805307432986) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 6051252714582900473878) (lf 2056363) (lf 2056363)) (lf 3457387))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 11215841098488869093392) (lf 963870382258569270) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 127558584074344) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 8560036935707285307424) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 113258154016773) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1035940072803582028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 104466222252044) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 972880885416919088) (lf 3227925) (lf 3227925))) (node (node (lf 120958896832660) (lf 102262903357484) (lf 120958896832660) (lf 120958896832660)) (node (lf 918844288368394372) (lf 1022435872064864268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 675621309711040532) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 999917878491414608) (lf 3342663) (lf 3342663))) (node (node (lf 7046766629) (lf 1026916380874407982) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 124807187529760) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 999890386807996438) (lf 8523735119) (lf 8523735119)) (lf 3473789))) (node (node (node (lf 13624254603) (lf 927841584031383559) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 1035927978175676470) (lf 12550856883) (lf 12550856883)) (node (lf 6241689621) (lf 138003609059396) (lf 6241689621) (lf 6241689621)) (node (lf 16443580633) (lf 122058542678048) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838921751) (lf 119855223881733) (lf 5838921751) (lf 5838921751)) (node (lf 12416622761) (lf 1026933973194670158) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 6124994650483552600078) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 7674728341350577111096) (lf 3260709) (lf 3260709))) (node (node (lf 2886000675) (lf 119855089664044) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 124809469083662) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 7969714097152671875092) (lf 15638257893) (lf 15638257893)) (lf 3408215)) (node (node (lf 3154485291) (lf 7896125296833490157620) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 124807321780260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941681) (lf 8117459187627968741398) (lf 1941681) (lf 1941681)) (lf 102263641554988))))) (node (node (node (node (node (lf 286739) (lf 119852807585797) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 918833288486420532) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1022438072698765348) (lf 1695823) (lf 1695823)) (node (lf 1712305) (lf 8560262110191096102934) (lf 1712305) (lf 1712305))) (node (node (lf 9887652990688889487364) (lf 1026920779524898870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6863008549520194945170) (lf 918836585008037946) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711091220) (lf 124809469542470) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1777849) (lf 999906880153747488) (lf 1777849) (lf 1777849))) (node (node (lf 963853893275631750) (lf 125351037239303) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414197357163462698) (lf 8486484176279750525014) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 122610245099727) (lf 7305586271203111387150) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 999917876880801848) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 8456503340) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022407285298987028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 8117306064141126238228) (lf 1908965) (lf 1908965)) (lf 3277145))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1035926877187604532) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 138001327194160) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056439) (lf 122056796831770) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414786694) (lf 102263037575173) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702591025301) (lf 8486484160886587736122) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 6051198665889813790732) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884832141422) (lf 846777896021721124) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780631) (lf 125353386295396) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309487) (lf 1026940570264436826) (lf 105015911309487) (lf 105015911309487)) (node (lf 827491) (lf 846764700405596174) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 122060556173404) (lf 3375413) (lf 3375413))) (node (node (lf 1026919682161262724) (lf 7600896323561772761134) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399365) (lf 1022405086409916438) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 999907978860085268) (lf 1941731) (lf 1941731)) (lf 3457381))) (node (node (node (lf 1630343) (lf 95666572329006) (lf 1630343) (lf 1630343)) (node (lf 131404458745999) (lf 8412634131997808754742) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632368042000) (lf 122058139525176) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852564533) (lf 122059749982234) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 112158642372615) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957927) (lf 963882478765523020) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438467608) (lf 8117288045344570212364) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 122058542727206) (lf 3293449) (lf 3293449))) (node (node (lf 12684894357) (lf 98964368425004) (lf 12684894357) (lf 12684894357)) (node (lf 13624729795) (lf 1022398488668962828) (lf 13624729795) (lf 13624729795)) (node (lf 134706081079461) (lf 122058542530574) (lf 134706081079461) (lf 134706081079461)) (node (lf 3350935) (lf 8117504248913009967172) (lf 3350935) (lf 3350935))) (node (node (lf 8486285992611741450374) (lf 963865984212058158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 124807723647002) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 855771900197208086) (lf 7315693613) (lf 7315693613)) (lf 3424627))) (node (node (node (lf 1646737) (lf 98964972994612) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 981884780768084022) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 124809066823768) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 999895885037305888) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 117656804655190) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 963883578411368526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967399051466) (lf 122058542514188) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227927) (lf 122058542809136) (lf 3227927) (lf 3227927))) (node (node (lf 2214813711) (lf 112158642372652) (lf 2214813711) (lf 2214813711)) (node (lf 1630279) (lf 1022399588314824718) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7969669061156398088212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 999920078051573848) (lf 3457359) (lf 3457359))) (node (node (lf 11879653543) (lf 7600878312461798129716) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301387) (lf 1022431475360464928) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958063) (lf 104466222333974) (lf 1958063) (lf 1958063)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 9060483116) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 927840487741177908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920481182758551566) (lf 124807187578918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 747685501624123418) (lf 958515) (lf 958515))) (node (node (lf 13758472331) (lf 100064484622390) (lf 13758472331) (lf 13758472331)) (node (lf 11363716797751741530132) (lf 7896134307331279798330) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419557713788950) (lf 1022438075651555408) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 8117504229121800667168) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 8322285575) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 117656200675414) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967062734) (lf 999881590177972238) (lf 14967062734) (lf 14967062734)) (node (lf 3440941) (lf 114361961513040) (lf 3440941) (lf 3440941))) (node (node (lf 29140078338083) (lf 126452159529004) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286983) (lf 124807187431444) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 8117396136133673811988) (lf 893027) (lf 893027)) (lf 3473755))) (node (node (node (lf 1155205) (lf 918829986595848197) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 1026919679409291316) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 1022431476434206768) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 122057602236442) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 927853682484691020) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 102262903668794) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 999880490532110348) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 122058408493092) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 126452293746695) (lf 12416393365) (lf 12416393365)) (node (lf 12819316910) (lf 125352647884896) (lf 12819316910) (lf 12819316910)) (node (lf 1892579) (lf 7674566188674247294990) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 122058945577028) (lf 3522869) (lf 3522869))) (node (node (lf 88858040197222780681601030) (lf 837765196658720814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 124807187447830) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 103364159553558) (lf 1958115) (lf 1958115)) (lf 3178857))) (node (node (node (lf 335889) (lf 837768490630152197) (lf 335889) (lf 335889)) (node (lf 8781505959783715651726) (lf 7896134305132256542774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 15235268796) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 6125057710773940551712) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879587985) (lf 113258758144078) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 981896877275037772) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 7231916387398939181068) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 999917875672842278) (lf 3244301) (lf 3244301))) (node (node (lf 14832607393) (lf 963870381587218476) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 1022413881831981068) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 7674737325460087685134) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522881) (lf 999920076709396548) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 981880382721572910) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 15235530778) (lf 14698504331) (lf 14698504331)) (node (lf 1941733) (lf 7969714098252183502870) (lf 1941733) (lf 1941733)) (lf 3449251))) (node (node (node (lf 7379454317793767374980) (lf 98964502642695) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691405347) (lf 981884782781349942) (lf 3691405347) (lf 3691405347)) (node (lf 5570600981) (lf 127558584090728) (lf 5570600981) (lf 5570600981)) (node (lf 2023609) (lf 882808891795603488) (lf 2023609) (lf 2023609))) (node (node (lf 3556974613) (lf 117656804884566) (lf 3556974613) (lf 3556974613)) (node (lf 3825639465) (lf 981897976920883278) (lf 3825639465) (lf 3825639465)) (node (lf 6510321755) (lf 999913475881435148) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 113258154016812) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1022413881966198798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 738671705165348884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369)) (node (node (lf 12416524453) (lf 8412535051706494795828) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 124809469231136) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958121) (lf 972881983183716374) (lf 1958121) (lf 1958121)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 126452763508780) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 963869284625989684) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609573945543) (lf 1022425978204897318) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 882793492458504218) (lf 811059) (lf 811059))) (node (node (lf 5301985295) (lf 927843786880041018) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740197) (lf 927843786276061242) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 124809469689944) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 999917875270189088) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 8456503303) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 1035945570361720918) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555735073) (lf 882783596853805070) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359023) (lf 127556101046376) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414891845003001860) (lf 7896017207143898185774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 1022425976996937748) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 990895282047385620) (lf 909411) (lf 909411)) (lf 3375457))) (node (node (node (lf 1105927) (lf 927837189810274350) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 98964503232564) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 127555966140442) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 112159246516300) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 1035930177198932026) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 999881590043754508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 8117540260117842952228) (lf 3482023) (lf 3482023))) (node (node (lf 14564139161) (lf 8456732679) (lf 14564139161) (lf 14564139161)) (node (lf 21475295264) (lf 8456732768) (lf 21475295264) (lf 21475295264)) (node (lf 57731139018789) (lf 7674593210272011567118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277113) (lf 122059750883408) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120685952352403462) (lf 918829989817319470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 124809469149206) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 936831191234068502) (lf 1859787) (lf 1859787)) (lf 3342697))) (node (node (node (lf 1253511) (lf 927840488345157684) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 927841587118587958) (lf 3288719405) (lf 3288719405)) (node (lf 712787) (lf 124809335242844) (lf 712787) (lf 712787)) (node (lf 8523800631) (lf 999889287967440928) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 113258624155726) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 112158508318796) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 7231952416195958210572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 882808892869345328) (lf 3211535) (lf 3211535))) (node (node (lf 14832607373) (lf 100064014286892) (lf 14832607373) (lf 14832607373)) (node (lf 97926681079912863791333380) (lf 1022424876948422668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 999917874062229518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 999917877820325958) (lf 3211591) (lf 3211591))) (node (node (lf 7046766631) (lf 1026916379263762478) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1022408385615937568) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7969732112650693017622) (lf 8523735143) (lf 8523735143)) (lf 3391869))) (node (node (node (lf 1812062219) (lf 918834388602028086) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 100064014630966) (lf 12550840499) (lf 12550840499)) (node (lf 7852466245) (lf 1022435875822960708) (lf 7852466245) (lf 7852466245)) (node (lf 2007273) (lf 936853186835775520) (lf 2007273) (lf 2007273))) (node (node (lf 810731505810817156) (lf 1035947770123173978) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 113258154164302) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 666610811921399822) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 104466222612536) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 117656200593452) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 936826794463068174) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282128667113555558440) (lf 7231844334202947633172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473749)) (node (node (lf 15637881001) (lf 837768493180338228) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1022413883442593828) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906709713) (lf 8117450180428713984022) (lf 15906709713) (lf 15906709713)) (lf 100064484048940)))) (node (node (node (node (lf 1335443) (lf 8456077317) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 8486484157588052852788) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609439695047) (lf 138003608813606) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 990879885126008858) (lf 2056437) (lf 2056437))) (node (node (lf 113811198697611) (lf 1026922978682372154) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916265447589) (lf 8486466146488078221370) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 138003609256028) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065690716) (lf 1044957170078908448) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3825475609) (lf 125353386279012) (lf 3825475609) (lf 3825475609)) (node (lf 1126003273486450858) (lf 119855089713242) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585320401323098144) (lf 122055320354830) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522863) (lf 122059079778374) (lf 3522863) (lf 3522863))) (node (node (lf 125906229469349) (lf 810743598894448686) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 124809469132820) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 990896381559013396) (lf 811051) (lf 811051)) (lf 3490145))) (node (node (node (lf 581639) (lf 1035923578652311557) (lf 581639) (lf 581639)) (node (lf 96218744414351) (lf 8412553067204515938358) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1022425979412856888) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 14899724314) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 112158508154887) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695334) (lf 927853681746493516) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1777753) (lf 6493974566855176880140) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 999900283486535718) (lf 3178761) (lf 3178761))) (node (node (lf 6107127819) (lf 95663954444332) (lf 6107127819) (lf 6107127819)) (node (lf 4765294659) (lf 126452293927014) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 999895883829346318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 127558248546408) (lf 3440955) (lf 3440955))) (node (node (lf 127005338427555) (lf 8486430111093989425198) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 124805575901210) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 6125039690877872898070) (lf 1663147) (lf 1663147)) (lf 3285391))) (node (node (node (lf 1384581) (lf 1026919680147488820) (lf 1384581) (lf 1384581)) (node (lf 11879702697) (lf 8412679167994082541622) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 124807724646468) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 846773497706709024) (lf 2023655) (lf 2023655))) (node (node (lf 3422773267) (lf 113258624172110) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 112158642765900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 122058408296460) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 990895283926433840) (lf 3277077) (lf 3277077))) (node (node (lf 120958896832652) (lf 102263037575212) (lf 120958896832652) (lf 120958896832652)) (node (lf 8412634141899923931268) (lf 1022438071088152588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 8560262142076933308496) (lf 3457357) (lf 3457357))) (node (node (lf 3825606697) (lf 1026916381008625710) (lf 3825606697) (lf 3825606697)) (node (lf 59929625468941) (lf 124807321747488) (lf 59929625468941) (lf 59929625468941)) (node (lf 8523735087) (lf 846773497035620374) (lf 8523735087) (lf 8523735087)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 927841587856785462) (lf 11476787339) (lf 11476787339)) (node (lf 12282388643) (lf 1035927978309894198) (lf 12282388643) (lf 12282388643)) (node (lf 7852302357) (lf 1044959921273897028) (lf 7852302357) (lf 7852302357)) (node (lf 16443580601) (lf 1044939577892864032) (lf 16443580601) (lf 16443580601))) (node (node (lf 84023517546404981246148614) (lf 119855693938778) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1035941172315209806) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057741) (lf 6493929531958414721038) (lf 68725987057741) (lf 68725987057741)) (node (lf 3309861) (lf 8117450199120411656248) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 119855223881772) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 138003608616974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 8117288049742616723476) (lf 15638257893) (lf 15638257893)) (lf 3424599)) (node (node (lf 3959791659) (lf 918833286473154612) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 1022424878559035428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 999907978994302998) (lf 15906513073) (lf 15906513073)) (lf 112159112134700))))) (node (node (node (node (node (lf 548899) (lf 119855693643820) (lf 548899) (lf 548899)) (node (lf 11745452171) (lf 927840485727911988) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 1044959919126413348) (lf 61028331806791) (lf 61028331806791)) (node (lf 1071986469257216176) (lf 999920073622388758) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887797105876965343236) (lf 1035927976698888197) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 8486421110491804434490) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 138003609075782) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 8117459193125526880288) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026202252887867526) (lf 125353386082400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414197357163462682) (lf 981902374833176662) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610177982670) (lf 7674521152677973508110) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326247) (lf 8560280143281303289912) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 1035953265466703916) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1022408384810631188) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 999889287162134548) (lf 1908937) (lf 1908937)) (lf 3359067))) (node (node (node (lf 172037) (lf 810743599498428462) (lf 172037) (lf 172037)) (node (lf 11142328842871013457958) (lf 98964368785460) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 131406606491791) (lf 124807321878576) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 122056931065882) (lf 2023651) (lf 2023651))) (node (node (lf 927837190347636870) (lf 102263507894330) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996881045) (lf 981886981670387770) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 855765302456254476) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244730486) (lf 7231952429390097743908) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12416393367) (lf 126452159528965) (lf 12416393367) (lf 12416393367)) (node (lf 105015844192430) (lf 1035947769384976474) (lf 105015844192430) (lf 105015844192430)) (node (lf 843875) (lf 855771899660337166) (lf 843875) (lf 843875)) (node (lf 3391797) (lf 127558248530024) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682362613892) (lf 7896044228741662457902) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270277) (lf 1022407285433204758) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 999913476418306068) (lf 2056429) (lf 2056429)) (lf 3506533))) (node (node (node (lf 204807) (lf 95666572345390) (lf 204807) (lf 204807)) (node (lf 7010555477762724118670) (lf 8486421108292781178934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 124809469427768) (lf 14027448525) (lf 14027448525)) (node (lf 958517) (lf 122060286918682) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 112159246762060) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 963882478899740748) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 999887087601975308) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 999906880556400678) (lf 3326217) (lf 3326217))) (node (node (lf 14832378005) (lf 98964502642732) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 124803965206540) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7674728318260832927758) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 999913479639531588) (lf 3375425) (lf 3375425))) (node (node (lf 8486322021408760414342) (lf 8412679163596036030510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 124808529051674) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 7231844335302459260950) (lf 8389501005) (lf 8389501005)) (lf 3506547))) (node (node (node (lf 1384601) (lf 98965107212340) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 138003206357080) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 8117396142730743578656) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 981897974907617358) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 8117450174931155845132) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079))) (node (node (lf 2214780943) (lf 113256140750892) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 124804099424270) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 999881590580625428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490127) (lf 8560280160873489334360) (lf 3490127) (lf 3490127))) (node (node (lf 12416524455) (lf 7896026217641687826484) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 1022435873407041568) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 122058408378390) (lf 16040911055) (lf 16040911055)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 125353251864620) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 963869282746941492) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920480632667160590) (lf 124807321796646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 792721498568917018) (lf 974947) (lf 974947))) (node (node (lf 13758505101) (lf 100064618840118) (lf 13758505101) (lf 13758505101)) (node (lf 11363716796102272647188) (lf 927843784262795322) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104419007622332438) (lf 138003609157712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 999913477223612448) (lf 1007707) (lf 1007707))) (node (node (lf 1677910037) (lf 9060712544) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 8486529212276024311894) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967029966) (lf 792711602964217870) (lf 14967029966) (lf 14967029966)) (node (lf 3457325) (lf 118760008024152) (lf 3457325) (lf 3457325))) (node (node (lf 55528894308389) (lf 8456732716) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 124807321649172) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 104466222317588) (lf 1007725) (lf 1007725)) (lf 3490139))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 1026919679543509044) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 1022435874480783408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 122058139172890) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 963882479503720524) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 102263037886522) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 5903633720499123699724) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 122058542710820) (lf 3227907) (lf 3227907))) (node (node (lf 14563877013) (lf 126452897923174) (lf 14563877013) (lf 14563877013)) (node (lf 12819284142) (lf 125352782102624) (lf 12819284142) (lf 12819284142)) (node (lf 1859779) (lf 8117288046444081840142) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 122059079794758) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 7896125293534955274286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 1022424877619511318) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 104463671181334) (lf 2056431) (lf 2056431)) (lf 3211625))) (node (node (node (lf 598033) (lf 837768490630152199) (lf 598033) (lf 598033)) (node (lf 8781505959783715618958) (lf 8043708257722201391158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 124807724630084) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 1026933973798649934) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 981896877409255500) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374922) (lf 7674638245168773726220) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260685) (lf 999920074696130598) (lf 3260685) (lf 3260685))) (node (node (lf 12684796045) (lf 981884780365135916) (lf 12684796045) (lf 12684796045)) (node (lf 6778560579) (lf 1022418279878557708) (lf 6778560579) (lf 6778560579)) (node (lf 9003056068993060733092) (lf 999907978457432078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 8412697177994545545262) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 16846143514) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 8117288050842128351254) (lf 1941709) (lf 1941709)) (lf 3187075))) (node (node (node (lf 1138699) (lf 837769595174993974) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 1026920777310273590) (lf 3959840803) (lf 3959840803)) (node (lf 6241853509) (lf 138004280098920) (lf 6241853509) (lf 6241853509)) (node (lf 16577798361) (lf 122058408460320) (lf 16577798361) (lf 16577798361))) (node (node (lf 10182836929063844724740) (lf 117656200593415) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 1026933971449806926) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817037) (lf 8117540246923703418892) (lf 53332555817037) (lf 53332555817037)) (node (lf 3359007) (lf 8117504237917893689392) (lf 3359007) (lf 3359007))) (node (node (lf 270361) (lf 117654187327532) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 124807187382286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 122055723008020) (lf 1908841) (lf 1908841)) (lf 3342673)) (node (node (lf 15637749925) (lf 819754096549871668) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 138003608764448) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 122058542596118) (lf 1958097) (lf 1958097)) (lf 95666437472300)))) (node (node (node (node (lf 1204363) (lf 126452897726508) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 963869284760207412) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 1022431475763118118) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 891800691847462938) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 963872580610506759) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 8043744288718243676218) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 138003609223256) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 8560262115688654241824) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 9060728928) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 1035945570495938646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 891790796242763790) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408175) (lf 972885284268736580) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414894044227608580) (lf 8043591159733843034158) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 1022431474555158548) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 122058408362004) (lf 909387) (lf 909387)) (lf 3408225))) (node (node (node (lf 122887) (lf 981880385204600878) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 7600896327959819272246) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 124807187726392) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 107764890763290) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026932874152804428) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1035930177333149754) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 720652908340920332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 8560280132286187012132) (lf 3514795) (lf 3514795))) (node (node (lf 3959644179) (lf 9060728956) (lf 3959644179) (lf 3959644179)) (node (lf 21475229728) (lf 1035953266943115364) (lf 21475229728) (lf 21475229728)) (node (lf 107598678076773038304280644) (lf 999890386271125518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 990910678028746840) (lf 3309881) (lf 3309881))) (node (node (lf 100617059377319) (lf 918829989951537198) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107537483) (lf 138003608682518) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 990874387567820822) (lf 1859755) (lf 1859755)) (lf 3359083))) (node (node (node (lf 1646727) (lf 981883680853491719) (lf 1646727) (lf 1646727)) (node (lf 3288703017) (lf 927841587252805686) (lf 3288703017) (lf 3288703017)) (node (lf 745555) (lf 138003474776156) (lf 745555) (lf 745555)) (node (lf 7986798679) (lf 8560027928508030550048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 113258019799047) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 112158642536524) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 7674674273965792755724) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 891816092124102704) (lf 3178773) (lf 3178773))) (node (node (lf 103364831641740) (lf 981886979388424236) (lf 103364831641740) (lf 103364831641740)) (node (lf 125907840311491) (lf 1022425976460066828) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 999920073085517838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 999920076843614278) (lf 3260743) (lf 3260743))) (node (node (lf 3288670245) (lf 95665833902126) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 1022413883174158368) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 999889287296352278) (lf 7449927759) (lf 7449927759)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 927841584031383557) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1026920778920919094) (lf 12148170915) (lf 12148170915)) (node (lf 5973254165) (lf 1022438074846249028) (lf 5973254165) (lf 5973254165)) (node (lf 2007257) (lf 972881983854805024) (lf 2007257) (lf 2007257))) (node (node (lf 1237015) (lf 119855693922394) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 8486529207877977800782) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 5903624714399380570126) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195173) (lf 122058408656952) (lf 3195173) (lf 3195173))) (node (node (lf 10805772432) (lf 119853210615852) (lf 10805772432) (lf 10805772432)) (node (lf 127007486189767) (lf 1022431474152505358) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059530792) (lf 7305631310497920057364) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490133)) (node (node (lf 8560118009301034123428) (lf 837768495059386420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886822541) (lf 1022418281489170468) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709681) (lf 999906879482658838) (lf 15906709681) (lf 15906709681)) (lf 100064618266668)))) (node (node (node (node (lf 1597587) (lf 8926511148) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 981883683135504436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 1044959919260631078) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 122056528363546) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 102263507877946) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 963872583160873018) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1044959922884509788) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 999890387747520548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972959257) (lf 125352782102533) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 119855223930970) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401323032608) (lf 1044913185855062030) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211569) (lf 122059750867024) (lf 3211569) (lf 3211569))) (node (node (lf 810740302977712260) (lf 7527091332868290822190) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399367) (lf 138003608666132) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 122058542579732) (lf 614443) (lf 614443)) (lf 3514795))) (node (node (node (lf 1171591) (lf 1035923580733145134) (lf 1171591) (lf 1171591)) (node (lf 105015105904783) (lf 7600977392753112088630) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 1022431476971077688) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024117) (lf 127556100358170) (lf 1024117) (lf 1024117))) (node (node (lf 9731956877) (lf 112159246745676) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968695318) (lf 927853681880711244) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510288983) (lf 855771899526119436) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 104466222465062) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 95665833492524) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 15235252347) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 999900281875922958) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473723) (lf 8117459212916736180292) (lf 3473723) (lf 3473723))) (node (node (lf 127005875298467) (lf 927837189072076846) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 124805710135322) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 6493974572352735019030) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3482023))) (node (node (node (lf 1646725) (lf 1035926877187244037) (lf 1646725) (lf 1646725)) (node (lf 11879702673) (lf 8486466144289054965814) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 138001998397510) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 7674638256163890004000) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 113258154016775) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 963883576398102606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 882809989965053964) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 122058408591408) (lf 3293461) (lf 3293461))) (node (node (lf 120958896734348) (lf 963882476215304236) (lf 120958896734348) (lf 120958896734348)) (node (lf 1026930679425286276) (lf 124809469067276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 6051207677487115059220) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 999920077514702928) (lf 3490125) (lf 3490125))) (node (node (lf 7046832169) (lf 1035923580129165358) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 138001461280800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 855780696290361366) (lf 7449731119) (lf 7449731119)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 981884783251111990) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 100064014860342) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711205956) (lf 1022431477910601798) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16443449529) (lf 7674728328156437577760) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782161559) (lf 119855223881735) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 113258154393678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 846759202847375374) (lf 8389369933) (lf 8389369933)) (node (lf 3162407) (lf 999907981276004408) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 125351037239340) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1044959917650018318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908967) (lf 999887088138846228) (lf 1908967) (lf 1908967)) (lf 3473751)) (node (node (lf 3959808043) (lf 8412634130898297126964) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1022425978070679588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908945) (lf 8117504223624242528278) (lf 1908945) (lf 1908945)) (lf 112155286667271))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119852807585799) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 8486430114392524308532) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 1044957169407819798) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 1035927978779656246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 918836586887086138) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1044959921408114758) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019664322756792) (lf 999907979665391648) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 963870386017198214) (lf 126452897726560) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414197357163397146) (lf 1035945568885276758) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610177982670) (lf 7969669057857863204878) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375405) (lf 107764891746372) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 125352647884844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022413882368851988) (lf 4899528773) (lf 4899528773)) (node (lf 1908905) (lf 999890386673778708) (lf 1908905) (lf 1908905)) (lf 3391835))) (node (node (node (lf 303109) (lf 819750798753185838) (lf 303109) (lf 303109)) (node (lf 11142328842871013457934) (lf 98964503003188) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781650092566125297862) (lf 1022424879364341808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 103365904564250) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 102263037575175) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 981886981804605498) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 7231790286609372577804) (lf 135804653068487) (lf 135804653068487)) (node (lf 210015244730478) (lf 8117396144929766834212) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 14563877015) (lf 126452763689062) (lf 14563877015) (lf 14563877015)) (node (lf 105015844192430) (lf 119855224160346) (lf 105015844192430) (lf 105015844192430)) (node (lf 811043) (lf 7231844330904412749838) (lf 811043) (lf 811043)) (node (lf 3424565) (lf 972885284402954308) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 8043618181331607306286) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1022408384944848918) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 999917874464882708) (lf 1941707) (lf 1941707)) (lf 3424615))) (node (node (node (lf 139269) (lf 819754097153851444) (lf 139269) (lf 139269)) (node (lf 8781505959783715651750) (lf 918834387863830582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 138003608961080) (lf 14027448521) (lf 14027448521)) (node (lf 2007269) (lf 122060555386906) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 963883579015348302) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 981896875395989580) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 999890386136907788) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 999907980068044838) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 918834384642424876) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 1022405085738827788) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 8117450176030667472910) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707362447494) (lf 963865986091106350) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893197963) (lf 124809065988122) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 7305631311597431685142) (lf 8389500973) (lf 8389500973)) (lf 3539315))) (node (node (node (lf 1646745) (lf 98964502642693) (lf 1646745) (lf 1646745)) (node (lf 3557187619) (lf 8486484158687564480566) (lf 3557187619) (lf 3557187619)) (node (lf 5973368901) (lf 124809335259228) (lf 5973368901) (lf 5973368901)) (node (lf 2023657) (lf 999900283083882528) (lf 2023657) (lf 2023657))) (node (node (lf 945853788350218387) (lf 1035945571099918422) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825655861) (lf 8412697195586731589710) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967331868874) (lf 999906878811570188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326231) (lf 8117450194722365145136) (lf 3326231) (lf 3326231))) (node (node (lf 1812127759) (lf 1026933971449659436) (lf 1812127759) (lf 1812127759)) (node (lf 56630687883331) (lf 1022405085873045518) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 8559964871516177481748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178833) (lf 1044957173837004888) (lf 3178833) (lf 3178833))) (node (node (lf 15637749927) (lf 8043600170231632674868) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 1022438072430329888) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 882809990636142614) (lf 16040911023) (lf 16040911023)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 125351036813319) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945547) (lf 138001461329958) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 103364830691354) (lf 974931) (lf 974931))) (node (node (lf 918813498284261508) (lf 100064484638774) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741415444) (lf 8486430117691059191866) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610110882003) (lf 1044959922079203408) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 8560226086891635212320) (lf 1007675) (lf 1007675))) (node (node (lf 2214797335) (lf 8456503301) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 1026938371106963542) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800657) (lf 103363622682638) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506477) (lf 120959031279708) (lf 3506477) (lf 3506477))) (node (node (lf 55528894341157) (lf 7527082325669036064814) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 138001461182484) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 882808890990297108) (lf 893003) (lf 893003)) (lf 3539291))) (node (node (node (lf 1351813) (lf 918829986595848199) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 1035926878664048692) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 1022438073504071728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 12752224282) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 981896878013235276) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1026922977944174650) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 855766401967898636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 8117450188125295378468) (lf 3260675) (lf 3260675))) (node (node (lf 12416458905) (lf 8456732677) (lf 12416458905) (lf 12416458905)) (node (lf 3825606689) (lf 126452159529056) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 999887087736193038) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 972891881472720976) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 8043699246124900122670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 1022425977131155478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 882787994900316182) (lf 1958091) (lf 1958091)) (lf 3228009))) (node (node (node (lf 79791760605869320014184452) (lf 837768495797583924) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 927841585239539766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 124808529936464) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 7305649331493499338784) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1035941170838618119) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 1026932871938179148) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374874) (lf 8117360102938608271372) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326221) (lf 846777896827027504) (lf 3326221) (lf 3326221))) (node (node (lf 14832279693) (lf 100062001020972) (lf 14832279693) (lf 14832279693)) (node (lf 6778593349) (lf 124807187365900) (lf 6778593349) (lf 6778593349)) (node (lf 9003074083391570215076) (lf 8117504219226196017166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 8560226107782356140102) (lf 3227973) (lf 3227973))) (node (node (lf 3288670247) (lf 981880384600621102) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688525) (lf 127558583386138) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 999887088273063958) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 1006739467) (lf 837769595309211702) (lf 1006739467) (lf 1006739467)) (node (lf 3959840787) (lf 1035927976699232310) (lf 3959840787) (lf 3959840787)) (node (lf 7852499033) (lf 1022425980218163268) (lf 7852499033) (lf 7852499033)) (node (lf 16577798329) (lf 882809991307231264) (lf 16577798329) (lf 16577798329))) (node (node (lf 12147925139) (lf 117656804900950) (lf 12147925139) (lf 12147925139)) (node (lf 11511025036863824265240) (lf 1035941170838765646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057755) (lf 999920072951300108) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408159) (lf 999913478297354288) (lf 3408159) (lf 3408159))) (node (node (lf 794657) (lf 1026938369496236076) (lf 794657) (lf 794657)) (node (lf 98531217821732469624815622) (lf 1022424877082640398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 6789122476433113088020) (lf 57731273498697) (lf 57731273498697)) (lf 3375445)) (node (node (lf 12416589993) (lf 819754096684089396) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 1044959918857977888) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958065) (lf 1044939577221775382) (lf 1958065) (lf 1958065)) (lf 98964972404780)))) (node (node (node (node (lf 1335435) (lf 8926494764) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 981883681256456244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609573945487) (lf 1022435873809694758) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 936836688792256538) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113809185431691) (lf 981886979388424199) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996995749) (lf 963872581281824826) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 1044959922616074328) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756268) (lf 999920074293477408) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1035953267547095140) (lf 3825410069) (lf 3825410069)) (node (lf 1126004373065261234) (lf 117656200904790) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585320401323098192) (lf 936826793187557390) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457327) (lf 990899682778251332) (lf 3457327) (lf 3457327))) (node (node (lf 99517145063587) (lf 810743596881182766) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047094345) (lf 1022435872601735188) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 882809990501924884) (lf 909355) (lf 909355)) (lf 3440993))) (node (node (node (lf 188423) (lf 95666572099630) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 8043618185729653817398) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412305) (lf 124807321944120) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056518695862450) (lf 114361960628250) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1026932871938015239) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796967) (lf 102263038115898) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 104463000092684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 846773498109362214) (lf 3547567) (lf 3547567))) (node (node (lf 6107127827) (lf 837765192095219756) (lf 6107127827) (lf 6107127827)) (node (lf 175925618933792) (lf 1035953267077333092) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076773038304280612) (lf 846773496498749454) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 122060287754328) (lf 3359035) (lf 3359035))) (node (node (lf 127005875314855) (lf 927837187193028654) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1044959918186889238) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 122055857225750) (lf 2056395) (lf 2056395)) (lf 3391851))) (node (node (node (lf 1187973) (lf 98965106982964) (lf 1187973) (lf 1187973)) (node (lf 3288702993) (lf 8043744286519220420662) (lf 3288702993) (lf 3288702993)) (node (lf 680003) (lf 16846143676) (lf 680003) (lf 680003)) (node (lf 7986798647) (lf 999890387479085088) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 113258758373454) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 1026932873683042380) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350227) (lf 8117396131735627300876) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 936852088397889584) (lf 3195157) (lf 3195157))) (node (node (lf 120957017686156) (lf 102261024309292) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1044957168870948878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 1044957172629045318) (lf 3293511) (lf 3293511))) (node (node (lf 3825541157) (lf 95665968119854) (lf 3825541157) (lf 3825541157)) (node (lf 59929625468997) (lf 1022418281220735008) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 7305658333195195957270) (lf 7449927727) (lf 7449927727)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 927841587722567734) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1026920779055136822) (lf 12148170899) (lf 12148170899)) (node (lf 7852466197) (lf 124809469526084) (lf 7852466197) (lf 7852466197)) (node (lf 2007225) (lf 990896382364319776) (lf 2007225) (lf 2007225))) (node (node (lf 5838675991) (lf 119855828140122) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 1026933973060452430) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 999880490666328078) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 122058542874680) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 1035947767908483116) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1022435872199081998) (lf 118211393151171) (lf 118211393151171)) (node (lf 1621353596925313064) (lf 7674566191972782178324) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3359063)) (node (node (lf 1400875) (lf 837768495193604148) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 124807187562532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941713) (lf 8560172038198548529174) (lf 1941713) (lf 1941713)) (lf 102263507337260)))) (node (node (node (node (lf 1597603) (lf 8456077319) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786243596) (lf 981883683269722164) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122609439694991) (lf 1022418282294476848) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 1044923081459761178) (lf 2007251) (lf 2007251))) (node (node (lf 927820697673220230) (lf 102262903357447) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973625493) (lf 963872583295090746) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 138004280361064) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585663037532) (lf 8560036937906308562980) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5973155865) (lf 125353252077668) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 8486529214475047567450) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 6125039686479826386958) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 990910677894529112) (lf 3244337) (lf 3244337))) (node (node (lf 1026913085091496068) (lf 7600878309163263246382) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 8117450179329202356244) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375461))) (node (node (node (lf 1237127) (lf 1035923580867362862) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 7896125297933001785398) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 1022435875017654328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 972885277557686298) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715087) (lf 112158642372613) (lf 10805715087) (lf 10805715087)) (node (lf 11437512780695877238806) (lf 963882476886474828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 7231844329804901122060) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 122058408509478) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426299748362) (lf 95665967710252) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 124809066274904) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 104466222268430) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506491) (lf 999907982081310788) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 927837189206294574) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520779) (lf 124806381305882) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 6789122477532624715798) (lf 8389501029) (lf 8389501029)) (lf 3359091))) (node (node (node (lf 1253521) (lf 1035926879268028468) (lf 1253521) (lf 1253521)) (node (lf 97318457376912) (lf 963870384137617462) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 124808529952848) (lf 14430134419) (lf 14430134419)) (node (lf 2023607) (lf 7969786161343779700768) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 113258758389838) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8412679181188222074958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 972881982512627724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 1044938479454978096) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853150860) (lf 112156629106732) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026932878448541828) (lf 138003608600588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 6789077440436839301140) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359055) (lf 8560280156475442823248) (lf 3359055) (lf 3359055))) (node (node (lf 7046897705) (lf 95665968349230) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 1022424878290599968) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958119) (lf 999895884366217238) (lf 1958119) (lf 1958119)) (lf 3359103))) (node (node (node (lf 909820592747806859) (lf 981884783385329718) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12550824099) (lf 7600977394952135344186) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262711205908) (lf 1022435875957178438) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1908953) (lf 7969876233336327274528) (lf 1908953) (lf 1908953))) (node (node (lf 118209782145171) (lf 119855828156506) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 981902372954128470) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 855766402102116366) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 8117504242315940200504) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 126450683084844) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 124804502077460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 6789140490831622602772) (lf 15638257833) (lf 15638257833)) (lf 3490135)) (node (node (lf 3959775267) (lf 8486421107193269551156) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 1022431475628900388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908913) (lf 999913476552523798) (lf 1908913) (lf 1908913)) (lf 113258623778860))))))
set_option maxRecDepth 524288 in
private def p29120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc13890c28e271f8438950c385e60aba860c1cd183942a6854804ea17f08b4119831c8113013c8548088a17b015c02d825ea177177c2b250b99f8a1d127d9c4f71f6542de0fc82248f0b1e143f087930a2d151e29486470b06151a85ac7bd0f4542ce3498233065515562e985548d7f1f2435f804e88831104848d091009d42c631d85bf0a460abc0c485370d2e42be3d087cb0fad426e11781c28dbf1f3436f5033825e426a3e0c7d50f82185a3e7c4ef20651b5e3e786d6a15b13cc58e50ab809e020c854c6c90d792b1e27e8ac6a14f429c27584f115a5429e58d84f715951cbe3e5872e8f871f2c3e186168e4b1f5439246d18f9a1b42852c329048d428e32785d3096a0d8c35487a70aa942860fd901aa13f1a4428446c98f9e1b2284ec32b05b5426e065806aa13303340355097869611f284ac7390e59424e02784432123424435f478188861e04848c7c90ed51bde3e486f6a11f030c035508d826601aa845c1fb060d42262f1824a9fb33e2431e8fd8a10f0c1c84084d4a10b116c1a2837aa1070a0413f9028a1031d043a6878ea0ff1a3c7bd4fc19f821e1283ec0cb02e91dee3e5877aa0f71e743b250798e9a1d023d4c7bd0f5141de1298226a0eb0de42b147df8fbe1cdc351c68b0d46184418150738fa241c63f087df0d4141be3ca851aa0db3f143e8501b8d1e406a7ebc68f027a3e14182859d1fad41ae22c84cca0d31a3c09e84d0a0cf18cc2de50658faa1e52831c795208d4186060809ea0bf16cc31884e4a04b1e6c812505d888a10aa82dc253066941661dd83f69ee31a4c3dc831b1eee09fc140902c8dd31f3437446c18d82013a3dcc6930b76081c1048f708e6b1e4439a46b98d721c1a2cfc7b90b3d41061e29040a0af178c12350558d121944352502b8d2618d413f82812056139a829c4711e6d414634984e10c6a0c72358c6b10fa5413e10185bca09b40a42de504b8e8a0cd2824c7e10f09409634684d1099e165481246a78d161a9a823c16f0a3941162ec86a68d371a242e382530d360cd47edc7d30faa1d1a3afcfc10ebd1e6e34487df0fc61ae435887d10f0e3f6a35ac6b50f3512de25e848a896312dc31384b0a087176c7ea50418bc216f281fc3c70786008234ac68b0d2a40f638d903b8d16193c2e986a28ab314942ac50398a5617941bc86610ad51a7e31e869ea06f079c0f08548a06b14ac29781c28f6b1ae43da859e8f1b1ad43c650338d1640c434a8fab8fa21ae43c287df1f5540c61db85d90d16181c30486a11f7e1332817c7d50f0d40b61e5902b87920082814c3c1077a0082813c6a11f7f3efc3c347a78f4e1f92812c60f0d41408e296852f0041408632886a08eb71ef43ad501f88aa13c4266501d8b9e16f23dbc09108551c6e80a87de8d6f1adc38d46b38d161aca3d3c7cb0f4d1c5e3db859e8d6707e435487e70d661c5c1298224a03709a41815019824e0402714c45309111a8634586a09bbb37740b08e28a02f1e1480ac7e10fa1404e3de8716a0231c5c3de87e6a01f0294051801500be040a806c1c10bce0712805c0dd01e5402602787330d831eec360500784fa18dc07282dca00b0cf41be5003805e07840bd81a085670b2417e42a985521884159500181c2037c31b4fff84e60c527fec1010cca040a7fdc27105b93db63318f6c9ff318a431a84ae892f123c24b86369fef0e641ca8e8e9feb00b4095806a9fe714ac2b085bc9fe305ec0cf4fef8c920ab21a1c04306860eec1bd4fed8302082a20dc41b1cb20e041bf8413067a0fda72cc39b073a0fda20dc41b1ed539561dd85bc9c97392c72c81cd1ca9392e0e981d91c9539360ee81d91c993fae02081e500d53fa61df85bc894f129c25086369fcf010c1d0806a9fcb0bf432482b09fc705040a382b08deb1f3c37a4fdf83c23f7a7f0c12f02e93f7e020817b03891d463e687509fbb1a2439b873f0d721ad43e8878d1fb7133c26886091fb3163c34e4fd78c2a134a7eac68b0ca61aa27e9cfcf0d3a3f463e886b90e6e1efc181859b0c2d3f3e2c585910c2e0c0c7e6c7c30f961cea7e5c05f09913f261b18fc788a612f42444fc58fc21cda7e1cfa50a2d3f063f087929f7f1ac43f14f6f9ede139a7dec4350a393eee34585db03fa1a9c7cb83069f27148c32185c31f253ee617383329f6f09cc15844838a4613dc2e0835109060a1c29c4fb58f0a11541a886b90ede11f27d9c4bd0a2d3ec629485469f5f199431b4fad8d220efc2724fab8d1617641db86a10c1e13327c6c6911f193ea61298fa78fd60cd43a5c6b70e950c2e09e830a9f4b3dfc3c94fa38d3616441814fa186aa00827cfc69108b6140c1e284de9f3b1a4422d8503078a139a7cdc63f0b8e1a5a18bc693062d0c6634983189f331a2c35286a70c0e162434b4f91860a182c7c84f978fc61ce63ea87389f2b09941814f93831e14e27c8c3070b221a5a7c7c68b0f0a1e1c35c86b10fa21f8c34a85890d413e361e2845b09cd3e2e34585db03f21a8c2cf87e30f6f1f543db4f898d1a115427984cc9f0f0cf41cd864706b93e16346813d060d3e0e12985db06621a8c7c0c7451eff1f843ef4f7d8b8e1a6a7bdc6530d493de635a87e89eef139431a831a9eeb13dc23e4f738b7a08041028f7189ca3dbe230846300413db629585e7037e15aa7b5c34307053da61d983690811) (ReplayFast.packedGroup 6 0xc6a8a0c1ef05f944fe125824d0402071289ec1d30d7d44ee1018314a2731d043c3513784ca0c12835c5c120d544d63f1902f0f3944ce2e3869ca26340bc3588f6e9eeb0d4425e84530c823dd2897c4ed076a1eea88bc4ed222d44b67e0851aa25714d4894c47d224f1dd43d2512589f6448e2e2869c8f9710d43e55121a02e1a7288fc0c30145447635a8516a237116427a9117876a133288ac16f0a3542fe22a90b1876e1332851c47d0ee21e2284dc0bf00d5422e2e284fb0d29421e25884af08be0402835c3510a6940ce0f4819ca03f1dec244500f8182028a7ecc1f90b3d10a62d784289fa70cf41bf4fcf8f1a13323cec3b50f393e8e34590a29f2b00ec88b4089804602227c8c68921613e0e34790869efb1a247e94f7b8d123e8a241c64309053dde01e91149edf1a247ec4f698d223dba2c6c58d1f9d1f863448f908fab1a2c7c146b38bb61aca20dc04308351f363498f7686171a3c18547cb8baa3da22abc5250aad1f2634990be8f8f1a3c7ca45558a4a15523e2c04121351efe0f790328f7b1a3c84547bb8d1a41aa3d9c6891ef90ace09282b28f6300fc80747af8d163dea3cec68d203d0c1e34783068a6b148c29a40ed804a03b20c9c02703250646013819086a700a41a940878046021a041c02301050216011808481f700dc07d4095806a02520d6c039035906be01c81ae835700e40d541b3807206ca0cac027032906c601c81b086db00ec1b6436f80760dba1b5c03b06d50dc601d83708d4b1a2c35247098faa1c22361c7e10d851dde3f087768ddb1f8437640078f76001a380c7bb0e011be63dd86f88d9b1eec36647558f761d52356c7c90d591d3e3e487ae8e9b1f243a746e38f921b8a36cc7c90db11cae3a6872a8e231d3438846f38e9a1bca3bfc79d0efd1dd63ce87748ebb1e743ae46f18f3a1bc22cfc7bd0b3d1c9e3e587268ee31f2c3b847a18f961e823a1c7430f651db63a1876c8eb31d0c3ac47918f221ec2390c7910e411c0e3c887028df71e4437d46ab8f9a1aaa37ec7cd0df9185e3e386168d8b1f1430b46c38f7e185a027c6c5009d1af6361804e8d771af402746af8d76013a003c6af000d1ab635680068e831d043a687eb0d411e1e09e83050c2a1a2c183859d0c22165c35087e30faa1e1c26a50458d164112181c68f06050c16347830486131a3c184469d8d121a72268c68d09a1135634684d4899b1a3426644cf8d1a133a269c68d09a514de29185368a73148c29c5105807a441280cc03f2031418601e9060a17714ac85d50f1888a43c2842c04321093ff601f8ffca01b010480650378a5240da805c02d201540160219004a23317648104fff8d263ffa7f8c1e11fe1070602081c0838701040e141c5808207120e4c04103910dfe021837e8707010c1c1437d80860df21bdc04306f50e0602183809ed7010c7b541c78082071a0cfc02f033d138e34884e289c31a44270431d8d260c72273c69109cd137e34884de89cb1a4427241878a5e061a1a4c52d0691028601e80a0814b00f4052456b8a5615aa081c03f0205041601f8104821300fc0844107807e041a051c03d0145027601e809c813f00f404f408f8056023a079c02d01e5040601f81008a9314a42a4454d8a5215322b4c52b0ad1159e29585668acb14ac2b245638a56158a0cec02f0339069601781a4834300bc0d041a3805e068a1adc03106b50d66018835886bf00c41af435d80620d721b0c03106c10c56349831486371a4c18d4f9b8d123e6a2a5c5290a95153e294854ea20f00f488350fd8d1243f22a3c5cb0a8d417e348905ea06b010481a4f8780623e1a355c6ab000d445e1c48440a22b027403d911380fa16f2888c04f01da1b5c35e434586fe14b41a28636a21f18dc0739108a21b16d410482070c6e442e22e845f004144262da85b300fe408a7bcceb71d9e0ae46ed4765802a11922abc5d30aad1aa634585d908161aa47bc8764a20f030c208910580fa027a881c2030646092a880c03d0082092286bc52b037e435a87fc5c3031e086287ec68d0d162c9a83ac65d0bc214ac2be9074a1f7010c25850f98a46149459a50f7876610d420550f58c9e194458950ed85ee43b2877c0fd21dd43ce74085331ca143c62f083bb085943be26384b0a1db0bd40354e539ca635f41438e669aeb35dc67a84071ae9368e6d28cf7080e368a738cd431e66101c7964e1b9ce234942038e729a4f349c6e281671c25373670d8dcd02ce34b2875c1fb20361e8e3a0874d0f4541967bf879e8fbf14942eb86570fbd1f4e83287d28fbf06a42ab47378d121f7a35cc6b90e6d43a631d85bf0a461a243cf87230fa214e414684790d39439e31d85bf0d2f1a2434b50e58a56435a386c7bd0e19438e1db8f88a1c300b401790df97162fdc1438c34a1bb094c5f950db863e00b401786491f6d43667c083328d331a2434c4f9583fa3e5286bc57d0cb642ea80ac5c7219d1f7e34b90150fbd435686a8f128ec71ef43b150d58a663c1a869c16f066543463ee874b0661433e344903d0d2d433624886368e53063c39450c7831e431a865c8632187192486150c98d1e07f418147a38fd640ea394c5c30a46190c13182e70a6e0a243d187bd0e51431e32185230b86094c0fc8537043243163d087cb0e1542de12990b68577098c17382ba9f9b3f3430b50c3805a)) (q (ReplayFast.packedGroup 6 0x490e7cb8302a48307a40d0523f83d6067a91ec26305ce0a2291dc65f05b546d627791b4a47318f491bc4f90d3148d60658fe0a4670e5428a80b9088148c603a808e808f178422285cd008e42ca917c099065548ae27c84f31631129e22d84b286e73f343e341818c220c0a023c5e1088a0eec0c0842d0b9a011c1ab4181808e173422285e10d0218141ab84450bc217343408605008e0eec910842b008619dc3358181094e1a4c915832b06e609748768328894f010c0f783bb0b7a08ac917832d0582129c1a2418183de4394918822f03820c9c0c086930b7948c616582c7217548be031825ea43f02b40558e5c9b0302e40578d208e9f009401480271b0106c60e781b0866f0b1c11f832c808f1a0419b84450b9a178430285290a5a0eec9178047246112861ca8c8e808f100c295921f245e128491a81ef0a5214bc1e680c7033e48cc01c8fe1008e2df45f78c8f180a02bc08e8395004e48e2023c0390732074c2ba874f0f221dac0238be317fe2dd408e802701561af2023c43f0092011c91b523397e2305460e8b6903b20e549195239839a424291bd091015e02e45b35235879a322460b8c9703a60e5c5bb9233815e10fc3b5874f0ae948c61fd839b06b91286312862b0a560eec21080c1094148be0f783bb20ce10aa19bc4450b9a0eec2f0833708561a0430281ef20cd48b663f8c170aa6325a859c6810c090d5e060823321663dda19bc4450b9a178419b868106ae1812915c691216614242164357877615442428e5907ee0d5c27f8508a4530b2408352278d7a1e442bb435783de0eec1ab52258b8e18f434b52239cc23bc428a8eec894308cc2508e5907f63f4e03a809c9cb30e6c7e944a183de010c1dd922106e601ac09284b30c3e18d431884a0943305dc0c844a1894e0d5e833842c866f010c2a884450b9a0eec91085e105ca1a0433b860504a239641ab84a121da0dcc19b44a18776173422285e100c60304063825d085a0fec7e9833d09410d5e72c82f7088a17842e6860503de010c1dd922106ae0ddc1b9806b0182031c12e842d07f61286250832b04ce14a41ae441b8c7e28621abc551088a17842e6860503de0b941ab82510aa20eec833842d083613a491143579f620d5c7e950678466030412f4e59888a17842e6860504a20eec172906706ae0dcc72c84e9066e488e868869f21ce171c4b74337962e2c2481d87eb0e9605bc19b5067865a08ac19483bb0d2616f4296852906ba0eec1fb83fb02a6419a910c03100560fea90fc2c7045e469a7d7c31f1f5d48762ec8435243705bc90cc6a7230b3e9428e50678d26080c2f4906706353ebe1398faf06360c5c32f91849f5f1a4c1398649063616d431b42678d2609e47d7418b84ce062c146509ba136092a90bc123020d485605f80a2a42717940de856aa4131a4c90452118bb61a82692c1671a49480625e9201096d483e25e851aa41b17048ec520b8c821f0a904c2732391481e07c8659057947e613c832323f1481632886a4a407171434f52018a361ddc3c951ff8c1e165426651fd8ca645b215ec2e704c60af28fdc1f9044d47e6101831ca3ef0bcc8f151f58fd21f6c8f9c6a70d4a1624303869c8fc304f43f051f184f218da8f3c78f0f1a41e43f491e6a3df179433083790ac547b60c786430a6d47ae09e91cea3d304f48f3c6a70d4a165c3088308a3cb176c35351e384e23fba8f0c6730ac5477e31e8698a3bb09c417982aaa3b7063c14451d986a214e28ebc31f23ab09cc8c391b69fff0c7c7ff51b7863e46da8e9c273221a3ffa8e8c3b70bba10328e7c455099d0c2e134830aa39b40fc2de51cb8d3a1c6c35251c9a21a0c6a8e3c6610c6d45fe2f2917ea38b192c7d851c38b321332899c63f2265470603a8020a37f098c31f91b89fab17647ea51bd8b8a44828ddc12102010c2e3c7878d20f21fa418585971fa91f7e0d482248f4f1e9c3ef51b98a4a195c3e151b784e60c5a8dac79b0d493f662ee8fd8a367082418c51b1827a0c242ce9068a2b318fc34c4227812617741134deb82c237aa245d159091546be07c8659096f114c25b51ad824e041a8d5c0c507f546a63958616a34f07940e351a584a60cc28d1c273055946861df84e2a33f1f447bf90449c0338040b28d52a33b048c080519b88b6139a7e4c6511f9146662e291210f39465e2e7835ca32b17a42de51938ca212f48c8c6a51f4a146a8c7c3bf09fe13928c6c2730c6d462e31e84bd0d3246263e9851aa30f0c6c8c2c20306594246848843ea30716fc31d869ca30301ec052516d88aa45b28b1c65b22c545fe1bc8426a2e718f432884bd22e6146a8bec63722f70d041ac51798b8e1a5a839d0730d3945de32287c2a2db18f42798f8fa2623e3c26687e322d945d67cb86a4a2e71e543c986b11efe45c634e85890d4145be7bf84cd22db1654350516b8b2a1a9a8b1c57b206f158c2b485a10bce40dc8b181c0a2d31c6c34b51678d3a1f447bf86a6a2cb05fc0ce516382f615228b0c33d06f5457e27d9125086a447688e87daa2bb0584245515b8b8212f4320845309ee0d4423e83dd0eb61dca8acc77f0d89455e3ed869ca2ab04ac17e5153a05e13328a8c64905f9453e31e9124a29b3ddc21543578b9e0d5c7d8514b8d16099435091498f821f8a8a3c1250201451627784bd20df44c48375143863e) (ReplayFast.packedGroup 6 0x4e0e76f81d327033adc1638ed0a6fb0bcc6108c23054e36240e5801b034215049bad3751da54dde0b08e5aa6eb1a147f2c4751db114fe0e58c21184614fc7f28ecf059a0b3c75b81d3039a3b7c9ba8ea09fcb14fc9bb8c21184607440eb81df1d6e3a8476f82d726f914fe0e5853f1d9e04947f282fca6ff003c00483a3213114fe0eb8ea103be3b7c6108c230396006c0e88eb7038a157494186490a7d4df629f9282a6f719f4941537781ba3f940718fee9fcb4df476f9377039630846118fe5059a198c75b9375039a3a827f2d37701ca30846118fe51d6e07349bd8ea09fcb04949be8edf26ee037407181cb1842308c2ae93751fc94df69bb80e51842308c0ec81df1d423b3c9bdc65b05254dde0e5801b26ee3b7c0e981df1d6e4c6476753779842308c9bb864925054de604f8d36a6ef037407186190cde0ab29bac0e500364a0c149925ea6e7071475b537182c6389a9b7c47506b23b4a9b6c33d07360d629b5c3a509914d9e0a293671db54da605a83d301094d9e0a08cc91c4e02d41ea936580e202129b1c38906d54d860f9806aa6bf04c49aec0bf02e94d6e0a08cc8a6b30b349abc1e505f94d569418102a6a70e7c1bd535181ba040a165c2cb058218da7f3c1ed1fcd4d3e0e881cd1d9e0a7c750526580764992150c009001e01aa149c2a1052618da9a6c33f06b54d2e1f98358a693197432d837ea68f03cc14a82a30c6d4d162f2856480f301dc03c85bca4af0e9c92b52c783c24b1a9a1c33b0aa60db29a0c02b018a01aa99fc411083216f299ec1fb0d45429e1a0835e958f4cf485384f9158d4cf627990a6846f107421185bc845b08b411b85bc87cb03241f28079011d400e06b828701d9021e1088086843f017c03385cd089d085e10b8591043d14fe29f9002a677049c24c8102a67300e41c685530d7a1c0e38181ae8947128c0728102a66f10841bd4fcb80c63f2a99ac1c32667005c04e5331839a05dc0c9532f889e4cb62e683fea65708c40e1801701411bee1d186fa97272e142a98b92a653121c5db532798420cbc61a532598c6145462f532385e64bea990c03f00824932959c45525652dd60558b74a63f2e0408c8be4a63b1b2c0b886bea61b039c8115309a61231ec1c78c8ea1834c348608c04a637047408a8b96a6330b340e25317817a3f4a98ac0b1262701c404152418a5214bc9205311817602b45ba530f989e1454628530d83b2074c5f8530b8052009c5fd5309872e0e4c6385307816202e45ab530587e60d7a981c29f25f52da601c803516d14c069808c33039e3072980c1dd03a6301a974c39f25d14bfe5c6847518b54bf61c486baa5f714a429792d6a5f33f1439152f78a662f7a5d7c03b006e2eba97ac6250c6214ac29684b50966104c1be52f38a5214bc0f681a0a25717041a8912aa5e311d45f252ef882e4942976c5290a5a0d72973d2e717a54bae3c886bca5d314ac296849506fd4b9e2a98be0a5cb0fa41d1835aa5c730145cf828718910c163f1873906094b86624832f18654b7e5fa853318714b765f38c41065e30ba96dc1c5048d4b6631286330a5614bc032813303860b7a96bc1eb03414b56321853305114b4e5eb8bd1050e2e02968c78f20f20c12967d0a121720cd2966c5a10b52092a965c33d06b912b625284ad0c6d4b260f281c4a017048480552c782f6067218ac27f040e0c528f0c65b23c218da66dccdb1d56084476e52c58cd619dc31b51ab819a46aa961c4ff1ee140ae31a902aa58316ec10382091ed14afe0f581a4a37b197c16e511ba23613d48de5169a2d21a8295ec18f23514aee82f85bca573048c08152b78c6a135c3dc831ca56b1a7480b90b0a5671e1485852b1824a041a815c4e7079640aa957c45b095d4ab632f91f0a5570d2c29a51f18d2647c2954cf7f20754a9e0f4825e8e3b0774059808304b21b2438e52a58d42165c18151a9a47a098c8d447a5a16a1e2a3aec75d0f494a8e1d38360a54307ec922529f84e218da94ec1fb06054a6e0bd81c0a53318a4155529782624a560668174a52709dc07782aca523189c3434ffb8cbe0bcc7fd528f825a1322946c45b231d474e34991d2a51713e434f5289a51213ac27c8978a51325d427989808cf3038c072866d8cf219b431b5287850e0642942c105250703940718636837708040dd92818bce091a93fc01b002e02fc091809d0372040293bd2770d5d4976093925ca4fb16842d783fa880310042d383f8a4f709fc103831aa4f3154c0d683710e0b1d643824e5586ba0d642e78e54a4ef1bf40d58221013949d601180b50d5d14ee1d384110b7a14ec1f5835a8ab7156c24d837e8dcf192c2a7442f8eb21b9a214c429085d49ce01d80371bf549c635e872104b149be0348065099149b60988174a4d716842d783fca4d3019c0ba52678e8a0cca932c38d0d7d498e31f8696a47709c491d43f18cc6179c0df856485c30f941f885bc85b30b8431482d8a4c3046406a848701f548c605e9230854f07b400d9001054e497e29f81a0a4bb1274081525b8c8e152292cc2cf058a18da92bc54106b91bee1f483588dbb1bec36e5255867a39642bd835ca4a701bc04a453d8a7a0d72928c075017a027a351cf7f1f8a1a8a927c7470e8a1ce47bf86a2a49b18cc31282dea4971a3c92392498b3e1cf43f386a2a48f183430992458d42))) (q (q (ReplayFast.packedGroup 6 0x59c15a8d3726e6027c20183708cdf03746ed8487070a018c00a833b0aba1d4433c836a8abb1b1c9b342d3801204a4169937f1db23b4c23681451db500268888f95024619bc76c8d8908ea3b4c004803b006a3b5469b839b017e0a82004cd8901a644443378ed926ea157476f83990526002401286c10db603b4142801b033a3a841438ecf05663b427cac0092222157476f866f1db24dd46c48e5b271e3b5c9c88515004a0a4c00a926500c60e6c76a86791f2949962388edb0a2a389c1cc8025052600749b7867b079a332403880850d961b3c932876d1daa10f4201837b09523b729c7c1551b1219bc76c938f27214e6e05c80ab01623b5c69b92ef199100260539111001e00249cd806b0246396c05c80ab01623b5c69b8cc925de3b729cdc0a700ce4e6c76b80b927394e6e0338015273633240538edd25de34dc055939d82ea396a9cdc0a7015234dc04f937d882e3b72153c47508e23b4c76d839b26da19ec1f482a71991497e1ce841506f544463378ed91b124e446ed855d1dbe19bc76c839926ea362492f91111cb60e649be925f006e4e6a9bed25f006e009414983a31dae02e49be539b88e23b6c1cc8025052600749b7867b07d2332476b80b126fb14543c1c6c10f06130a92fc037004a0a4c00e8485090e3b7476a839b06f64df420184130d7e3b5c3b584bd26de0f3421e51118cde3b646c49111199205242388edaa22344446ed855d1dbe19bc76c93751b123b541cd8399004a0a4c00e936f06ba14c492f84711dae49d61f48edaa4bf00dc05a9226a223376c01b855d1dbe19bc76c839926ea3624149801d2222498436f84711db6052466492751dae0e8c1f4936ea22336242ae8edf26ea19bc76c8ddb006e0e64012829300360ad49b991111992497c69b938f1dae101c057837127331d64027538f803a0e8c1f68358a4bf006c2ae8edf056a4dcc3378ed907324dd46c480d3271e3de492f82fd050a494407684030daa1d441b8538f856a15741b1801b201a07142b186290c4e039a888c01b0aba3b7c15a93731bb619bc76c93751b1244440e0938f015234dc9c9c23f1da14e3e01b938f0732009414980150d5e1d441b88403270b4e149bc5111856a376c01b855d1dbe19bc76c839926ea3624012829301a63de492f937f05fa3b5c14280b522214dce2a8855326e54e3e0128293003a018c05380c5017e49946648d370d964dbc037938d879a02120d0c5310a660684750537d86f6104c99b8ed7015e34da7f2c0c31fc919be3378e5b26fa376c9c4c1611c4d4df66108c23024e3b4476e8499020e0b5433a9282a68319d433492828cdf4dd42ae8edf1b12003c004813105a63b5c9a08ddb26fa3b54337806b017e34dc9c2c1671c4d19be1d2866f1da54df676e839f02621254264534182624d0476a839f26f7127426453419c4e157476f82d31dae04c49ba8d89004a0a4c0078009003a19bc76983a5268201ac66480a700e249943658085079a0d62337c03b1c4e0e5c01282930cde332403880b521524da2337c4790cdd4dd66c4810d0232045c6ed8ed9269e3b3a169c3a905a54d3e6108c23269719c49bd525f824604bc7bc455d8aba362400e867f1db2495e23a84711da63b6c1d3934aa2c711341ad455d8aba33227f2c415013d15762ae8d89004a0a4c00e867f1db2046423a84711da63b6c1d38359079a0fa476b80b5072a1aec364808500e2389a2aec0370aba376a33dc47526de0fcc76946798806101c9bc466f82923b6a2aec01b003a00ec01c855d1daa3adc07f83a10abe0dfa2aec03b00723b549c78eb68a7f34dc9c28edc885f376c6108c230cf10b4e09880cd05410a9e05a8ed6854703ec217836e85270a4c76781df1dbe075c75081d11d6e072c00d8c2118460a8c153855d038a0b4c76842a385263b3c0ef8edf03ae3a840e88eb70396006c00e8c211846362492b8ed30546497c33781c5038609f47f2866d05263b3c0e88eb70a7e376c6108c230c4e401c713823f272919be1498ecf03ae3a840ef8edf0036072c151857b03410a8e14982771fdd0a4e00e866f04ee0a4c1518d890cf60ac492b937485470a4c337827726fa072c00d8c2118460384151934f0c6e3adc2ae81c485273b7c00d937d05264e340e581d31d6e196c0e2466f85264df40e5801b0cf619bc76f81d903a63a8475b81a122c60712337c67b05264df40e5801b003a308461186851db24e249c981c51d6e073475092571da619bc9cbc4751b1119be3379000a7274df48b153898396006c00e8c211846068475081cd1d6e07142ae90011b1211d49c4467b85264df400d86190cf64e360e58edf03a63adc0e2900d0ac50a4e0e5801b27263b7c0ec8ea10526191c32481a08527072c9be801b27263b7c0e98eb7038a196c0ec8ea11842308c800819d1b12072c9be801b27263b7c0e98eb7038a196c0e081d91d424e346108c230526117c71393970d063b629cbd39707364e429cbc53f1bb6072c00e82a106f602649cac1671a6d4e4e9be81cb003600746108c230cde19ec342938f20023b6475b8d89039a3a8492b939188ea3b4a9c6c68127194e3e2af81c4a71b0bec0e5801b1dbe07640ce8ea0a7030fdc563537da6fa3a840e69380a7170fcc9b28cc8a7133b4c9c3c3a706b94df632f937ca7070e841bf537da6fa4e0a9c2c421013d) (ReplayFast.packedGroup 6 0x304995522983ae4a1a90fc3a724a944c62799130a427105c88f51c582424d4250cc1cd1431465e09392d8a31b0bcc91d51618cc6484a89dc0a924a544460f4819ea13302bc90f4d818176360284ac1252451155e32785568aab193c2aa47c583c61f12750c0bd1d4142360f0929aa0a70e6c9655005874a4bb27f8c39b22c13e561cd90049ef300bc7f847418e82406a3a6c2770e993d4e841831a9dbf3f141814edb877e13fc2714ed9a6da158a76bc5890b22491276ac6630ad53b4e0f7908c9d9f0d6c00c808e8a7f0d6429f835c9d6f121c06c80fa9d4301d492885e9013915a633085689cb700dc08986be9cab06748e2819e9c4f01a403185e304bd090610282412225376e2f086050b4e10b26c4c5e9085534de009835c999300c406483ed00d6004c1ad4c238cba12e23aac0c301411d4e1e6936c8e9b09d40104701882e030c227467d8bc20eec27ac5cd0b790f762e283b509ea0f7233dc12321310afe13482bf212a0c0a33cc693231919be2e683bb21e219b6116857381823dda29ec3b307b909361ce837c848b09342d882448a771fac353442f89c6139422d850c87f3465c1fe43ad87f20ff42e792ca86d71f6485a853885a709e489d42a7a0a63672149cd531eb2101c7a941f58bbe158a0d0c12505920402069c35926da0cfc21340099842308c0d08ddb00124d0476c400981a6121433c81a11bb603746c480251c4e00240348293003a07d4337936f08e212f476b83cd1db619ec66480b526ca1b2c36786bf0eda00ec21e83ad1da907d61c582d31da9034e004836b1dbe079c75b803901a63b540fa8ed905a619e40d08ddb01ba36240128e2700d20a4c00e82a724ae4dbc35d8cc9079a0dc6364936486d7034c76a82d30cf206846ed80dd1b120094713800900d20a4c00e836b1db20dc4769842f03c23adc01c82a726de11c435d83cd1db61b249c5442f86e23b4c1b58ed901a63b5416986790342376c06e8d89004a389c00480690526007475082a726de11c41e68edb07e633249b286cb0db21afc80180391d9e079475b437b8b9615221b8c1a11bb60dac76c80dd272d0dae2b680d31daa06846ed80dd1b120024034801d1842308c9a7849d1d9e0dec1bf93490bca4a0c2b28f870c8e19240f08ed31d4214cc1438a0e85a706846ed800900ca01a41698edf07324dec76c42d3803a06846ed80e501c60b4c76b80dd1b1207d43378ed883eb068421740d38342376c07180e51842308c069838b071a3b643368ede81a73b740d08ddb01ba362433c800901a63adc0f08ea103ca3b3c71390030342376c06e8d89004a0a4c01d86790db61b049cd867d1cb5034e0048061052600543808d37013e100c0698ea103da3b7c2a983710eae1e442ba40d38e0234dc0048061002a027c0fa84171dae1d3476784030cf206846ed80dd1b1201a4069801d050e03b436a86db0ea21be429e93311da614c41ae41f58e9a3b3c33c81a11bb603746c48e27001207d40f68ea1200600240fa81ed1d4206846ed80dd1b121d3476782870e0234dc0308015013e02742f4840306c601a400e8c2118461b5436d87510df20dac998833b0a623b4c768835b047a0eec29d842683eb1d343808d370012018400a809f0806069c33c81a11bb603746c4829301a6006c76f81f50aa60dc43a987570dae1e4407682850ae614c40d1474d8e0234dc00a800900c20274110809f08060a4c0f581f31d423b7c0bb92788e0319f49b88e5a8cfb157400446798342376c06e8d891842308c08c81171db24d2c76741ab813e0274201822124f106860d08485001201a403281ab09923b62338c37b268a0dfa0d5c1ab1c4d156e037855a8357068476e84871daa00740048069090a4cdc9ca41a18342389c0b381ab26fa34da337c00900d2007423a847126de49d4769455d80ca01840ba455b815202120d0ced70342043408881131b123b3c76c8c23184219ba29fc5cf0a91068671381a103570024030801502ce4de20d0c40303423b4c713800900c201a400a801d1842308c0b38d371dba3b4404e84250ce106860d58e27006e0a4c069802903421b942ad80fa835706ac6c493891cb602d49ad453d86764d8a0d5c1ab0012018400a93848357009401b8009052600742ae86f9035606843608ed3072e3b7c0f381ed03e63adc7508ecf02ee0a1c0c98531270d06ae713855d0eaa1c0420180af1a6e013400480610526005429f809d1da23b54110823f0a7a4d8c75b8005035515769c48e5b001201840348015003a308461186e50aba02d40578cc91a6e02740a485e91db611e47698ed10ce308f472a455d81a603ec20180251c4e156e01b800900c20a4c00a81670a7e34dc76a809d07124e6429ec0f506e24e4c75b8f790aa607cc76f41a180520e3c3604009801203747138ddb03424dda1d6c40306f50d4e1cf806a85a70e141cb83891dbe3b546108c23071e0e5476983531db10686004812903420b4c15043538a7a156c31b42d39c4e03746ed80bf272906861698ed70012006c1c2855d1db20eb41cf83a51dbe3b54769833b01de05140a093671db6332436583d50e9a06841a9466f8ce219f4800455d80c6002406e8ddb1c4e00542ae8ed50a7f059c29f455d801203746ed8113070a018c1698ed71c4e034c00a801b090e19bc76983a71dbe15743a886df01f6)) (q (ReplayFast.packedGroup 6 0x1522a27ced722d1471e29591c695a32ca41a88ad0a89b177c33085790ac54ef613993bca88f003ca23517181c60422836d0a120da1a72839d1710b16164c839544b8b5e0922a24c7270511501e2e6803100565014a03544780a603caa22c1ef1fe9510e1bb8348a38f116c8e3544183f61d023bed283021115662ac877c8bbb07f42ee507fa0fe470c3f285930f8550fe0fd922520da0c0aa1ec68f03f64e461d99390a2e31a243e087c30fc608563eb9170841f083c10a859ea3871a3435087e523861f8aa1dcf7905bd4be613281fb031e0c2497c828ca48b176c0fe9244a873116c13354378f861e2426654359f8a1e7a3dac73924e917762ee83b30f6950262f186910b9a502280fd01f0fc950ce2e58fb0a86306e416d542f8c6a09f41e484e688ff1f5c3b8847ea85b0d541a4542b8796139aa14c5d90d410ebe1af83aea477078c91d5427817e027a891c4fd224509f613d827ca84b0cfc85384e6a4971764a08454f8b92492a2a4c54f0a91508e14b86368c271ce430987168fbf07e412987dea8433dfc383541f8b761392a0ec02f005a0ac2925c5d90766492a8d2cfdb234944d689a86a4a3f7094c8fd4ed98bbe3b62813d0270f393b662bc8ed91f61479e09e91e7099d506e3c6879ca3871f0c81791c2a833178422286048c2f1a2c30b532b9dae4caaa0bd03b160d3dce82f8f72a82b198c85d52a58bb65052923cfbf2161185e2cd86170f8641e43f292a48b37166c92354158bb226daa09c5e3209d50462e39168a81f0e9c97653b783c6097a9d6c525076e4eb222fc4b3096218b4318845f08ba010c9db52c3863e4b0aa06c7390d1e099430987c0a817114c2c65409877e13fc8c7905f08c2118c9dbd3b70b79501e02e80310056015c9979220a73b1734222939ca80b11141dd83fa9f070edc09e8f82a8070e8c1b054018b8a2b3a775c5131dd544b6275912d27f94ffe0b78334a7fb13ac85f42f184e203c417882aca3d713ac88a8795205e47aa9b9c3a506c11e1627b87848e931d248694785886a1e143ce454f806200bc2a74549a6e615227e0d1151f821e729fdc3bf07f94aee348820325754fe609580f2a74f171c8bc825303f24e9c3ec53f79f8a49d2395c6990e561f729fac5e306594fce31686310cf94fc6332910ca7df258c12989b4a7db094430253eb84420cb29f4c4fd09e62b327e8d17920da49d22c6c68904d219642c68fd10d2d4f9e2d986369efb09a431e8f7ca33318f42799198a7cb19743248273221a450a13bc27504ed4f8e1a8856d08fa12ec9ed53e18e9a18da9a8c64904e20bcc7fd82af01e24d429d1c4532745184e2cd861306054f7e1e284e29efb114c7be53dd8d561b1a253c65d094d4f6e32f864905e61a1a268c4f309a14f6627991cea523187c94853d7872e1afa9eac3510a794f4e25d9096a7a3080c8a1c27322853ffe1968ffea5ff4bfc631478387221e0a9e7c65b0ac5188631086290d0d4f368369178a797059c6aa53c98c7a13cc9e48698a01340241774f7d8cb23df22b5c041008615aa9e4c7d11f8a41242798fd6a78f01a40e153c582f60b7a9e1c17b03854f0606b80eca77f00940148480a77b192c8e453bb8e7e1e349dcc13d27113e160fd8f84a74714949d1502d84f640b2840d081226d4ede10282010041449e8938538a76b1a3c13490a10cb23f328eec64923b94ece3359256a76303a423f430783fa0c1a152c15b054a055a748c4751d211b1623e87750d894ebe22d8636a75b17543da427d84fa00829d5c5e9078a16f29d4c35d080133562f4842699a733541e88cd2a74f1c3410d53a5a462055a9d1c6550f854e8639e8fc520261d141128331034e0b9416d539f874a0d629bdc4f126f50eb6200839b07591b9e046808b013915263738549074e0d629cec3bb07f93bfe72a854a99af3bfc1e98cd6a737169c3024fe98b9a3fa29ccc66121754e5e032805f04bd4e56063808ea72740bc38a53918b92167a9c7c1ef04bd4e2e74b84711d2535066f281651a814e2622a83b709a94e161018318a6ff4b04815831a9f43192c7d04d9988f236629bdc45526f54df632e84b2a6f70ed426953798b4216bc1fb433f867e0d7a9bbc3a506b94dd632d85649f43173c7d88fa10a914dce0cc802085a70c8c1695371867e0d628c3d187062d4dbe2a4854d07360cf42e78358a6cf04b4079514d8b6216d42dd914ca6c7049c0815281837e4a029adc34708c9414682885bb09c54d3e1239061049d3fe67fc901909714a66960902b06393e860cc8fa08ab31ea42ac5153a04211648a987e28c33186494c534b824a040a9a3c6531efe3f143508597203540b610081b9030d13862df863b0a6d09de31a8277205a139a26fc4df09c2138c23183cb0041137e23083c909bd4d1693d819ea6871ae493a533984a607e487f533783fa439c836901aa6571a5c3e88fc50ca6406c2cb91689dbf1f442cb8edea5b304f435386a50b2e16543078f82a5971a5c94dc71b0f5d4a1e7cd871b23c949e613c831aa4eb099494e51c98d2647227d1c5251f4549960e99338a4af04ac9a351e18a564782837c4eb20dd48ce08e9232a31713e48c5510d8d2644321a2c04306891d063298740a4ab135c7b852478b26491a75bc1131d6d33261d18cc88cf700fc33d5003822e400a043c0b3010d494e1c99342a477) (ReplayFast.packedGroup 6 0x59c5be5463a8c614d2144c265051154765c38475184d546e0a483f6aa3305bc59655178c4a18cc119823105b554569938bd8aa2714a42979110aa2318cc2da831aa8df07ec132832f28de43faa87c5290a5e5372a86cc030a6631d2a0ec5b30a52168c29683a327ef0ff41af50a997be2d4c5e180b1022a42a2391d3f70e45426e2d585b5213640d2612cc37184a0cbc5ed4ed58bca0de476a51d38c9250748e951038bc6440a847c0cb271d39861d4908e9ca3394473082111985405e80b9238aa17193c92343a7874e034aa84c29d05f9541e2c2858700d554167ae8d55080e3d52611c043007e116c611550380aa014c264505d82ea05bc6e648a98bc2010c01e83bb20b9226e450863d1136226627c88989137226c02180410d321f447bf85830ace2a1481d88a89137226c450804121ca2a142df8899115240ec3f186b1251554060b28e8529ff101c74554fd880e3422a7dc39f0752109aa7cc57d279d52ae2e394aa9fcf00bc7f3507783f241daa7bc653057512e601f804309713fe63148ff88b3f19749d743db845a3dda1e7c3db079e167a8ddc0dd23750d4e0218352a8ef0eec1f6833d08553c7e27b94769e2f190427b85269b273c5c6c984751e3d1ed63da87e28d731f1c35c9338a9eb05bc7dc4f8383fa3e0aa79c1fb0e6f176c39b44d58ca213528d9d1b3013953c60b18d42a9df0e741bf54ed8c161a5a15fc0f9057d4f8632486910b660f2c9f042b1828a0ac29f3c69127ce139aa75c4530ca2185a81bc46108c6169c81b517788aa45daa74c08b07fd539e89190af241953963ec90b523d9538e0fd87378e6e538c3059242a9c71a843038736a9c31e343f4878f29bf41e40c054dd83da067aa6dc27f040e0c72a6ccfb91fb73f6c7cd50718bb6416ca6887450c0e41c2a6bc3bd2925535669f8e6902ca378aa69c211168d4ebe34893aea89f185430786091dbf3b5ca278edf0d2d51c6324802f005a0aba7dbc649252603bc91f8fb6a06f0f2c1df85488acb15e481b94710ac93c5607c92009b23364423c8f14a8e70eeca3950b9a14242e486954d1a2f23f6c82d54cf817649c28e8c09323a242fa7ecc5231fb151ae2e0906b09ee51aa2eec68f0bb953360be820aa99747ac55b54c7a98e0fdaa64c5bf2569531e0a983faa98b41e418154bfa97e41aa467c8cf0a39530e0608231276d233e3e9918287e3233c1f88878a73306f49cc54c189e6460aa5fd0af224552f62748f9ea977178421354b9843a02cc10c54b7a96e147405b80b1043552de05d80b5043545be824916ea96b4ff4a14cfbf28513f662e18fd8a9670ddc213541fa83e450aa58c9c707e2297aa57cf7f030152b62df928aa8d71d74a3554ab83f21c5aa54d03b15094586995837922fe458407f903ea94f13cc7c4878d23e9060635386a50b2e0602934c06324d11b9e22283bb0bc243c421386e720a65012a51c4532945529622a835109e2120286ad0d51d51528e25e847ca4931a2c2ec83b324911be637c87328ab315642464fcd8d1609a47e6901aa30b05bc8c254a186a23d2a83fc65320fd527e328916ca93b193c8b652b588aa13cc95a448b8d1e09a407c86590915526e22a84eb25691a6e0b7869a8d8b194c36251a5a34a45e2a4cc5e31fd1525e1e284e68fc31f6c3f054958fa61a628e8c78b0ec647429f6c43327d9524e2e69412a91b1a84975c71b247146460b7915ba31248e2770ce751dc244569cb907c9547063c5514ab5886a0ecc8ad4ab3a5d615d2542ca8515652aa60b7919095471e743d2920c953713ac88a4a8f89fe3e7a542d49315362aa45478a8524721f448248f7f291a2a8c7c485950d4e2ad2a46c4ff1f3e5232a49caa9292305bc8c54a8fa2461f448248a8f0f3a2a8aa47c427236b0e7c1bf4a8fa2461f6c35a84fd236a2a3c554816f241e3e7454d51b59552455e0b78fbca04b1974343479b8f3640948da86a70f1a181c2c49156a91b2a3c8228ab4a6c30eac9b04fb3886a3ecaa3acfcb28e9522e13186450f81522635391310fc5521e2848426a90b03042b985e10145520e08381010cba4a0aa40c3a5006200f40608ed28937126c214547f877611141fb547d81e60552a24d133031e51243eb5195840646529d6d3ad0fa151ee27090af230542a68549314a79b4f348505479876a167a9d6c68d2759504e3499412a3b319048ec53ab8d224eaa7f4c6911fd1471e34891c6a41b190490651238c7a448aa02c5cd280941ae320906aa3db170c8f65277807249da0d5c1d3035551de2e0946aa8eb0ea42275473888a109a836c5c720d951c6846936e8f7740bc3dd546b86a251aaa37c6b9060551b602f844ea8d710d429e546989ee2b6a38cd07b0e31519e563851aa8cb05bc28f532b8cc24caaa31d0af0d39518619e835aa8bf1784215545d88661812a2dc4f712c151662ec9390a55718141fb856d255547362f091cca8af1bd43d6507f84d21a3c275845520fd491e9239428a8ab48c49ca83c708594b663c38f9725b1514e350903b0bb22bea26ad0790fd61cfc3c684590d42165426a54518bc60922995c3790971192e2ed864a8d8b09a499542a7854e3ce2361c6610bce1592325c5d91379159e2ef85668a4f148c1a886c484d7149c13586c28b9f022c1e083fc8243173c814864b0041041609081048c970d541fb45498c96)))) (q (q (q (ReplayFast.packedGroup 6 0xabca8a85290a560c8484d891d17422f545f98b87050e30945168a3114660c8c8738b4513361f640b185d7202641da84dc6330c3a0abc4a292d302de260a5ddd51502a2053482f8bbb1877440c4c64bbba5ba16cc2d1891d174230cc5a585fd07fa30ac1ea93e915b52e8619794d317a12d965d08b6502ca2ee20e1c1e703852d165dd8bbf04222d12614c7d71f352ac61478ab1055a4c8431286330c3a30a41909471055e03bc0a691092a2e4272614d1f9217a493449582ad26420a3c2da8633063e0c7461d825f20ce031c88480dd0bfe30a261dc1f1201630a65f792e3181305bc5134b7d8c6618741908143055d2ac62ff8c58925724ac926812320f924ae4958ab1264218943198b7d05ba048c0ba806300c2015c84d4b7d92562ac415685b50c3a18cc1559321051e0b4418d832b047e2df42fe8c0921c221a2604c5a30b6618c46048141028a13941fe8c1f958e314a604c61d0c660aac31286310c56437c073910f1466408c04581492a62314a558c6250b5616d431982db05be048c0ba80bf04920c6c195492b855a24ac2da86330c3a2ac40a182af2a512ac6319861d02860abc19083230aba40d2495d3210c4a16cc31985a305be048c0ba8057019a02fc062814b20be44241fe80ff0a122b1c64c491d983e2fd41088b4c908b14a4a9685291f361f445fb8fc5031e49d455842ad855a16ac2d1950f2a261812156c743252e0ab23a1c6250c3a17f434342ad851e0ab42fe860325c10ab62fe8bee851f1894295861d0ada0ab414786870976211448e843321ba1d0c4958b3121ce1f6c35a851e925718742b686250d0e1d0c1d486250c6614a4297819f1ef2018403282df220205d49734743831218942b6861d0d0e0ea4301863b0b7e439c3ec90b50a7200a41c986250c6614a4295852f033e3de40e582df2202301c495857516621d0c0b98171009d301e604832f1852154c6034c099812154c61d50dd8c4a18742b6828f123a1a1c94b90dca207260c4bd84ef25b94376312861d0ada0a3c48e8603108a1a1c80292df25ee0cbc6c4cbf30a66309a48ec8450c4a18742b6828f0d0e16ac2d18605249a049c48e91012a2640142d585a30ada181499085b30c6614ac29790dd03c6070c12e951700d63624a3888692442244440e88db031e230421a8bfea1bb4b7c2b69309056a41f486e51018a5614b424e837e923b18942b6828f0c3a1a1c2d585a30c0a49340938845056a14ac297806300d20e141d2839f123a1f140ba951325be43760ef930b25ee046c5f8803921ba2ffc5fe80b90aa62aca86ec53302ee31c463780b924c92fc65f8853318212476294852f033e2fe42998c5a908b0ab414785290c4a18742b68b2d125e248448e86870b56168c422860504a226243d987dd0e9643741cb8335066202e40b881df244d43762b68c3d1916077c8029309189e052c5f1817302e2489a497c5292a3d211614782ad0c7a0ce6312856d0c3a1a1c2948b2d2a3210cc29484bb0a3e1e54358917913110a3e2b685a30b560ce434182f326460ab48b1863b0b7e181417290e70fb21f5c85a8727108a43744978869103a063c600853908ea0a3a86ec03121b924bea97856d0b4616ac19c860505ca0ab442290ed089a54c488148458b5616d4880892f108a094c41051038fb21c34a97856d0b4616ac19c82f32646458c302843305ca0ab48768449019a030c97b9527220605bc4eb8a272672260aa93c16f2a4d54be2b685a30b560ce48b18605055a112ca98952f230554c6274905f27d154be3ec875b0b56168c2b683390c0a112c22383a300c64c8c15691630b7e10cc7f092f702de2bcc9ea8ad4aa4f1f5c39387d90eb616fc5138aad15e62b5413292d50a79458e2b685a30b560ce430282ad0a52247c4918b2d247213e43ed86b52a4e43b4223844b22c5549e2948449089a458e57c915715ad4376294852d0746458c87650d187464bb2497c5290ade248a19cc2f3055a094417283390adf434487343398a5228b44c4863f22f21f743a5951906710ab62b68529167214ac59d85710ade24c449a85ab0b46437451982f327b60ab4a9386052a5e28cc1798b33056a05bc94b8933125e2f545eb8b81022e0bbc39986c104ae2632a97c14302a254baa93c56d126a24c430e90dd14660ab417986332a260abc92680dd029a549a926c6250c6614ac29782dd0f8a4932a93c56d21ba28cc49a8931055a0bcc31986252212545c18f909da986427297bd2f717a10ab69ed82f30c3a18cc294852f05564444319861d055a54549af92930282442286ec5290ada0a1486e952725f654b6a918bf6a61f4c3c5ec5527850a187431286872a4e490486f812d050a4904599907d2a59549e2d585a30c0a4a5ca8a50dd8a520a1430e856d0c4a14bca93868703464372a97cb3320be4b74a95c4eb164d4376a95828521ba0c828cbc4ed164d43765998529064654b4a91898d13be465c83e90dcaa4f549ca95552d8a52548c0b78bd0aa570a142da86332a530c7419055278a522ce42958b3b0d060bdc14292fb0c3a24c449a86250c6218cc31582c9058e54a4a93814702864d74887552982de2ccaa93c5290a5614b45e88bd30a66154c5ef8be107363e54023835aaa4b30141088b60aa472ce4a90c18f1319547e27484ef20be2c8aa74c5b30b4653a25becbb7179e) (ReplayFast.packedGroup 6 0x18745c282ae97fb40143434b9f8c4a15b4044861d0d0e401404485b30b4605440a692dd20be0ffc9f44b939746059c5b34b858b6a16ac2958b8492670ce451985b50b5615dc58a828f0a560c7c4998b859fbe4292499cb15067228cc18f8089051e2df41948c2486730224294852f050a0ce459c81a31266263219cc339170a02241738c48867318945c280890c3a1a1c2d585a30c0a18fc13182e70672439c3eb872725aa401461c433981120ce25c2c28525e615b433f863f04c6022429482e717ea30fc5c289890b7e439c3ec87d7216a1c9c29a847505152e160c7951929b12d56a7290e693b716ac2da8247167e31aa49fc329186d15de2bb8b1516aa0c7c49f852913b6022429781a31266266a5aac57713be14a44ed863b13564f3449f4b3f8a5614bc59bc1e703892c566259511051e0ca2497c329049d15de295852f051e08840e4892f064e30340d48b3b0a560a3c2978221039224bc1938c0d0a5206a459b93370aed24ce173818f17e924be14782210b6a18cc196831c8aef2a140d489aa8943019c03482fc85632e4c5cf4089811214a4296835f0d020a3c605852b05622cec04484a107460e6c3d69005245a0e140318933180a43041e685771fc21bd23d6c92f18f91bd63d68be089434bb404442b181124014044852920a60ac223dc47b07320e5c644447b8942325a158c2b108f60944172852b0a5215bc59b447b81121a042d585a321a21812158c089051e302c340922d08f60ac437a90d1125d1bd61c5803b051e302c3408c05218202242d585b30c6614a42d1852d0c3a10cc30281ef25da019c17e835f079a0ff42bb8fe30f5915de08e85150172243c84942b1851e302c3408089146224bc37a85010b56168c3408089146218140f7828f181624bc976806705fa1bd4274838b00763014860834b0c6614a430e83cd0aee1eb40a582b08aef145405c890f0aed28c6294852d25c924be647855318291bd6602828f18161a042d586330b461874219860503de1bd428a87ad025e052c15882fc8f5b2f4c2a98bee8deb0224294852d0dea1cae1e6835e8deb13fc56a447b811214a429692ed06be0e8c63e847b09fe022497683a318fa14b4294835f08f60fcc5aa80b509d20f346028bfd004e0a3c6058c1300721a04643839921820d2c2bb80630a2a3f845f045778c7a2cb458e8443230611543b587d70d7e1dc408c848088f73204287905f21590dae2978529033d064e2df863b06d6460a044c19301120a6c97d408983260b941478529146229dc04480e9053a28b41318b39165a24bc31f872b05150226341828f0a5228c453b852b166e2484605868121824c2c0c98089165a2e0c5c28c17167e2e5c23d846b167248e42bb87d70f5a46e437a82631629305e23a846d09822e64913817302962e025c2cb83172231cc238811918ea489c0b9814b17bd2e0e1c9839918e52c5658a8b8326622cf660b847517092c565fd9331182128c62958089051e302c5f881931462437459e84730aa60e3431286310d0630045988c73097a2c5485984b5050a049417e50dd82565422859c52b167618ec1478c0b17e21a0486082e50d0615d460087ab0f5a2fec37e86f502ee06b48d28a1894630be48598089051e302c5f88b3d08e6154c29586811662190453d838d00724304985819305ca28c434182631676300427c8b912a1a51240a9814b215142ce04486810b4616ac0f7860500c201a40c985b3029a054499794051839302e295852f25912cf631886810326022417285ab0b66168c59e8c0b09ce30740a592f721660e74302825102de15bc59950b38a5614b41bf850306f9307682f8c0b8a022b1ca864b3d8b66168c295852d298e0e74222837c8caf0df4637447398de14cc5fe4193983a4c0c0c94467989a2fdc60583930a664cc4135d4570aed064e3418089051e14a42958c4d07262cf45fb8c5103b214cc233847308da2cdc53b8b390aee1a6432b87ad0fae1f4437a91b904d6098c0c94c33a0be2b1a60ec683216530062998b83980211d45c14c058a5214bc91f4bb796a62d6423a8b4281131a0c870868118b21a0463d8c9721ba079460e803903de30cc0f58c0503960e4414e900b028605340a88bb717de2d8464e8113016e08441ec8088a1c31a0414790e10256542462c50e18d0231ec64b90dd88ea2e7a617c46d185d42f697b8beea1673144626909d88ea2e2a664d51d185930ee20b850c8543049415081a097e747b4495d43524e90bd65a983d518e10ab62d585a30c0a30cc294852f00c203240cf9524851f0ab434082ad05e60bdc17a892b051e16ac29485a3213a2e7c62c8bf30c0a332461d509d92560a3c0a68c58a13716ac2d190b2987731ec3418475192d2fce063832123f24e3a5e7cb4f189a0f4c627492b851e0ab449582f306421a0462c4b87a7d22cca495c92b055a0a3c2da8633063a0b243408b45976e05845e74ab1968e2f541088bd0925716d4319831b055a16d43198ab1063a0b247f0805700a224aa558c2ad051e1a045f7492b8c4a18c4319862b0c3a050c887891d817e3f82156c529051e0ab44958ab12a2a18cc30e8bbb055e24740408b4502a6417c61d4b45864247e45a28b871672431c4ef4b879f3618fc3ec93a7216a47b44ed4b45945a28cc4cd863b274d247615686330c3a0a3c4958ab11776)) (q (ReplayFast.packedGroup 6 0xa860678c390a5214bc0d8c28703462fea099c1df03b631ec3008c26819f033c3648bc303622d4c1508133184d0a8605982f5262504ce49f8bc303622d4c09980cf0d924c5417a8603184d06c62b88bdf1786195c09992ef18ed04ce0128133182200e40e682a1184e073c2908bdf022a15bc110822316de4c5c290813318220a8461381cf007206c40128b5305ea42a22b7c1b124e20bd46268b530b66168ca6392310add195e0b18b6e8a430a8461380cf039a1b242d985a30a422d4c0a48c7507ee30ca290c2f526262f0a17ac5290a5e08445b142a18a420bd41508bde85eb0bd42b7cb6f02c62f0a290c2f516de31345e1814702c62f7a233c0d70a410bd60f7906718b50a866268b53019e0734364814b178631d417a9364839b31c405780b501722dbc5a9856f17bd033e067813398160b1c62d40cf82662d4c0158c11019e2eb40868921004a00e40e686bb01d218c43198c5b13b6309c0568b6f007a01d498641cd8a5614b41c281b1035a1a1463d838d18de0df42098c76835b0e1431286330c5614ac30e82a118e504ce60880cf175a04344908039004a1894319862b0a5618740e681ad00ce04cc0978c7317be02c435d81b105430e2c97a8466839b029c35d81b1018603345b541b1973e31c20d6c0cf16c22eb2067c6d318b62e4c3708c2705420e1402e80cf03de04940d882fd007e304401c86ff004a14a4297911117f605dc0e681ad2a0e31ec2a98c6f073e0e746398c7102322df435d42a1819e07bc15040cf8a5614b403180c1019e031c5b78c7116a644ec20184070cad1b860928c11007200942d585b50a5614b412881cf1122092449986e100c6026405f80c306fa2f7c6388c6f022a4bf2370c125126630440e78039004a2e145ef81150dc21aea5c2c12502e924ce05380b702ea2f7a448c933014e02cc0568b531fa62dba370c8910dc124ce60880250d0231ec4488b8512652e7e1ca93090d0a31ca5c9cc5b03624faa5c2c1190d0631ca5bec6330a5214bc30e80b9016a2f7c5a991111fc506c65be81b0970702d435d4b7d8592316a5b1d23f17f524860e986e18d0231ea1b2cbfb2a26309a0d8c2b5182200e437f86e1004a1894319862b0a5618745d682e3021a035407d848513b6309c0e78b6316c2018c0538921068a1aec5b78c6f04460d940d84b6b96de05945ef4b63821a035407d84850c4a18cc315852b0c3a019c099834518e6498463749218c4a18cc315852b0c3a018c05380c3068a248435d4b6182ea2c565ef89ef82c22f0a4edc1ef13b6419c5b749db82ca24fe91a8bde926700e40e986ba8df317fc499907c83230bbc37c819092670b94312861d02621a1a490cc71071231ba448c38517060e34422d10118dd15de1198fd28ae3051c626456f8b66168ca8d92308a4304540764483865e309a233c34518dd0ba67d3903a851f02ac05b8b6a832b2e4c0b0816316c502261478529032a29dc53e82e90ada2c5487387d9216a13840c480890c6618744a985ff23da27bc157814317750ba614781950aee29cc53e848305d25444147819514fa14a453b85bf0c761a743ee874b0fb61ad431280890c3a14ac53d8687097615c42909005264e09aca898953108a119a241c28f032a14ac53d852914ee15dc53e8a730c4a022430e86870976223c44885ab0c6218cc31585a30a5a439c3ed87dd0d6a1d2c1748521090605ac7ef9513180e4b74302839f06fa44040a88153082a443a174c28f05d1120e1478195124227bc2948a770aee1894044861d0d0e12ec5398a7d21ce1f6c35a87dd0e9614840b584830c064b74802815312a64b7c5d08d8889070a3c0ca852914ee1894044861d0d0e12ec87387d70ee21f6485a85ab0b66168c30282510ade4014a638483149114862d585a30a424fb419a4921832a15dc31280890c3a1a1c80280890c661874157828f0a5229dc2d985a302a205341ff8c1c8aef0a3c0ca8a7d051e06542948a770b7e18ec62c90e70fb242d42708535031215dc147852914ee0224319861d25c63e444f7457786960a3c2d985a302a2053464e8b6107fe0f6452442e989d213bc82f8a6a855b4c945ed426b8a5614bc0f181c4832b2c5415682e9032a0b9c135419585d214a458a8195055a544c128808906622fd43a3826b2a321ac4873952285d32c540ca82ad0a521894044861d0bfe1a1c18f8251066a1d1c35882e905ce2f5c19cc13120f90ba651990e714590ab658a81950112189430e86030bfe1a1c19090052a260224319861d055e16cc29485a302a2531c82f8ac7193a5434a8c8b7d17cd06561478577032a276c1948b15067215dc0ca89330b6a16ac044826b051e16cc29485a30a5e0c7c4a28a2d0346171c31d90e70fb21f7485a874b09c214d419a821106960ab459f82490cfe1d0ca6392312a622ac40a58b5a855b189430e8bef0d0e0ab4936419581120ce449985ab0aee2c5431285b30a52168c30e856d032a1a1c25d860508660ba418f8a2d144e439c3ed86b50a4213a427792bb143d0ba60ca8339162a09ae18f8c08832b2c542bb833912660a3c0448b8504d60654174893e84d715b404486250c3a2ff49854195864230541478b85173e15b404486250c3a1a1c80281430ada14a472690bd17aa2f445ef8921072609ac0ca8257244d2e7e0b58b9f06423056044828f0c66) (ReplayFast.packedGroup 6 0x2dc14786d1017230ac9778c3080df020c8028083281e01ba0b9c5290a5e4c0488890c080df05cc0d581d30d0a01bc17a8173035607643428c0b058e4c8c5fc42f585ea2e9c0b08bbc85eb025498080952a2643020d5c17303961a14294852f033e430460582c718d505ce04181ab146211ec03785290a5a05cc64480b905ea4c141af8b59079a2f1c9b2843d8d9e1db422142f5810614a4829868505ca1b8436a817316b201bc04181ab1462322405c847b0dfe10f41e68bc7263a4d920b9c06f0dbe05cc03786df0a2a1a1404181ab146211ec17a86ff023a0b94294852d260a0d7c5e286d516ae0f341b8c3710d751b7e04185290a5a1cac04181ab146201bc294852d0df206ac0418a3108f61a1417a86ff00de047417286df0daa1d9c35d804f0d921db49b28a3108862f123b3c6ff00de047417286d5009e1db43b346df8dbe020a3b3c0831462110c5ab46d5804a009c01186d516851bfe2b78095175d1be698293068dc3020c0d586df8a5214b498242f585ea020a36acb4926062d320d5c0830a5214b49c3808321a206aa368c0b701622d2a290d1d7065106ae2d585b30a42020c976839b0856417c2858b7903562f2a290c083006200f49768521204601d4a0e456f807600e4609452181064bb43428521213615bc06e9067171a319c2388c628caf4b6458d456f835a1894318863301ce03bc250906705c510f621e80828a4301a497641ab82c601ba0bbc0b916e9021e64b9329190d01be2b7806f010614a42968b67270e43445f7852117a20764013803d006214ac2978be3072e1b448028be502ee2f5432b80bb010e1bdc72d8ba301ba408c03a8ab10356079498c41ab97a62864142900a810f02ec5dc86cb0ed6021c0d58be6810f14a4296930506be2d1c1e68071010d06ae8028be50a5214b4287872b088505de80286250c3a1a1c368803d0a5a14bc0188be30daa02d45a38075004203745d1900517ca14845e881ad17a605dc0608bef072e07bc7fa839b17c2121c0d546d58a422f440d68bd302ee0304368900517ca2fbc5f1839703b2009c01e80310b6a18cc297852d0daa2d1c03a802101ba2e8c0899277056a0ae45ed8bd703de437418d83288dab2f4c01c8bb917de2f8c1cb8bd103b2009c294852d00e21b5435d86c9271a0d7a36ad00517ca047c0898bd71746402c14e8bd88da32fbc5f1839717021b445a380b50da61b5408b811917ae52045f246d58a422f440d68bd300722fbc0ec80270a5214b435d86c917721cac9b246d38b56168c30246d18a5a14a41af83f3200a1b365f38b8108e22f9232bc6250c3a12ec3434521980a1b32037c08300de15bc29584031f2a2f84203865680df020c294806f0ade414c5f0406f810601bc32b90d10da205040a285208da3503c8688c8f071a0d8c62f8b950b6616ac048842b0c6614ac297861d0da21f143d69235187a544c5ff82af050e281a368c025191e00d40488c2b262207748028c8902321afc36585290a5a11c41af8c8b079a0fcc2ad8b568d9b4014342c6250c3a1a1a32bd0d117c502561668c0a80df020c1c480950ade2f9c05785290a5a0d7c1e683f3168e01bc04286cf0eda10fa2b7c08324d24bb204ac433010613a404a8bb90a4205045bf92ed074a11c45e345218b6614a42d1852d27ed025604a84f909d218c42d984e506c616ac048843308562ba42758094887b14a4296835e812b14a4296872b071202bc039843d0ece1b4404a8221086616d431990050a420c6c1958c4a8a4313a42d985290b4614b49fb814717ca11c40a68b8086cb16fc31d90ce85eb14a482941cd8c7616fca3141b1873e4402041c083172206c40a88c4c8363020c5c881b101ba0d942b7857118ea417c29041b1975a073463a808317220bd40d88b148ae31894318803f008612d22b7c36518ee12645d68b1506ca31dc24c8bad039a31d40418b910b6618c427281b18b66168c0d84521805a408ca748ac6890748ac59784eb16490d960418b91238a2eb40e6905f01062e448e28bad039a31d42d985a306ca2f7c0d8c14103610d960418b91238a27bc5d641cd810607345c842f581062e4482f81cd828a2c520d8c3ff158d04ce01e91c081ab037499d40cf8a5614b4a7740838106033c61c81db03ae0d92041c083019e30e408b8133175a03540d880ed039a0bd20d8c0cf187214a4297828503610bd606a803718e2033c61c8117004a14ac29686d50db61b7c360838526120e24637837f090a03ec15a82b9167e3042099c1330db6033c61c81170a5214bc17a8bfb1786035c076828503450bd609986db019e30e48018bc28267020c0e68132835b078c11890348267020c6388133019e30e408b80250c4a1874360803b18de06b41cf83a10d0d06b6012808318e204cc0678c39022e1b0401a8b6f007631bc295852d06fa108463b4133870a0e541c4884518e5020e0678c39022e03a401286330c3a04cc5e180d701060a1415780ed2a261b6c61382f516de00d405686c1065e2f7c06681750262048c0d642f5819e03a4319861d01060abca898c27187214a429780c3065e2f7c0ba8065033d020e0678c3901062f7c30184828107033c61c86f901050a86091817481070bd45fd8bc301ae033c61c8117054203b436d86cd184e15c45a9821101050bd6294852f0345020e03880b30105))) (q (q (ReplayFast.packedGroup 6 0x15a112c64323b5012e0258d48805b0f54772400b801600b436e82b103f2176c12986f90d4a1f9c8098225034e218c87290c3124e06a444546f98dba002c32990cb11151b76158802d0bb6002c36e864f124e1c0c8729339034e1c1c38990b68dbb00b4158800b0d4a1f9c38693390e050ac60058816805b002c016884080b7177ca7c403183fa1cda015c63d2569002e158802b005a016c00581c10062151c872888306ca221a015c02d005600c42a390c30dba1f447bf91e51072208c8228831280a20b42f987ec8dbb00c42a390e724722402158c2b10c7a00b402d800b056a0704872883d0ba6194ca0887ec85631b7401890430fc61ac489185470df200c42a3863d077e501c27482b10d391be687388b48deb06a4a7b46dd8ca618f401691fd106a176ca0888048be70d4427e876688d71f4402ccfc5295d00be6be8da50a2a369a016c02d0c8218f4381402d805e11ac130802d04e6016202ed0a120f21fac3d7405980b200b4861805d11162274a2094eb0bb2174c47488d320ea249a235c02f00b200b4324805d08d6194c86d889d03f6166ca2082691f9a174ca758455124e23a48e388f488d700b4861888a80b300b486191790fa2016423593d110d911ae7e28f7f0302017202cd1790fa23dfc37f402f805a017486187f3102e18f436293d10fed00b601788170be600bc01684e923061f5c39787d11efe01743f780590fe653dc1b281a70df1016637a805c805b00bc2f9864100ba0164016803100b611ac2df86dd0fde0d44a7384fd2246367c3e882871efe3bec17e86f5a1ae40ec40946dd805600c43fd9405280e1ffc40483bf29362012235c817005f017436e802f21ae1bd4493903b0f6a11aa37ad0d700ba3e6c3e88f7f1f8a40ec93a91f9150911ae8fc889c805f17cc36e818f0c82148c02c802b0062016c17e802f08d621c4a0288770dea21f4a64888a88d7539c445402f80ba1a2c016802f0062194c17391a91afe11ac75247a384060c8c94046dd90c617cc320805d22f21f447bf86dd0f5e211a36ec05d21ae40ec42f45f3806217cc2a388588be71b742f9880c8dbb1b743814757a9c2445a36ecf9b0fa23dfc02e80310a8e1d5c44190d70db91d9e89990af1f251d5e02e85c71f3618fc3eb90cf0e5e245ca7b872b834e4392381c0310a8e246237fc7af00b91be687288128deb00ac01883bf09fe4cb2370c22f05bd1b7e0c7947a8dbb40ec48b46d582ce373a368ce111a4a370a300c4f9232117ee96884ce8beb3a047488d7a80bb157c02bc869126220742f9891f0bea23ec0c785c70c8a016402b802d005600bc018805d122213e434e87d9216a3e4c8ec88c109fe0efc2008d83265e11d454784c91d6517d640e818f0b8e1914015803109e61a743ec87d1216a41248ec88c112224ff4a0288da8be700c42a3455fa186223c2af89308ac343cc74c455f8c7a20749e690db114911ee70c84751ad1110e1b48e2887371f5c91242b18b7e171c40642a38c8244aa147c6650c9209c49d7424d86a23e4a099c7a324e9029e05385cd014e49cc2e5824d051e37fc01c8dd9014e172c7bc8dd5026632cc1e987fd116e08442998ddf0bea381a147c0391bb2029c2e58f791baa04cc6599273073a17ec2f994611bbe381c6fa82110a66203a099c0351a1604cc98b424d9bea05de1cd9460826700e46ec80350266342a053c0351a1600e46ec80a7026708fc6f640a7806a342c05380c30182018401c8dd924e604cc0e385610abe1812099c0351a16029c05f8dcf0182377c01c8dd91bda0b1c1978de0814f00d468580391bb249cc5da8bb3014e04cc2118f768267028400c801700f601f47f993c706f9029e01a8d0b007237649398bb5176608ec1208237013d013691486dd2005012e7a284071e7d000e041800300962e8c0a38baa8097000c0258083028205345ec404b8006020c318863301ce01340bb86310c66039c02580030056029c2d9814909ca04cc05780ad05460ea41478601049a0ac40b38bc8856301bc1a5852b09062b1ca74902300860ac423c806e851f059c5df4133809a051c5b6404b800604cc14781470292012c62842a382ce2f12025c06f009611b45cc428f810605de0ca8bb88267000c318863301ce0132054cbe500962e02026c02b0a5e14b4099404b88ea01ba024c06f06963322001c08300de0d2c14780b302ee000c5ea8c2d009205146644049985e01ba001c47b02ee0bd40678083014e01bc1a585290a5618043688003056a09ac7f08ba317ca2fbc37a8be1090e110a001c6d1051e02a404180a7000606b47f08b6680071b4423d860102ee0bd406780830092013402580a700de1b547f08be517a61bd45f0833b090e0dbc151875700061c0a36ac6d10106029c7f08ba28da311ec30081770d090bd6312863105ea12d223dc177051e02d404180a700de2f8c6448175025211d45ca417788f60a3c05a808317c604c40bb447b814e49b423d457780de0d2c2998bf125be0ae45d2447b851e02cc041860317a9110e586951325ed0bd61ce92f4851f0a3c0418b4705ea01bc1a58131176d0bd60418177168d0a3e0418b47025205de0538174810705dc058808301562d049838b510466484c5ae417781720a3c0418177014e15dc62f428f8c06020a126c04104d63b4c92641ab882a14ac296824c8107) (ReplayFast.packedGroup 6 0x20442e38023004e48943ec870d043a07ec0fc8a8527a220ea442c63d1022171c0118027004a3e6c3ec87d70e1a1c9c10e828d03f607e41318a85107647e444246dd824a1b72005c00b1cc1247e00595069233002c9f0435380160d4a48bc00b2531244600591609203002c8e641218016048247dc00b277923d6005937e84fb002c13e48e9801650ba46dc00b1ee5234e00593f0919b002ca04445f8016117a460c00b241122de00593e4916b002c96148af80163e8226fc00b09bd09de00582768cf7002c33d48ab80163d4a3a6c00b0e99229600592c0913b002c95b4893801640aa448c00b24a9223e00591c89117002c885488780164432441c00b221d21f600590ec8f7f002c3df47b980161ee243dc00b1ee121de005903e90e3002c814486d8016408a434c00b1ed121960058fea8043002c010406b801601aa016c865005a3bb41e98ee6805b0f640164865999e33341e88cca90c70f4c658424f84061a4c9a7824f048e01f42fc87c90c661fb23bec31f0555165e31886270c5a187c3be45918b22165c8b3485f8bb219443508fa51f6515962ef856490b31a348bb4853980201ba423c27323a5211634494aa908318d47fc483d8b824f5241cc641299120d600d8fb6900b16e440248338d264652418c6412949157e1e3855e905b14b4a6b482388ba510a178c64905e1207632491a28cf3192433c48178c924a4a155c6490555029e01b80a69027173495545278c82149a407c65122b920162d4914c8cdf178433748018c923e423ffc68b28b11ff632192f88fe7172c76c47ef89f245ca2a0c5410ec30d049c34487859a451a205c3d30e0d0b8e358873904ca498c2c8830285b7194476f40e585c60b6c072934a86df002c95b9298867716d418e400f807a010c0078429067614241e2945e8677121c205800f06de0cec7cf88af0cba23dc31e908b11e617942b5433b890e13ac19d84868e0b058c68444878816003c7cf836f11e222cc2f08487120e1aa632785d3204d121e330856a881722a400743d789d613e447b436f86de1784007436f922a00f4021800f08560eec1e288c511fe13b448a833b80a6014401e803f20b905e62d085a70855003e007881302f223120d9c4f9122905e646f8915086a13dc3f7400f8fe6203c4028487001e05e40d9833b008600f401f94fd1bf106ce0bc8805090e06cc19dc4f9117906ce0298051007a1aa40ba816f1a59003e02a800f0026204c1ad8487036620143f790450fd21ad419d846d28c90cee0298051007e37c40b288008367121c2ec87f3208a1f9c3b1840b076210ba0bcc805090e1764007868b00860104009803d00aa0f3421a83b306b61fbc3fe90f71aa2352c6998b731a8a1d843b1850d07ae0cec1c387170fce12140bc8fd523ca40ec1b7870503651ff621a803f0ffa20240b78dc88ffb10d43f783cd00a601440b287ff0ffa0f64400c1751cf91ffe028800d011d1ff6029805102ea33023f7c03d007e1fba243c00f100a233424388d68b3f330c74583d31d01121e3fe87e30d6252b2007c00f090e167c42987fd0fc61ac47cd88008ffb010c3d791e52076234443d8f6d10651fbe6fe8d4f0d53014c02880430ff9121e00786a90b8a201427d848700a60144021803d007e1fbc21a8dfd1a9e1ff60ba95008fdf224c235869e8d531fcc2cf880f1155167e402800f09f2014c0288175008600f40b78e8529fe34b2243c8050fe6204c24388ab0d52014c02887fe890f09cc402800f0a521fcc021803f09f61fbc2cf850d118e3d547028651090e2aa22cfc6490b3d1fbe007880509f61fcc3f786a98a1a116ca0f400f8a5220143f9803d001e192446b87fd04e6204c45e843507664f4442180931aa21aa4286864d275d204e3f9880f877e10ba3fec805001e14a43f988d700a60144021803d02ea05bc3fe8e1b0a1a0a3c194400f900a235c29487f30c8e003a406c043007e2032007c8650d161a44029805100860104007803d007e439449481750a4a193c81d816f0fc61fa43fe86b50a1a116c32e84b50c6e03cc25d82611aea191428d84690f81203622d880e8fff1fbc3ff81750ff920163f988cb100a2034286480f8cba12d2406c45b121a20347d6801300aa22cc1ac880f06a2151c482480f808600f47a18d47080e3cf2406c4fd1f5a22ca402c80510121ff2402c80d007a00fc68580431a9a014c02a8c2311c6132424382928fe700f401f850b0fe6201447888cb10121ff482287e3205e2034685816127112036021803f02ca37ec2038dfe9013014c02881748fff00f401f87fe900b014c0288175100a23240b787fc900b05bc2758e968fff144c6a881651bfd1ff6021803d0ff73a3469784071d0d1fde2878e8c8fe7142c48a88ff11be13ac3f7c043007a54123d2c79d0f4a41aa3f6c22d29090abe32482ae8f6b19dc33592828957049425192590202041c25592828f5b002c803904c8813176422c83b7248e1224287840889eb441c051809f089e01ec2f184f486e3002c9b0429580460dc2095c1e502560a5417e4737871e00a405c811b0d751c4e32f86868e0f02c49b24703804a008c65046ff801618bc841904e8df304948a894828dbb0b2415986492905157e102809b00fd13462e5858324b50ac67988ce107a63ca202bc63d09e64484268400b80ae002c2af40578016)) (q (ReplayFast.packedGroup 6 0x31ee6ef81611c5531e67e5926c9827105c36841f183e22eda5fad2e917e90436609810c98ef3b8c1978e7898eb05f40d14c7390ee10aa638c01700f64b6a637c0371b91319e01280290046329a62dc1e50586060a60dcc1b18b5317e0b08e34821b04346ad81111add306e05b8c1a98b7306c05d80b31981315e01280270046328a626ce4902c2381a558d0bd1562259a616cc2d03ae077c75a486d81ce21b2624ce4302c237fa617c037185d311e68981651b5d30f621483c306fd30de01b8c36979b02dc5e64b5f96be2f3261cc1611c75304e08a8c1296bf02ec5af417f82fe068c2978636986f00ec01c8dd6985f00e401a8cf8985b3a9c0ec8f04981301040f1806a854302fc1504b7b98122dea086c117022a04346df4bb7807a2eda604cc0902c605846784c099ab6059c67a46d18da23022613c64905f21a1a60dcc1b016202e46664c1b997602d472e47079afa1c1c67b4c138236043c6af49bb8aa626ea5e6d0991b0234e25dacbb51dd63bc25dac5150a223bb25cec16f259d179e27787d28ad7179c2b546d7822a1b5a5bdccf31ad205946ac4b6b840a444c1244b5f815a34aa3c8c1651b651d4e3a985130a2a3d923a9cf5f0a223d6a39bc21112cd1c1e0b28d648daf04640868dca823b043c08e8d628aeb4d0408144b38dae1cda257c5cd28fd0e7e3238fb0871312cc25783890d2232345ce80b90a2a144c64a8c9b073e04b42ba814f179a14042648b5f0cfe1a0c1e6849d193e311c38380a70236304c36544b3895e12cc64685150d063252259cc47096612bc08a80250712323405c85150a26325464d839f18ae054c5af8bcd0ea61b2c264867f024e327c0538c128ea7102c5b5875318f112ce2578389191a145464a849d176a05845e644af895e2fb21c4c4b30b6e16b421384af0d22188c5f68c8d190a144c05c8c9b185a1a0c623811b0cfe158c64f81df0a020f341c48575804a008c5ce814f16bd0e261c4803b0d7a42443c884070aea2dec2a9923b183512ce2578bed191a145464a44af895e323461384b3192a143c64d814b18ad309e61386910b6e16949c08c9a984f1a442db85a50a0205241fd44b382624daa257c4b320fa309c259862d0c4612e42db85ad0b4a30b430284af0afa247c7ca91ab0d222b1c2808c9a985b16b42d28c2b8cfe1812613cc27096718b43118123026212ca613c5b70b5a4d742164c258b4616cc1fd4c1d85a2040214cc649053218da60bc2e1011d305609383529827077c9eb4c118462078c0e048d384f2234a420c2811081302e6918e0f02ce3702604cdad1c22059468846d18da2058c0b08cfe8dab301c36a81611a15301e70e86d51a5d164e2c991c2980b07ec2e394ed06053006324852b0cc64a7a37fc6330dfd2ffe324942297fb171ca7947a78f4e410a005c03d00152fee0be819c97eb16cc2d5842a97cb1404232935b029e0d041fd4be3802a02725f0d28325712f7e09884c897b741a409e908085b7099431f82da8dab058c36a4bd39a1a38340b28da897a3063c87f90c524192f162f494868307060c0e24bc381ea37340b081651a312efe73e83d919812ef67168d6d050e388a5ddc6530c9e194452e4bb99c6a38dc1e98cb6976f03040354bb3976632a405c8ca0976702d40588d76975f100c2858e7085b300fc02082d8975b098c32991c2974b190483f4b918c823ed49bd417f82fe068a3aecf1f06a21d72516c6410c8a28b24c4cf191b2a11d479045338a66259a4c3cdb702ca346a4bec5330726489a4b7c23d220e16f24b3c98912fa2e444b789670fc61ac491c8986974318f423586988f3704f43cd4b9f8f1a2cfa5cac275033d2e4e31e86c48efb09cc3be4985814a028c00b80610381259e822903b12ce41d44c24b9182de1fbc4c346178c8a185a5c2c265060524661e48918970348e43ee874b27fd1f4e28e87d30d3d2dfe22a8f8296fb006c23247c180be0bf215ec2630d1a116407c87c10e5a0af23d5c27105e60aba3a8c18905ca0aaa37ec351225248321b6c65304d24d1c76b87d10d3d06be322826529d500162a985750f561d4437e836d000a06ba5bcc57928652dd63508f97226d2dce14d819c96df0d041ae4b6b816a4d925b1d0d90f5d164e2ca8593286d2d86020817b09bd2d5e29486470c6d2d4ea0d8b3e96a32cfc35286a70f1a47fa5a6c27105552d2e096936a969307a41554409967e1dfc83d8369081116663298b3f0f1a1a2c2758455099a16542cc8b438d422d06a4587e2967f2cfc3f487db09de47ca59fcb3f0fd22d0a59fcb3f16821fa481d89dd150a1ebc5034b43a08a1a9435387af0ca228c25a0c7e90e7e47a259fc7e923c9122625d8488962b26f483a89c69463176c2be94b120ea192c86b8a52943352242c4928a940f47e453c49ef83c24f0a4edc0f1055d15fe03c808e836f06dc2bf9414922307c40f190ba8757198c2f2856b1daa0de48f781bd03ce244444583c722fe10c41d580c321de01aa488d1ef1daa079c0de83790cc617942b58911095e4cac07f812710ee002c21842898c86063ca378723051124fe2e585830c0924ce346947882430fb40458120926319a4442492783d60bf2492c6a10fc61ce435889218d32182c7bd4885a0024d9a408c811124921760118029004a33940a68d9e8ebb1d747c9483b88aa4efa408c88510ba) (ReplayFast.packedGroup 6 0x13dc21a85c90a321e643ad8f1f0a7a249459c4d298cea50e2615c5a70b5e30aa354d28d0c031804354870719eb2c6c3ba87d11efe411481d8ae520ea2c623bac77523bd1c1e26384c5097605bc3838d2d09762ba483a8d59164a2b1c694470782de41143f387e30fd2404c35886b52472146c28f88f709d22b1c2198d510b9a4a2430291fb0bc6273a354c6010ee61c1c35487a3a262529c3f1916a8d532bc483a8d59165e1aa45694707898a197426383010c021dcc3498403076e142ca53890d0f4613a4563831f1aa217349448675208a22143f3901323f627542f1949323f218141f09483252e441c38347a3876e529c22a8cf5248e29c43278b2f0f46016c4ea836323a11dce25d8d268c0312ec3b98b270c022c726a0c4f922b51dce25d84550ee62ccc31e84f317de2bcc6ac8d4097df13cc31e8455216200ac3c485bf0ee22cb423e89258696151a3b9c4bb1a8a05bc896906f15fa35647e08ada8603357c263877306022a8458d863d175e2fbc5728ac720ea24942e98b18975f2a8458d863d0bb2411449287e30d621dd6912928886031a2c26384c509761dd45f78ac706011dd61db94a715564eec3c34773898e131425d87730eea05bc5d78d2d89f2146c35a91f4975f12ec5528ae900b235643c994668eeb05bc82287e30fd21ac435a92390a36147c47b84e908662b1c20185cd1aa2173c30285df0bc64de419580a51f2a2eba3b9c4bb0ee61dd40b791eb20de2d4c5434775897635643ba477389d61dcc2e68d2c9abf35246a5cb33155a4f2458e4d49897635146a484bb232212eca654d49a3222c9a67ac653248d2e4681d8b2e95db17849cd842695a31a2c327914920751dce6a4857d1a950c0622a83010c7a477c3eb87d10ee23dfc23e834b0a8e40ec3b9907515a11dce55c835115d90c065698aab121a2bc42f09075165e14942e9864f06022cac26885cb0b0633d4302844900d50c0622a864106a217045c8852708fa0c04499877297df17346ac8af115ca2a3431e84f323be1b143e88a4f1efe40ec577805b0bbe15f40db8353089a18123bac5cd0eea2a448b68bef0c9e10cc54285df0afa18123bac4eb08aa538459f8b51099a1ad43ba87e30b3a0ec428b873908660c0ca63860b212d356633f8d46924b1b1453189250d32184432787d116323f1486b90c9139535462e68583123e113404683bc9a5b4ff43c28d2d29c22a1a6a7d26b0c09352e2758d492566177ca2e4d49a7fa52d4a70864f1509351e2e694189a8b13e4a954d4195aa171434e87d70ee211f41a583510a8e2cb269cc2f900d534de22a90a327f934ce80b93fc9a630ddc5b94d2da0623eac34c4b6385ce2d8a695d16f0f2534a63278aa89a4f05bc275851b0d6a2cfa692c7e316a1348e2df89669a4313f427c8ad49a3734147cf4d1989a2191c2a3829722f9345e2c18d37123d32c65468d1512ad2fbe2778bef19621e4c304860722dd34562e3802a996313bca4a8bef89de145a5a2cb4517dd08b6060910504590ef61de83fc9813142c0ab848f196210ba3e4ce7929e238ea361c3bb298d07c60609061201e07c460480190d860df419088410f91344e8cd8919064134461738a4e877b0ef49d44d0d88521274686422b845608d42de4d0d9d2e38140b28d549a17531c2804d03a3121a7a603c5a50b6e0fea4c3c9871a52371c0b38e14930f261c68a81651b61261e0b181611a051b5636a8987180d34261dd91049a0b3e7428048e9a85623a2672c45b1f592fd613e82dc81cb18d4072484184f221025c8c4f117211e6e277879a906b0c7c41a423b80f608ea08ecbf519c9045608a811c99ff0ef4a164b738bc251ca460c1eb16e50cee319833a90470f0c41147ad85b21eb214ac31f1181075e05882948323075c0c848db8d22236a455c5bb115533ee1088e2299f336141088caa99934ab4a414b7b8e0a33245bd4cf7958e4b72247c48f1f5a142a64bc03b192d16b62d685b7086111fe34f863d08fd14fe829853f19eb066c19043d787ae243427988f099e70c442de4cef874a034a675c429219a33962d985ab0859334e6fd8e070aa63762667cccf09d613e44e74ccf939613cc4ea4bbf999e3d7467783d31e9508ee11d8fec8b3f31dc77b43d9977e167a1eaccd307aa0f6477c4ccf999e339c1e88cea999f0f541ec8f44979b16842d48246977f2f345df40b9999e02e405b8eee999f398c05d8e8c815702e40558d50999b04546c54ccb99523a5a664c479188d31366268e9a99832bec1db8b2480af0ed402b4c7b98f6398a5e6c3d507a232fa2a2cbfb0a8a16f2232c34108c92f0e0a4937896cb18743198631110506560ca8b6496bf2f345af4791978633040b187909983345c0b08d04997734c470f81671ba1107e119900e87b7107c1ed4cb7a4a2055a623cd27188e058c0b08d0097a72f4c65b816302c233ea65bcd2102ce36f2658c5af1903031c2bf4bc39b9234ac0b38e168e0b32045e187051b9932a672381611c090a5e14b91648e0f1c1c36a8c07188e11e46404ca78c6a0b7a651ce3d02c237ba650cd411cd90fe68028c948783100400c83c107f1327e1e0807e993744142734c97806e37e264ac5a30b660fda5cac5a30b660ffa154cfef172a0aa2436c6330c6221b2082c0dd0209323e1d29370991b09d41574c81978636d263ed3170da1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c5848a2516362ccc328845904ca185a143c4f3050e285a217d49f15410a1e57f82db163908a66ce8ef7050e3ab20eac5ed0451073e0ee81d5039e3a7a206c287042225021abc49b19d50cee27584550b250ce606184f4860338149e58e4684b70f94114c5f70b7902de0648c16816302dc0588cd083d30ea4380419580de0e4c1c38c8682ff195c59940d3920a0d4445940898112131406992ed00de16cc29485a302fe243448285bf06a222cca638445119600ac0f488f082ff022426280d325da16ac2d1817f20be19fc34181950c0a4a5c67b84af091e01bc5ca814d193211e45cd419580de00a42d985290b46544c19c8603298e4c245638c9d188230b45f3950d0236020c481922682ff034c2d585b30c6218cc31585a30c3a131c32e84c502a2054c0ca919b03d23e7424c88830cfe05fa0cac1530296054426280d325da01bc2d985a30a5614b426385011a161a0c1e6844d280a01ac1be81cb0a162d745cd8c83179631145f5811700760e1c0eb4089898a034c2d984c70112466c24c850320be13fc0a585ab0b4619fc0ca817f8e021814807825b176d0226069806f0052131497685b30c6218ac29485a30a5614bc30e865d04520c7c0bf867f0d06022419c8603298e342c563833b18062f9c6168c9d18821f14041811b183200e44be408981a602243b987068453034c0448b81060107c65588c31065e31120f4c4ff20bd034e0f880d30cba116c1ab8679098a1034946869103d210bc29d8d1b04521c6438d853c8a77034c611853a8a7b125481d805b208a2bba29dc0d306ae1974443442f9666260c5138ad50be62cb20f4c4d103d234621abc1f101a60c84147853b0c7a0d5c44d88810d8a24521abc65d03e20c8432480d3275e098429d845b0d222ffc2688601092a016c29e842f287e0d5a29ecaad287e260a29dc65d01a607c41908649275e0984555890d13022ccc300929d092a41e402d87eb1721034e0f884bb0a76034c67a4491a08a2b92069c4bb03e214ec06987750fa241247bf916b1f11034e20681f101a612ec29d8693130214f418f84908a7b178483a8b2f0c9e174c8138ad30b9a19bc22283bb092a19b42154491944a115487e84c70a162bc429e8a7109222cbc81d87e7202647ec29fd1f913a9124632e805b092219d48f8453d856a194c1738fd52282310c5a0453b963a2ccc5f7898308aa13cc31e8af30f661f5c3b8847d0696151c596835115aa173422283bb1a1612ba1abc96706ca25fa069c1f101a6125402d8d4b085e4b6458d897506ae2c62217caab150a255c1abc63d2029097683c853a81a7103419c80d3007e00f436a40d3898a131c20681f1064219246a580d309d22b1c2e68d510c0610bc29e92d9175e2b92069c4c5098e103419086490672097420185e10cfe180c2fc842f1a0a034ca2a8d0d10ba2edc1ab94c319c23ca473b8f311d82072c15880b102da0e3c01c9090885f1b0c5b9853f21e1097626284c7081a07c419086490cba10bc48890e500b601ac24e849104ba0cac7fd81c104ea31a431b453f9a6214fc5db442f885e14f45d08b1b08aa2cbca858af08a7b2a846588aaa885f2ab458e8b3316622bcc4c181fb0b8e4eb43d941f18cba14f40f8845b0cf21a4c206928d1a360ce44498cf3085e169c6048675110933ce0f8853d11261a4c20684d90cea17bc2fc8cf3092d224e29e865d1846221e4498675275d07c6206853d06721a4c33a86030bde17e46898d21001e07c4693865d110e0c7c349888528aa055a0f8c339063e131c26281f09a5305bc73c4d27892e09fc480c28106222402690c53d0cea344c2068339063e131c32e84c50a02221c0f8c50b03e21b52443c6930cfa22a418888869a271a4c263849319912e766aa81631c8d2ae60b78b628e8f10d43c8453d881a2ae419c825106422e04147832902de0cd473c87470e8a140c3588f7f1f3214f25c0c4bb04a21e643548d2715492ae62068d4904a20c841478b81156e26345ce8a7c9463096c12e806a907b41d454246a982de0164825460188b6344a28fc14b1e7114662e284fb086a1f4a206c60108b6197428c86a91a36103433c851f04521c643eb87d10e5e3dfc822903b140a2bbc87281a729ee34a4527422995a62bc451286450bb20ecc34589810b9208a44ea91f914e23f5413182e70fca1c9c91e82250e2f06242688b2a8453024c0fc91fb04521c5459785250e2d147e32e860108b6103433c86a91a3614645998af315aa289c31e8d210b8a1a743ec875b202620f44c185f323f62cb44eb85cb2825103630086a91a36146422d86911462103431e851f208a1f8c3588719a24648944af451f951a2ae436285c5149e433c0188aef21ae26da206c65d15a62aac57885d9081a275428f8b2f0a4a40ec3f3943d1301147e569805b21ae12549b683290a8e3cac1a88b2a881b0ecc2ec81fd012608a45978525207649243f185c10e722cac28f90c88453439402d81a706c608a438c840c94631804354851916662ab431e8d210642260c147906d14e520f656a8c8f1856151c219883d1659147e1308b568a33180422d84bb090a14643548d1b02de1e6428f87931efe1ebc822903b0d4e28c457d451f8976146c28f84e9086630ac272479982de34b229ecf7f00b2411454845198c021aa468d816f0976350456d8afd131a) (ReplayFast.packedGroup 6 0x214e0a98bb2855b01bc1568b990d7711b41c8c479172d0ab635d930f0d76426c0f7815307220acc19082f306520ab2159c5b50c660c7c159831c8723544c3408ba921820e445d3806f0052000c5cd88528d772ecc340909b07222e9ca89815316b202a45d48b3d218200e435d848511ca42545c648e587222d640378029174e214e5a28853244d22b60378529115a0d444724387870e01ba5ebd00b17572f645e0816117552ece037909d18a104460888c9296e300ec01a8b70872301bc1c7839119112ec62d585b5214a2ec25bbc16316ed2ec61938b8c975318943158041035a02545b24ba7a6364c7a5acc06f01064bc45d94b3d967a01ba35dc06f00521aec3c186c919122f1c2058b58971b01bc631847517192d9e0568b6697472f9c5e4816117612e6e01c8037174d044603784751735034603d80d0821f043c5eb81111745043e087811b175132368468c8d0381333684f8ccc9a1f172c7bc4ce58a1633942864ccd8a12410428647058d2633ac2fc85bc881f103c0ea43d18e0a311c1e8879082cb36ac0b28d0e98ff39a46f181611c5d0e1e1c3839118fd328669f8de302ce38ba5fdc5cd27f507b60f6943303451e0633282de89872fec80e81a485730e543c084c283bf3bcc6f182b91d7907660ef81d91d45324601480271d5d045e08b811b1999045e73281171af51586728856112cd14ce7928eab1e32336c29946d79d7a3b441118d3e822b045436b40e78502039a5ccc06f173211d464846d78dae32840898d5a9a83350c6a08f5b07263d026a2cd451d120e4473e4d45872a0e3c73f4d43872a0e3c1cb8f489a830e441cc8f469a73131c262806a8af715ec1cf4d3183ca403260cc1b91832222a261c39509851f0603087c09a5b063c2e1821c8ebf3ecc3af87ca9a4f416c7c09210888719542214d2384ba4322690c4d11645346e29285d712651f7e2eb87de9a33094c0fc82189a2f3efc8224d138ca245a267ec651223233f43f14ad18a4a2b422c0c271055d0dd62f283750b024f3a686c12525090dce34782650c8a0dca683d4bf15f13416a10933899fb114c6704cf5a1ce1a5c2e38966891b03d42464cf38c7e18ec5104ceb8406097a674c3e303a93386322940c99b3196413487c2860b0c143534bf597ea39b2183d2111f2e0c1a13fc20704fe061a661cef7198637b2668d34705ce499a661c2b91d851cde39b8ed099632d74844497f92fe39e25facef5065e3b7216cc2d917e9328608a86d71af100160e98004984b01bc1a58c24993f082403f4c99913a1392432c06900ca21920f5c1eb0339298e5318e72990f4e148d94911922239d2641cd4716e6487ca024737a1aa3aa439b8cd898fb05f48884c53874645ea622c3a326e121964328670987b00dc01a8d06920b30f44828dda9887169c2d78604987b17842168ddb0afa30f261cc075262e06e40104c31819a3f8260cc205193d305e01d80351a9930266a18e3b02ce37b25f7c4f909ee22f2370d1bd0cbe1b820e1c57d03852fae2e68d4e9797197c4434bb5822604646b04baf84560caa5d0cfe50032497a5c8cd5302c639125c0c039006a34d24bfc97f187236da5aec5a90b6218125a0ce091c9e3adc6dc40ed823203b2558c4bd1425298e71b81611bd1272e9d980df258925fe0b08dec92fb058c0b08cfc9283109406085f907b524466f58e38920b0e8421448db91b6364a481c5bf2801236e6c8846d08e2363a311cd991e4d186e30d86230d0d226e5da92231cba143c72f47758ce6199c31b47198eea1c6428785111ce510be2178cc291270e347a648878c924a7a3a9c7531d1e3a642878e94910b09ec16f47598eb2494a441c4f928d1217625e8a5e8fef2eec35247c58bc6236a3dbc3a3073a0d220cbc19705551e9e2e38d2280f316f403c94cc8eeb1c6479785131ce91dce49e89510f4e262a38ccf351e62145473b47178b520922040c081042f01bc628846d18a505fe0bf82168a7b09c417991dd0cbe50ea040c08110f614f2383c5d30d87171ca71466d8402526229ec53d01024f7c0ad815924a247146504657a0aa1f8c35892248c2f1ce43588c048a7b020428685e1078a056c0ac84e5238a187c29e88cd11b648c42d486d1065217e42f88249058e1c4a300ce591ca9164e17d8d38842f085c74b444d889a112c035458d80ce51b2046c5ed011914f61958c7c8a7700d4247c1d912f910be28a8ce8842f3d7428a8f6282ff05fc3fb8e9282ff14442898f5881030204247408d8bee03242bf4081958e023421780810b9a05fc57f8b1d12ea19442e3863d22d217642ed8ae513960eec419417f89e60206563842f011a2ccc58d90fd161226040bf8af1076e44643f3870d02b60204455949313aa094c7ec8717042d13d60c484d082ff173458486510bc20eec22284af106605fc4ea442f8a1213d2143c4bd052505fe35285db0d661f9c0d3901321ca41dc72c87b6811b123c143817f011a13ac552408d82fe0a1c21784f50a0a13ac59386510d4a1f8c39c808d143a49d44bc408d958e4e742578979011a428453493db05e2161468b44f59cda1444790442f89d62c12143c17f09f2123a0bfc287091e10bc0bf8aaa885f42b427a842f152d13d62798aff289e2b1c31e858d14c64f6c178849b8b0a3542143c287091f14247914287850e2aac2798aa0850f)) (q (ReplayFast.packedGroup 6 0x26bc4e689390be62652336c31f103918de03e829a881f447c121852a8007000c20744c38006130a319c003199918c60018ce88c57000c38246258006343230ec003190116f60018bae8b6b000c4a0429980060a622d9c003179516ae001866c8b47000ca4c457f80061dd20eac00303a915de00188868aeb000c96245738006272a03cc00300f10236001808c8ae3000c480422b800608aa12dc00304b502de00180b68adf000c664455980064d521edc00307b5151600185448a77000c5ff452f800615d2296c00316d514ae001896e8a53000c5f0451180061b72259c0030afd12b600189308957000c37c4499800612aa24bc0030f69123e00187ec88f7000c419447380061eb2233c00329250ce60018338887b000c92c428f80060a3a20bc003275d103600194828817000ca094409800615ca1ffc00327550fe60018fe88483000c12043a1800619f21c8c0030cdd0e3e0018678871b000c99f4237800608da165c00305950e1e001925686e3000c256436b80064a0a17ac0032559099e001826685c3000c17042c380063dda15ec00320010ace0019006855b000c24b429b800616f214ac0030c6d09ae2e385c512c5093e68b90be845b50a485f42178212041c00a805f013d07ce00c801f079221a20f8c3c519a907b61b694a883d311ec70941d984e20b7a0ebce131c2e0f4c65a41b1995a37241e98dc4835b403c001822c8357009c75441a3800609cc962881c832b0e848424029871e00a20b9c1ed033904ae2ed8d22824307cc432411d807a30e208bcc9920a104462758d36821f18d447440e58c4e0392069c2c30255033e1f08c448153192414a409581c22f92045c5e3049d021e638913e8107196415e4027804e123a037c3f30241013e32a85588093190437e4005871a0012019c655081100a61e980b5087a4da2001c03300064a5c014403380521d0c0018c31005301240198028809300cc0018049026241f40018149028a18cc294852f0d063fbc0d1804e809300cc01480490d0a17fc01986330092000c0a28fef02921a14979804f8c663fbc612806f069630845c58bf7169e2f3c2068c348093000c097907d213500ce019808918f2000a019c0030286000c0a58b990d7601ba001c6330106025402480a90106025402480330cfe000ca239321008200fc31985292a260abc86f884910b615dc62c4003812a180c04180030053417c037834b192a307a001c049012a020c31980a9009e402c04a814f0c060254024924d04d62e6c92080330cfe4304087800301062f64037802906964c2435f86cb00de313c5a7840b1781013e04a8603010605640678049012a020c019867f00de0d2c2d985a307f6544c04581b117822f645c58c3517ee316462781d9009e021a067c501012a00cc319861d0c6218949f392e9009e020ca88867f00de0d2c9848049019e1264625850d065608cc08e40cfaa26437c03780290006043c926826b21821b045ec8b8b17821b6c23340a9aa260aaa045c08b10d9025601980830d065452041c06f069602540418111010614ac2968033011246d4054804f2a2602540a686830cfe180c0ca8c3300de2f9c6458c41185a2d6c5e4811b07a6075a041c0a9012a00cc041860307f1020e04a852b0a5a00cc04491b50152013ca89806f00521a0c33f905f158e2f9c6018117193a020c24740a98066022405483a9251e033c01980a90752025404495030992049c0698c32822305345ca40d380de0d2ca74886c819f0254019868325b902560a880cf0c0600cc044809524de0daa04ac033012a054c33f804900de0d2c29481f0812b00cc067808902a60ea404a81e9082e13fc28240cf809202a4019808900de0d2c2d986310b46044406980ce822318cca8982af0b6a54a2069d26f0a1a419c08e40a981521b4a067c4e71a1502a633f8032812b189431584c92a06049c5b240878966400a024c683006700cc3a180330d0a17fc024806f0696325482f803319ed013e5b881ad0add0126027804900665452024c1510091013e01985ff0d09012601986850bfe00cc054804900de0cbc5c48475187d00ce027809502b600cc04a806f06960a7402785b30b460ffc82f8086812b013c019814d042d021e8058ac71745013e019815117ae0bcc8dd8baa806700cc3668095006601bc5cc8511072100ce156803302aa0fbc28086030c661874318862527ce0ab4340804f01064bbc5b38bd4809f16d4319831b00de0d2c027932306524bfa027cba700de00a49188bf716da14ec62c4033855a180c0a982ad174e18c40278033231e0bd4088403382a6189431886330c3a140401993e6809f020c5ea80b3168d00ce340806f005214ac297803306420bcc14d92c906522fe46358c0d0072123a019c06f00520d2c18f82b325f6015401f80330082010c0288571115a43041c3844f010e013c201922717e21d642394095855a2e9c05480d31732055c064905f010601bc014834b0a562b1c24183d729d221b4092809506e205cc2d580cf035612145b4878316ee2f1a2d5c06f08da48b2069c111055a180c31882ad10a60554069918f05eb1a046a3850a81a701bc31286310c6614a4295852f0c3a034c28093e70c060acc19082f325922ec2159c5ab0b6a18cc18e82f5012a0acc1648069065a1c0412442f58c4a18ac17a8c3b16c9) (ReplayFast.packedGroup 6 0x9f6006827c8e8f003446946a1801a2332054c00d015115ae00688b68ad3003445a4567801a22ba26fc00d09bd09de00682768a2f003445544b9801a2292214c00d11390f5e0068890850f0034447420b801a222a0ecc00d10f906ce00687be822300343dc406b801a21ea02ac00d10ed014e006887080a300344344021801a0082021c00d00d50106006831f108d00fe2e683f926b60a6a01ec8491e0100c679b85151e6500466958516801f3f0c350400d80620034486800f00a624a494a803c801b00440068051007e215c1458880807f014c0079295007e0044028800f051600f42148888807f014c0079295001a00f4214886080230034021803f10ae213c00891f9104a1a6c3f8403f8c7e014400780310086015432785d300a64a5401e9411101500f60078041007a00fc4c3816f0bfa32ec2a98dbb1a3e059c705405580a22a1448391f9107e20540b79070808700c40068051001e10cc1718857002221842e9921a8063010c02d401189f2215a006c111001a17b4007400d801a06cc020803d125e00340d9805100222284437882920861f8c02a87f8802300443298269248a210c41b84f906d900464468881104e1e6c018887f0b8a0fe4439400d836601440068011041607644508819111a51042e9828683b306cc02881d907ae21bc3fa870711110f5e0fb81b300a21ebc3f1873900aa406c3fc41d9801a00440d9856b0415015639c86b1214201543d941b3863e09cc088918680ab22644504051904206cc028800f00aa12e449a8567089e237c48a84330b8e257425d81d909fe20341eb41b3836624d22b3c915086622a446284fb20c622a446284fb0d621ecc41044b98086016c4964429808601042fe85668223197c08843d7922a010c477950306d212f47a842878ad624a20ecc93511be00ac47f4111808200fc0ec401383f2346a007c111050e202400783d7101210a4007c7ef0f02010c02d8013007a00fc02a83590a8e12e400784d928be143440684bb0f32237c3a388c48973245448389030c7a1a52214c8a90a150f5e280800e856f09940954287822224d4021805b1252193c486828711d60adc45488d7296a1fbc47b42b78086016c494903b0fce1d6c2e9864f0026015445e8359204e151c47b891b0a063c7c46b4287a0761f943bd85d3008600f425e844311ae22a4a2f8bef07620f148a988f6822310a415b88c70222527c48a848500a6010c01e8055050d044615b88c708520f5c48a88ef0f5a12ec31e88390222249449143d7856e231c1eb804300b645b432788e687af0adc21488c70086010401f87ad07ae13a4818867f0cba1a0c2b484b908a218d47c782df0ca6193c44443d7807a010c21482b709960f5ca8248c7885224d448688b3973e4ff23c0c4e9001d0ade15b88f70852231c00742b78852014c021803d00aa18f445984f92a0a231c47f82b711c20a1e2648286856f010c020803f0f5a197433f8683097215a44e584510c6a23cc3c08ad1139a21fc76382b71df9231e009805509fe0d64611805500a61324021803d007e012c0a286d4916710a448a88f11846238c88c87e30d62448c45987ef89fe003a214c03d008610a4465803d008610a446b88df00a600f401f80551192132446387ef097a3802464c04300b6308c468949d11912736020803d0aa634d42038ec89397010c01e8f571aae101c7b0456b8cb615aa47dc8fb1dd126b632f81d985e607624c3c043007a00fc4c349958bb21b0a4b7c2c90651257688e869e9283116c348865d16ad24e61c88d589263399c6f081611c59240633f91ee91f734ec2038eee91d32e1480d82ee8e9b19243a68294832f005c3a68593032d1a1634282aa8fc3010c0f983828f6b19149d146d3825e0bf22bdc4f7232515268cf912486831cf43f3818082bb13bc09e8fdd1fae1e343f040e18c92450c469831f05e21a4c36982f3063e47dc34985b301c2477432f82f10c9209e48a188fb0b5208242ac854905be0d042bd89ee82b305640ae80c5818a05d224fc7b5093e46b202bc5c500ad23960448fca915b00e489e43ef87de48c2443c12526b121b6044926e90cb104c7f8485b96ae0d72429cd3d1e02101c77e48498a2a3c0a419c32d27ea0922025c04b1b4611d414940c7818e4a9a3f6c08920491f0e59b92c90d0d1ed61b590188f5b00fc87d4783833613423bacedb0ea313fc67246978cba105a342c151055d162e2bc90bb258e0dea234c4bd15510a2e32986890c7e098c173929b0d2e1a642c4858b0d421f9439387c308d20a2a071c10901c61a12171c05905c61f443f18f988e872afc3a1875115862b149e88a810eb301643e892388ea32afc562816f135a2b0c838895c8e872b144fc8ac30c7e1d64540875104ca1d0c76f864f21ae2b023accac313f225742e3863f250e4b2c4d691f9147d1d465618a81135a2b145fe895c8c6f460431b80a48e8728fc329895d22ea42822b7c56f09690afe3ee874b0fb21c3410c8751066106a60fe865503520afa382c65115511c06328902108b2407a37ec7e50f5d0fae1f58d5508e2354a1f5d38b02c639142388e4687c30fac1f0829a8df327bc8c646dda31a27bc8ee46d38cbe19242ac853c8d9b45ec5ab46bb936a280c56b933912c51a168dd92b11fdd020e2918643010519f643b94b3004119e69cb91408cdf))) (q (q (ReplayFast.packedGroup 6 0x16ec161842c8ef30c6464385b10b7610b2159c6cd056611cc10280208ecf19148a54723904600822d0c5f508da11e46bc4243817e326a11ec665082d02d67168d3d02c6399a057c5e30c0a343c2d040ab816a02bc0559317015e02ac05c82331cf102de443859e815f02bc69780ad0c06398a057c0b51cf24c5c05a8bed015d02d60588cc5016a180c74640af80ea090c11e80b6815702ac74680af1a5d124e2498836852319241488294875b0eb49b6471792ce015c4bd470f87960082235ca7514ee29b4387846b14ca18f47ce8a5b0ca213e43d391ca88d713bc2358a3b16a21f8c35891d713d63e6c4b3470f94a21c3c53287a70f9d1c3e528863d0a921dd4521446b8e1e290c31e846a8e1f1e6c53287750f3629945478a5b0ca21a943f187390d6230144b3446b88d64492385c5eb0be20a6a061c693220e030c2058544841308240104287850e14f617d80f110390c5632485fd0e250a1e143870b0b0e4f6c8ea428784e6192418a865d050d0c563018273062a0bcc8c3431584e62074155870f01861c2c8e283150b064f6c8eb43158a7a3de40cf817d10660c52387c2730e161efc9ed91868e1709cc38586831fdd1c2e1d4812d0ad61322380c1ef16911b7e0968080842b1dbc3b88f7f0429092e652847519b90906102852d0482092a366c27b2861024e4ef809315f91aee36683608b43168438b43579a8205dc1ab46ab83b6074475c469f970e4fa48cb8ada875f10cc018c0311cf10e0e1c183ae8d1b341c55e46619cde317c6f342cf8d16194c5a140e3859e038a303c23f266917eea5c80850439163e328845922de1f4434f85890b1e454a2f2c4bd0ca23f1c38087790b2a1eea2b8c4d1127e05f4819456f8bf208aa2a7c63d1a25151605185e105850d262308348831b1a440c6452b8d1e3362278c6532495065e00f819683471a4c0d144258c5e15c212dc5ed04b50f6e21283da87170a3c8eb412180c204821bcc1110f990d5e1c5881883cf47bc81c81e706f2240425882d10bca10c411f81c10cc2421c02f933286771a3419d42ad855a0d5a1edc0c107b513862a281a4895b19d425644a99672015c593447d8b9a0fda20cc231201d0e3620c852b102a0e320adc157053a056a1eed1c5237620dc80543b589fa13dc4c0434f823200941ca8b8280e701cc3554207871e15dc194400f89f6003c303915e831b116c9578499096905c617681710665062e822901123f504ee2318020826f07ec2a740eb845e4dd202bc4cb0a62015c0758137088a1784201847d08aa04ec09e91cf0f1a1f6c43882650bf504ee2e684550a6228b41e68ab7155a27dc45188a70b7e1a740b787d90fa241bc46790b50e1a412426084bf099a167409d90ff12b504ee12880bb0c0a42442b6818d09c104de22285e107761734349840b07421b9c10482070a12082c073945f100a16d402f86050cfe1974339856e81cf1a4c1d08209040e082c22285cd20a60ddc2549059280a00840a780e681d711f422a8531145a015c1e683dd076a282c46e88d915fa04ec09b85bf12d644cc0c786df0ece1f643eb87d1069e0d343868727209213342ce8d2d21fe52e404281dd0d961afc35680eb03150ed623e83b5217d11f627984eb16650f768e783b58f161c343c487270f1a1f6c2988a2d10e2460c57e83b717b62adc4c6828d267248f4184c9df23f229f2146d52114650a2613290e880af20c43fe8643076a015c46188bf12c62a242e1818f04ca07ec1ee828921fe52e40ee830901d61c8c146428984ca063c2e186430e161c3c3d087270d6a14e4146847508f20a2428d8ad4861307ec0c785c30d7e1b2c184934304390c26184808487bb11541cc8393109e13cc56d430980e20ee418443b580ae2b6c4b187fd031e190c29884f322661f643eb870d0e4e1aec91e91f91491015e41887fd10e6206c40f898d09e20d442e083b50c861a7402b87d90fae42d43ad8771241a0f7c1ee847d031a01c41cb80b5215521ce55187fc90631e943fe8ad509d62b6c36f896288fb115427883511062046423e4871a98228ca3feca03233228ca269c92b04990c2622a81fb04ca1ff4184873d0e7e42d43c68f9308f2134a437c3bb08f521a65808ae723de2c7a430c25d24e9164e224859290af13bc7b744a38946268c4d590450fc61ac442b89a8894726ac25189a5135241543f186b110af18f48bc893689473e744d589a70f4626a221ec6d10f92128c21e484f8c82449c23e4849a3760552423c1b302a9210e15e8154907f3f3c59f47b784161eda2c6c58d25290b3e1388649238a15641678fee9073142428584a928bd00f601e8e66906f19942bb4829886a176400740f3857a03ca413c31f00d51d263938748904b2cfc5a8878d0fc61ce48f386152361182e30586072541208631f85c522d102c60588e630166331240cc39507323d3a40ac5b10b52030c161480d811214be093852e8e9b0af49fc400d801a1d320cbc00d032d038600680e08cfb003433e41f3801a07ca405c00d18e520260068c188ff3003469c4117801a045a3e2c00d0f891fd600694448b2700342c94081801a0202226c00d089915c600685708fe30034518449b801a126a087c00d021d01be006806e8fdf003448b46ff801a1bfa1b7c00d06dd1efe006891e8f73003448c47ad801a40da3c0c00d11e9) (ReplayFast.packedGroup 6 0xe549198ab31cf5000e33b8691004612640c282ff0012132c33586830d02100c1e2874d00aa0dbc01394db05ea15d48c7814b02a6230425083110502109436881151222315c2688361000617e4210835714c6306c1a4805b0042316c0368c3700ea1abc84892330dd2075c0d880d9027d01d60e78ddd1c95015633b866b0d2200240c280230e9a1a0c24c84a70d020c3418780470aea000c319846109ae17e42e592bf06be01540bc891d27490156201842100aa19c41639357025e2dea02acd410e9e018c03384a102ea0b1c08a8bd30f222d7c1e88c2f039e4242011c6770d2206343e780a700ea01540c280091db61b54918811700460c342ba81ab09b61a04626866b0e9a1a0c08a841703e60c3c17f84cb066e43940ea85e129760a6c09083451cb2419c2e58063070a128463d80b1257e47e40ee809d00da044c1088dd5024a388a03ac691030a00240c6830d0aea19dc3e780550daa06ac26d8edb2462045c3408c4d0cd61d3420b830f0d06107c63d8337014e43943f081d501660774011811505fe132c04780c9244e334c29892bf284a061c028806d0226049467d4055830a3b6c00486770cd61a440c6830d082e15d40f9830f0d061a04097814b09be138c9ef80750b4e16bc8fc82c7211e061c9ba92bf1f621aec62980548357138c9ef83cb014a027c8fc87c0831b1fbc0c2c3210011045e6628cb302c232e2089c0b32155037e06f81131e5211c46cb411388ea11b46cd40df8c463cd2050c24b19bd01d64939357030d009e08894db022e0c741e483cb05020082004c0270bf217bc00486910cee1a0c91a80a100e902f613c8316814348d434882c1059608f404084db09ae0a6c25c85bc804f002417b80bd0d2219dc3408b5d24f2009c16382cb0656178c2d182492462247413e40278cee1a443358027123a01d663f84991e21009e17b8691087a328429482c50d2d002605e86770d061a0400480a100ea310c5ae82ff09421f0434883790f0249ec18c84991fc24fd4013408f872e0e64449402796ba132c1fc893f011e053c9188ecf03d601b45af8d4102260614623802701be30f2013c115004e374c23a8d5c830b045409280371c62009c71084751ad5049601b874f01b204fc37586bf02c23932089ccbb0226359c6fb84751c05044e08981611a39044e0b38e3281bf00dc01a8cf108ea3402064c1dd156502863e085ef03de18ac3c084d900d501d600487c11fc21e041eb82fc80131f0405e86910cd619dc3418681019201d415e836b00123f8442140098f821a4400485ef0bf20fe4259400988c6005400d84a10f82310c00484e501420c9c7858f131e1a378c6c68395017607745da8037004a489c29892d721aa13fc1b040a18b46023a03ac0c90f8202842d18075002e023c19480750142032408985e3017a24fc0dd8247257e07940c180de822712843e087f5108d037e0c381e526ae4554097815480eb032405085a30bc61284348866b0d020a0c2ba86bb08c20d1c2a3802105364b5c2fc8329211201d439b40a18192128405e86910cd619dc3418681064e3c2c7898f0d072a19e476880bb03ba02841418575082e11843128de3006e044c06f83f9127e0d6c0f581ab1e0d037e2f085df1a62421475e8f090aa6204455940a19e263c2c25087c1003e005c06f85e10bbe02848d3837d1a7e3af436b8f09080e26ea06fc3f9127e023c1ad92bf0e6d032605e868116ba450409284a103661a44064832718fd03262dd85a9045631fa05ec683017a30c404086770cd6032434886250bee17b40c6829b03b20ca46f180df0aea135c78840df8652061406f83ef1c5e059c69f41d9817a30c433b866b01921a4431285f7031a102c1968c7e817b032405e87c1251a3e7422740df8506037c0aa40c9817a076406680c905ee09f417ec6910ae6055213ec46328f9063605e86910cee1a0c1e283bf07920f2c22780cd0f8209f42ba823d09b6020205ec6770cd61a0c1ce818d017a111c28640bd8746151c95f83a305fa112c340854701790bf6033806905fa1a4433b83210fde09e417a84b9058e07540c38346817b1a44301808d0a650156302893f0b9a0e0a021d317036a02f402181b924a23a8403a8103023a01543db867c868f0d1c231870e8dbf04a436f427b84f64f1241bc7b112fd20ce80981a7216d20c65268b6315d5208e13c832305b908564a7895112a608544a58823129a20c427f89470c7a15247ce8948906325444a98823129a08544a58f9f129241143f186b1229e1dd44a3482392a6254441187d11431208e4a884ef1efe2d4210ac9530ca22544411863d042a528c1a591cb0a8e1e9a411c4f912a1207e27c9046903b05bca68481b8372221240ccf870d0d20560a284e4900b0dac9b147fd81f229f23e7c2c9024a10323abc1fb0eae2d4430a92428f9b4e4c8fd47a18a461e8232cc6591e291eee7d386a48f4319643c440138b92004a3c4c6432579103e8f6846a871b0e3420747799cd23bcc1978ed08beb13dc554450389b61ee223dc32d08f60ca2253c503094d14ae22986410a5515ee0b7857a8413536c104831c801f10d42ec800e8b6329148f78a3c87ab049c1ea45a18a4a174c49943d5a35a197c2ac42ed87aa335c77d416d82da0bb4199442d8b4217d473f84711ae50b0e3498779065a09e418d85a90b62)) (q (ReplayFast.packedGroup 6 0x1a72146c28d16710a4622c87a085072ce44c68b3314662b6c3ae8afc84fb0f6c0d642778c8e12a2133ccab08f2339a125c09b0e45092624a842a848f0dd48f784c8845716eca25421d978649f2100c201040a003210cc5792731056e0ad879b0fc652a20f7c15b1a490596605897d02c9061e7e5818683c72aac58d8b7f13a9077637d83e903e614020e9c6470b060452063c5c509f6340a013c15d03a648e4891802723be13a44af858309a21dd49ce8d470d42031a0e9c15d0fb61ad40e981dd02de13e490789731f3a4a344b5851912c507764c181d38fa23dfc82a904502ba00d40e9896c806b1f743a587db0d6a1f443768f7f0fae1dc431e816f09f21e648f2881f06660cd426084bf0d4a02ec0ed860f04b24efc38f803524e1074e7ce896482bb05744c187a312e905760b7928902ba201c40180d323ea1e6491c84c1097e1ad43e887dd0a3a3dfc3a591e506660cd40ed94ce82bb056c3f181d30e9605740b792391a6646648a287d120923e242ca86a712b625ac4b189730ad6251438b94f50c8e0854133874727e507660ad87950a3a0e540e986f30c7a48e48cc8d330fae10fc3b8876b10761afc01ace5b006a05a20ebc7dd0fd63e620e9c78f0fba215a0e7cf110a3e0eba0ddd1590fba1d2ca7a41b38b9a0a1c34985b305e647dc40b856b0a2e025423283f683631064060823103c60eac99a404d842201320a3c141028e478a0d5cb9d1d2d068e00c8764831b181c16f4187a4de097a0c2cfa923c905e622986510ecd058e291852a82b740bc358885682770c8c3498497228d04be1948e68824b2a1c541816f024a462c3a1412595120494822903b107a29fa092ca87024a1f8c3589236824b18f454341218c7a504208ac0030d0d03a627c87d281a7048450f8b27163a13e408a8aa72472049453582f30fae1dc431e897b287e18540698b2301b7151c9e9810a81a704545538b270242287c4bd943f04da185458e92390fa23f143de80db03f6171c27c87d9024a29ac17982710fae1dc438690b50c7a23e447e812f03121eac34280e9090211fc1a884bb01a62b32097c5c70c7a0874a5c94e70a7201c49b2834d27b90496593863d022a2a9c9e6897a822b25ec092811513a207e41298b270b8e048450f831f04e604ba092c121143e0c7c09289d104e625ec1298b270b8e3ffc0fb812f857e4892092c12127a2287a090c0ff12f5042e32385830e2503fe08587d11f8a03fc93a8aa681ff042c3eb87270fb21c3407f411585a60c7c50f897b02161f643868b2712f60454393839a822b0b4c18f8a1f01ff03fc4bd410b9f362c9a07fc0ff021627448fc8a6a822718fc7e8410b964e18fc13182e7247a08940c48d2081ff2c9c2e38253267207e459184f50431036638e83de81a72a9c593863d01a62c8c06c93db04e20bcc2b6849b01e2200206ccaa714d642844bd40d3964e160c4bd93db279a29aa059c01d002a03fc16c40b1816201ec03e905729764852058c09d284e415c2dd94ba81431ff458b409f9bfa218c6f9408b91062b5427e8b3280eb080c8c0406da6c6156400e85b7291d0156001850b0a1241d4045840305e619ac33b86830d02148402a891d084201b425a862d0a0216d46a3406d893246ec8a38c6118ba2f746368b8f18ca006c01d80250f8648cc0e98c0e80ab142c0458055093216dc41c405585f61b4483e8d470a01000e02a80030d2219ac036807509ae0a442b984ff02aa023402a869100da01d426b85730cd6000c27f829102aa48c4340809f0d220a441c782f30162178c050860481630c9c7348e2f02c634fa050c691040e4b3204fc5ef0bf21872047c32908ce0cb2045c4470b2501d6001807500ff0c7c3c04075800619dc33582f30d2209dc20b862500aa0ca44bf406d80aa000c33586770d061a0403a806d09be005c27191a102ae0f949ca8c4280db1a0c33b866b0006015403a882700d901d6348829d057a0e1c22d808080db000c17983290d0619dc335800300aa0bec1798691081a01b414884dd02b61b4406f931724620fd43e2406d85f60562006c6910276003202ac00300aa0bec340907d1862310a02ac69100060bec33b866b0d061a04036801f002e006c006807500fe03140ba8c3100c6023c1ac80550332153202ac01f05f605d4031801700360314618808f06b241f402a829f0115023e200856716dd022e85380de80ff01b403a800305e6209c19440758cee19ac00182fb003e1a4400b800d05e6103426b891d029649ec1948c0880db000c179806d123a052c0a2807f065201d203fc1a307ae1e0203ac69100060bec1798677081a3282036c4e500061a0c17d817500c630c448e907d018a0bcc17c868108c61184010807f193e0f042d4820506b20c941cf8e5500ab037c0a1873680532a2c570836d1495009e31e8cf4804713743dc40098d1246fa001c0030cee008c0c280090cd6009c18684170a19009e00186770d22008c24c818500121a0c3408429004e536c17a857509b21f0425083110a1a3f840ea84850da2244453192510146027c233808b0816006403688c103ca060c9ab80d30462172c1ad8c570aa2042c60d805500ea10d43308029014101d648882b90a2a35c448884750cc1015602a83f111ba2354145885080ab306c531839500aa01d46ee80c9194501d67268e7a80ab) (ReplayFast.packedGroup 6 0x196c1b18489022900d601a9238832f0cfc85384e4832b4d4c0ca92908167130425f8437016501f60bb82a8804b00946a281e880f701f43aa807b03a905de324856516f21fcc2d18355040102c6604808792fe0a0405f926d02ea3f8403380870bfe19cc33385830afa17ac2f881770c5a18d42a28241237a509c05884b1083a117a058c6350c5a02fc1a280b1084e07c43e183c316f905de05f824326fa31a42a28241284e065c0bb8d0908fa052464141979cb2109c5b9934c810f02fc0ba812900ce15747f0828124da367404380bf1fc249b494882430c3605dc2e68d09043a123c30241778a022b1c79c4087a5224df41218f370c4246f430d8177032e178c8f084711e72021c1f38500810f178c5e2942700f6021c2fc829a850302fc936910702ea3f8403385fd0bee17b4948861b01860a6c9be833904762e842018cc31d863cb40028f3a82ef02fc2a292150b4e172c2e681772975090ea4b824284ff049c3248209093e0b542ac42378bee030a11ac6d512fe0cac194823f135901f603e84110ea908ce274806b0d3d08c650e8b2123da25e2114c4f7024908263248493093d079e5568a73279a260a0f2c501158e332a0ecc32b06520b44a2841c98312134459641c7931a26044bc8b5312c10706a208a70837f103c10a41b98d2213fc3ba81110741026e32884f9013652320d8c56901c10686342881281d70cb411a80ea832f0cf49a48818832328741738a6882f7274c25e89c482cf10bc6764083963629c45848a2501062caa09dcddf1a76059c715411f89da1d5a08ec4eb0bc903868fc80e082030bcc18a406180c2065a07ec31f0a79039e1e483488003000460b40e580022e0206ec66f139d00fe316803e8183148c3c440bd89de07ba05bc64f104102ce0ed86bd03b61c8439a88e903f607f412c40a7a5d61eba04ec4f90c7a1a643ed86b502de146c260851d0fba1d2c19a833303b602ec0ec409b8b12472a04bc5db0d86009a02fc7e30d6248940134051897a47aa027c2710cbe16cc1798451091a0b7a026d2070e5e1bf2022c50901ce142a021c65114bd00ee0968352807309cc155403786122ada010c16f1555005608d811f1d25000600a8001014e00dc1668021130a08fc6344037802a000420c80a7006e261490a82d10b3d00de00a80010832029c11f82a10b3d00860f282cd095500560008021242a00e472b80010042403c0528eb9002a00e40538ec303420272010c0391d8600e405382331d72008472b80b70072008472b8233008a3ae2010c03900763b1c00080a7284e005492e8ecb1d7e050c0a58d8708e23b32000c039004200040218ec304663ae401b80458072029c197896f1d7500de01c800100a2008471280370122395c0b486ef0de61ce43f58045112e060447e4045807204f444f8ebf0072052c2798ecc808700e40008ec300420caa000c0a7000208fc02f4001804201440538097059a00048e280430b02013c0df80450099013e05391c5009e23f4435809b114d013e01b8039007602cc5428895112e174c22c804e816738ec114813d10a901360538001238a025c16680430b020084026931706420552026c0a7012e0b34026409b827a2ef2021c0a70002025c16b82cd02f60784021809b013206fc96386490b3e029c01d81230a5216946428fe70c01026e05380970002010c166859f008b02fc5f192b880870784060823104bd000605380bd082a108c04b82cd05ae02cc07e804303620eac15a80dd0cfa026c4f78001008a3b8c77b8ce31d5a0844788819118ee050c11440dd814e025c16681b124fe167a05ec03b1e59025e01d8f2d014e025c95892170212006c608859e812f107420a80a722fe127404b801b18224b242cf8f11014e46ec0a582a6812f107420a917f014e4674243810100ca071c026c2310b3d0086053804d23f2026c1018097047e536c18e828122e200841bb8840812f013410185e9013647e4053803900763b1c20a809729b60c74140867d22e1025e026803923f202f41198eb9012e395c0538039016f04ec04ec32f1d75025e05391bb0072361c01d8ec7242e052c24e80971d99013605e80a7007200ec05b805f1d8e013405f8143013a052c6c380151d9a497404bc4711d95017e168805f013a005c00a83c70392079c084405f85a2018402f81c100363072026c0a7016e4c5c05e830f0d2600e401d8ec7198e108c20a823701ca018402f80c1012e3ae428880391c4a00ec763830d014e000475d811d003603746c381b9009a3a720dcc66d033904763498ffd020619f4252837104fe0e3c2a181a481cb00e472b80a7013a00540d08ebb0bf20ae205bc0a70072039405b8ec281cb02fc04e8019002a039410440b7823a029c8db80b6823b03049db40e584f2467205ec03b017a105478d40bd814e0a8401c80bd270a08fc75f40bd814e4c5c07280bd05860b240608bf481cb212405340519f1a029c14f82bd014e039416b82cd0d2207cca4b861f08c614a42ac811d00a24e5c2cf4051878a06e42af805081cb0af41e280e509cd0af60538f9d00720a7c1688ebf0072029c7ce829f05a200ec76384151d92108c16a83c50d22139c30f84610a5220142ac8e571d96019c28a86711db6138c1d381531d8a331c1e988b085730cbc75c429f8b2e525a0f4c6c10db64f040f4429d8f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x34c27980a08037052c18d40198c0600042c68175043e019c34983390252048c07e855d00320c042f692890036012c66d80b102760c3c67c83e104ce084423c8eb08097069426180cf0a8d006e34982e10276080c1298cce803305d409180fd1fc21a4c0a5814907d20f8c318927b0162151c205831318ea023c32f82df038614ca000c5090102006436a91c5009600041f483ed02ad000628480a300020204038804b1fe2020c00d91f900321b548e285cd0d260a4c3fd8da308e202141f383f30f92055484a830f0216214c14d8093020600741ae8e2700e9024e9cb8075865e23ea025c0010a12028c04080710106006c00c86d5238a173403a80850126012c3e491c501460b448728f6b1a162622049d1c50d262624318830f0f91020e56e8ae515e6527c578407589d210b41f58b9108da368200dc50900321b548e280a300020204038869302120b048b892b1020e475c8c380b5003a006c187808f00ce01940ce834309a2016c1ae8075010a10b49448483172209dc04185c708de433a03ac4e90c62012c688826a80331424000808100e217343499251035a01d40618093003202942f1882d0dfe24fc30285850d0219cc9c3857f077a00fc04a84e9003620d40b98c7b126209ac1978e52814b0cb441b40198b9a030c92886930cbe09e48fc80a50a8a18dc00c81a300c6216c93e40938f6247e410b40859d2e06ac0f88ca881032b1c28081e5035647149d240018a1205bc0008501158e3a5a000c16f1cda028c0388081010a0f340b780ab1d260c7c0a88153000238746be8703198a151c268858326ca04640ee92c71fee3a6c36588ad1cad02160b7817f1d2e08dc27c9289199e34bc0c280928103028c34985e304060214040817f063e0f842a38000810b119c8fc83e70a8e475c00040718b9a1a4c878839110de4c5c6414001814605bc7498e6d000205fc11b86d5238a0b0c69440018a0217341e684e917d202ac87e82ff02a2054c70e8d7d198a035c03880850d961b1c36786c90db21b8c374876d01da04fc23b8455097a11d425f8e8320a607741f38b7300023a1c746840b069e10fc0e58d33076e42fc3fd8405034a25c4254878b0f622eb41078b4085871a4c040817f02ae0c3c12d42c1842e1f2215fd143063e061c1438b5c8573172468c40a381461a4c297850912720a44098929720fa4d7c48242918a120792051c6930a5e141c7e58c7903ca1b546848467014509de87e80d3165a29cc58589830522289a135ca27144a28342c78a1684bb51ec58f4259a0d6001a119c647204907060e0898083ff009c4ac417992d24ff44bc417188aa13ac41f41358b2a1674132825d0605049651294f714e103ee07d808b162e05bc092864d0cbe02849004125800e022c0b7920f0f2e1dc47ba81d3167103ee55b8007162e2c9c897878f20f2026c59340e18c9209da04dcf851319001e0038adb000e0384501809b024a2b5407d91f9149253d47ed896281f7001c56a80e1140618fc4da881d12c5038604d8125000e0c7c13993d1228608cc4b1826b27de07dc15f87b28137038404d874281c3001c45f88c30cba4f245668ad502de022c91c87db0d6a3e7455e80b30a3616fc25d80e0816705bc91c87dd0e960cd419987db0d6a1f447e2851b01661f4a070c1d315ad026e003949115a9001e09a80fb0136001c01385c702f202f40b781d701c21d2c417882b135e0ccc19a81b103b6095c27c91df131e1e643e987d102e212fc7bf9045212105e6003802701f605e209ac0fb000e009c09a817981c226c209ac007004e03ec04d816f03ae03843a5899d1f72475c4c740fb81f6026c1018007004e171c09a914302f2278431f8f9b219e1f445228f7f0afa415482285b10e8505e60538006826b001c07d809b14820a2c9e889fa81f747e404d40e183ae1adc38885c70bb6479412981f9250e346485b90770fc6086c2ad86b10d96439c37b9330815b18f4328845320e5026e056809b0e86038407d828f158e140413882f30c8e19942a3858302161fb42628c550d7503ee0708647000e049405682e301361d0c33289fb0c7a13e407d85910fe61f444ff85d30d4503ee91c800681c3026c3a180ad024a03ec147800703ae41e40c087e30d62439c070892081f7001c09282e313fa075c8739079295e1f4204dc0070c7a049432886a50fc6185c04d895e815b03ec10a8125015a001a07dc1251726001a070cacf09de2b22056c61703ae1f8ca6f400792c2001c52380ad00ba0492056c0ad000e475a056cad3000e291c55c8a00800f038450082b515a622ec45c816f0572049415b859b00b21aa44d9874521ae05c41998ad905d640ec2e9864f02661f8c3f48b750e721bc409a8139170a07fc0bc8ce108ae1ab4003871f0dca096407d80ad02d10ae615c8ad302de06144b040e184e21924569865f05e625840708691051e15dc3a1845108c2118c32886a50fca1dec7e384b706c603d40f491bd05be2b640d383690d662aec4d983c50bc2206c100823f03aa202a070cad315962b1c41280e102490af66829204857347e44d9427d8bf209f20ccc64903320dea153c57d0cb60452150c5cd07f90a7e3858686850331f45ae4245949229ec53087cb14a9090e33f8cb08483173424f827d011e1b4210ec245179a49441fd41f1a38a32da0f4c05b0afa) (ReplayFast.packedGroup 6 0x2401580731f3a4a340438006811b2bcc05b8a04810f1714292863d2246433c3e88aad0bba2bca039c02b001201cc0dc8027000e171c89180ab0c7a1f6486790b50e1a289c12681c9057101ce2eb85250aa200ac195807316162ab40d4865514e6114c1b98a270df24d42039c64f009f0484013402b96662754004802b1556013c597903b0fd61d2c3f390130e1a193c348898103f2094c35987df034e29c40d882790cbe289419890ff05ca2cac16f81d3128214ba027cb330bb643940d3898103f2094c35990b70ca6194438a8a7116121c240d88279144a250487f8b2a80572ccc4ea81fd0bb6493c4c082530662416c08d87410382242448580090d2200ac308826f04ca484418386b3144a1f9c3f281a703a20a3c809877b21ca0bbc584826d009e41dc597873106ce01ca015cb3313aa0bfc2ed81c10056197c4c0825303fa432419593a08057098409540098012142401580a30002021c4898b33163a243c5858027011a289c31f911b000e2ccc68a807115e50236349831f01fa0a1c0718f1d1bca3c8483e8edd01760e5407b82551a2a1102043c009010e023457f865712e9023600487a3010f00ac000850916362c243288459010e0c7c07e828702ea031483e8063017e2414578924709d2012a043cb090ca226040b580871a4e14fa043ca251612157453886d3242e03e41738de08057352c01587a315fe2a8482a87e30c2e0572015cb1b16122aac09e84d50f0d0026004802b1636021c555808d165e41d457893b903c60c2c86b8a70811b2aac2e9864f2271021e0158b1b0ad628943228981144a1a4c22a8087165e14942e9903b0c9e2b4416787e7226a0984538870d2026001c8fc89d503161f5499c907715e20b945958091088a042c32382ac810f439483a81a715e241140c587e513aa1cbc86b8124805718f43d189750b8e45e486787d116323dfc83a849080132ccc58e93c9155a009c2e3802b15e641d4598856b166613cc3d987d90e1a1f5c2e38455144e015c0048b2d14e613440c48d1923f2275a03bc27b033901b62e284fd0c7a472a005c08d001601dc058400b811a3f2c9378675024e30541ea806d001616b203bc08d00ee3f2c93785e10cea19a43418087074a33bc9b9937126da17dc3f9847b0862181c065838c810f023403b8c79010e17dc0f286d50d220e32043c08d010e01dc0038c791f9649bc2f0867f0d06376c6158aed246253ec01d8bbf18ce04342808c1b15da07cc63d8931189a045c1bf855101860cbc74140c387a60e4c6248c6f01910236043807718f23f2c93785e10cea19a43418509213e0f14297808d0a8e030c06680d7007612b402d945f040e14843038ca681af001c06b923107a2054c0b240d782aa033c186815709ae0a52067c32b06520c8440d819f0b0103363348c7900ee021c284909f0a5e17841e2808d01863f2c1d481d50bee104c26480e7025a12cc0aa830f06420804195408da4de19a41d28b4b26e61aec268893f011a0a5c0aa40c39826001c36892310186298c066866107a632ba066c16117710296197802c810f31e47e5926f0bf2021c284909f04fa18cc1e2852f19d616f436840878c0631e4937806d0162419c36a406d8bc219fc33a8669024e091c03640779f9649bc6ac807716e643c460a9067010d01de6ac850900ee0292065c62f05bd030e7378cbd07a639ca060cb2b16722abc08f8b20816b28945a98a1c812749bc04980071ab201dc0528509012902961dd84450b9a178434884ff17f6123c257947726ed01de1dd8d59088a173493785e10a8e13441aa8669012a142484f863309fe2fec261807702fa003204ad0f10722419c634409398f20f340498547074a1324093829124de024c2e584d1079a151c6478b4b074a45ec63c8fcb0bc21a4404a84b302aa19a429d40958d221382049c3cd0d0612ec9b980a106a202540498693078a02ac05284e9011613dc1da84e50d162c24512861f08a2189c32882bd01820f544ea882314e102ae0d891d6814b12ec05083cd26e60d4404980ab18f205bc0528e811d062c5c26b84531f5e0a3402440ab89762c244c0845300920a8c0c7856d144a4f4415f40a5897605bc5548e811d06194c32884d714be19d417a40a196562c3c59c84f70e0902561e68c790d0612ec1a88093078a028404a8aab156e1c1454e409586a21a4404a80a51d0639bc26b83290b660c8473540a58c8205bc5998b09035e53ac2298a2504c201240c4868481430f341a880930d2231e425d808b09ee2aac05084f7155612ec29186411612114c2458a710d160d441e68e6f0656435c59783b50ba640ec0fd84d30fce0f3c5128cbf04fe48c462340a189ee2c2432884530d4a1f943f1877b0e720ed440787bc812b3bec740832f1e523b9c2b7832a8127140456385091e95023e5158af7155e2c3c67e8b38810b023c34180850652023e03580a2810b023c04283bb0a0a3c42042c08502623c3c73485130ef2180c785408f877e021436f8131024e057c09794d51e1e144c92884451e15021693784c9089a0e9423e40838946094c4aa401b8196006a00cc0cd00310206013898a80eb263412989de80972b1c2e683bd0b062faa00dc0a3000205d409180671fc215740b58251222a33ac2f185ff0c56188488286e1003602c418080eb045e120c1c082e919a6)) (q (ReplayFast.packedGroup 6 0x4c147802504f22504141402580261a84009928d0026009430f918e804b2c5c4ef801303722adc347865f09fe013451982650f8e1cec3da8b3b0afa009408a84df01261432026c009162e12f400981b9065605bc00a807500163b82009cb27009a2c5c070800900a62adc3498747131a004c8fc83a113be2bf43e693fc8027013458b8053156e26340048b2708aa001c88b878b23f2277c027801315fa015e83a8b3a80a72c9c00484eb08aa2c9c09e84cf0f1e41e404d404f8f9a1e72026c009164e13ac2428509097a01347b1850102de01448968ab700e22bf2026c09302de44b457e404395d6015c57c403d8b7208140be820b053100be3298042805718f414e4025837a439200ac015063e15a40d94015802a09c432484ff047a143426f85ab065601cc5b09350802b01342858009002a0e2408092970055005619585e30a160bcc32f82710b9a00242d9801510360b7c11a8239047e06d40a3829b1012014c63c80ef102e042c06740158b660cac2f182f30b9a09fc16893db020217fc296804f002a051ca13814b04560a8200ac0e504e20a1401e801502fe02e435581510d0a1504017816f0049013e9ed85ff05e609c47f782f1093605145fa404d8a1631a40268c691ff600240278f110f92203488f8030809f31a4324865f1ff60dac179812325723c443f6814b093501362d98ffb231a0bcc32f85cd0c92178c36682b308e6117411d85290f9100fe01385c7001200fc00384fb22661f443ed8f7f1f8a1ad4026804f22ae49d4549404f8c7e013a026c027007e001c00484fb22661f743a587d11efe1f6485a85e30b8e18fc02692cb207641140b787d302da0cd4219843b0872094449f91f910ea21e406481be809b009c01f8007001213ec89987dd0e961f6c35a816f1f72455c8fc8a54807f009c2e3863f1f361f447bf803f009a013e17192cb20762a1486b904514690136013803f1f361f447e2904924ea013427f85ab0ea2137a026ca9321c603fa01fc0271f361f447bf9049001206e423391f9076200fc7c480fe807f05bc82280bd106100ae0b78bec801300ac004804d0cbe435c01f8b33165e01e459591f91556017c0278a2480bf1a442f1857708c2080402f4079807e2ccc015804d21ae2cbc2e985250d16197c00486910bc601e432493d105e60a3c2bb8aab1302118481d81fb0b8608043f387e30c260fe41d88007053e4e440498af080f300fc512802b009a47e45558b3321ae2cbc027c133130100fe015804d21ae002401f828f23f2013c03c8365150a0b8c5114079809e00ac0268009007e0a3c8fc8a27155a009c0c792751f8a0a22027c02b009a002401f828f23f2009c0278a2702262ab2027c0270b8e00ac0268009007e47e486b804f0d2e098431e943f219e2a12027c0270b8e00ac02690d70c72191c8678b28807f0134015804f007e47e45138aad0226009a01fc04f009a197c00486910056178c2bb845108c61184100863d007e001c04591230fae1dc402f8b2d27c652fa02fc6910b961eb414d404f80be00ac02690d720aa505a026c079011a01340278a7314b227a482a87e30d623e6c013404f809a023403c804f144e2c2c31f92070e5a1c940618026809f0134046865305161ebc3f186b121ce28842e5804f172627ca027c04d011a00240158203009e0ffc2ec8a04809b023403c8b33161229c40268a24811b00ac9e8808d166629c455580970f5d023601593d100f218f404680b7155a502c58540b780564f4436292cb0b8e255a046c009005601e45398a5920aa1f8c35886a1011901e605b80bb0012009c03c86490d2e0984a1f4079816e002405d8027019601e4a5e80be819702dc05d802714e6289c850863f0e761c9c06140bb80123e7405d40c58c7a433a05dc0b7004e03145568a3901762a32062c0b7004e002405580bf14e6289c31f80c30e4e30a2061c2e704c608940e4923c817f02dc01380bf13d2293c8cf8f9a817f02dc013828b140a02ee31e84f0816f1974004802b166629c405b8aab01563e740dc8a2513022bc413182e71faa1f9439382251656172c2a386470b06102c08a83c9273d02de5388269166600244c0929d20f21fac7ea8f9d15e1025e3f1873921422602043c09327b501e61b68707132a293c83a8a6e80e706c4195918c8057021c039802b001201e459885db004e171c0c58aef1f3a153c5834079801200ac04380b70cb6177c34880970b9615e405f90bb0ac619243f9936f02ee2de427f83bf00f22d8414788650759025e004802b010e02dc04b8b2d0c7602ec33181e6817700240158087012e02dc5568027165a1ae451386490656016c872857d022a414c7bc90d50112239443693510d0600ec64640b7812e06e40558027000e289c0fc82530cb602fc5e88b2c812f176c04b8027031602dc05d80ab018602fc67991790fb220cc87240c38c9a013a05fc6470b1502ee5468f9d152d02de82a86510fca50443bd86390c1207a2043c02b0012021c251893b13ae1b0c30b92a50fc63e7482a89c2810f00ac4eb8009004e02ac4cb8f9b0fa23dfc82a904513863e744db40738056002403989d720761f8c3588087094606e4046c027000e13f43d9408780e600ac4eb8707127501ce03985d70a4a00ac0048f9d010e0e2c9468027000e07e4129808d044e0ecc4228714810f) (ReplayFast.packedGroup 6 0x448c42e8a9d008742844b84037804a160c0cc8547002600240e9817709760e945a58e5917762f7c01b804319fe17d40034043a31e4e7a01bc46322f613fc0378156804b13440cd85830332151c2e580030d22197c2d9810b08c2118c1d2939f001a2f7c27f806f009a173a009c0090026009432f84f90c7a48e43eb8771008600dc348800300d615dc22880db0026002427c863d24721f5c3b886910aee11449df84610362192400187a700ee23b44b98a9f01661a6c57189c9078a002c100829e80ef004ca48800880d7004c0049491004a197c021803700d6004c00492390fb21c3450a8b1100ee2a7c8fc89c9267225ca03bc013001248e43e88fc524ea25ca035c0030a8e134408583a524de13240938076808701ac06980250026002427c863d24721f5c3b8801f08aa022c009807908aa007c00492390fb61ad43e890490fb21c3427c802702de2a6c88b85c70bce13349ec8395000e16741dc94b7087e1da436493650bf6086c0c4825109a2351c021408b8c920bcc9ed87ed09764ec48f1406b804a0a3c0358945004a0a3c035886710d6004c31e800909f2171c40e899b23f227dc0598f9d141501ae22d8013001248e43ed86b50c7a13e4013881d00d6463c7ce800722ae26fa035c0131f3a00fa012c009004a004c27c9491247229843e8809d03763f140698a150156022a012c00900d6009203ccd33001101ae00980091f3a01ac3248647251a001c27c802723be1f6c35a915700f101ae004816f0006004c04690250fda12ec048806b0652025e27c8f0e812300240b7801309fe031c003408d88b615b42c1809109fe0232048c56d1f5a02360098009000e1464346408b94c225cc8508a9e80fb171427d83cd12ba480c21a87d90fa21d8c7bf87f7048a2b8c7be8a9280f32be42f98a0a80eb17cc4f2407380262c94660817080bf004c0b883b714121664529405380262a444598aa4809f25a454890a114a5012e5a6814d0b0100e619783d8803f002400f8025804a034a00fc04f00121a042be85870b0615b400f803912f2012c0298aa4809715f459285d30b062c842e1856d2882182c99e8a690f3e09c429b818900ea096201cd2390fa23dfc7e28039063e40f40c08a84807348e43e88f7f09f2017c02593450071012e0f6804a80bf2d3481e818904b9012e533836508d5007e2c1801f29ba01cc2be8009017a013c34085ff0bfa17ac2b690fd009601d4130827100be08544ac8ba512cd017e87c805f03f601741818a7908d61cec3278455241501d64ed86850935017e5428aaf0c9e170c22a864109d608b419d916f152209843cf83bb0341012e00381c70f4a030200fc0730afa002405e804f0d02161433f85ff0bfa09d400f89db055e1a141558143029a126c44d804b02ce001c0e380750426083408f878b0b422a1200fc17d009e09d400f80090d0216142c385830bfa17c459f878d00be15fc2db835d00ea301ca6383f7029e0aa203ac79d000d017e004862d00be1c2a039c04f0d02161c2c1805384e60c7c9a282aa809f002433386810afa160c2fe85eb0be215b402780bd21f2014c2e9864f20761f9c3f490b520261ea437885550aae0d8c039807500f201f481d87e7216a47b44ec816f030901e605e8079127a01f68fc8ab9037d01e60d382210ee609e416f80f502de05a411187ba80eb40ec3f390b50fca193c03a8aaf0266259a03ad1ed12b2099442c4073928628ac2e1807500e64b644fa407593323e2c83b83b1076e02442158a0880e7102c02fc3b102e1014e05e8a2f00a602f44c58b35218e1ca450389dc80a7056c542898b17e62cd2027c053009e2c9202bca1b05c62a12029c7a700a6286c58f8b5512ed014e32785d322d20d9420d404f84624aa43cf403781a60024012c09d002700dc2c1898d0b96004c53e8009004a2adc850873b1f8a1dec3a2832902de42e49ff82e504a201d42f18605009e46bc58b404f8b06191c11987ed252e39a2026c44d07d203c40ab4025809a1974004803709a206240098a7d015228cc3228024809b00240b7801314fa2c5c32c84eb011606e45934037806e263459c8523002629f40278b27009a2c5c22c91d7156e19049da404d806e014c0278b39131a004c53e90a104d21cec39f878d164e43f4320804c809f013c17280370c92263459c801314fa1a440558329156e428439e873b1f8a42d43a280570cba116c20b87b9001209d40b7805f0112082409781df0aba205403e818280bf1904004865d131a170c00981150ada161c2be85ff0bfa14d483581c51f3a4ffc1a58007043a01d202bc01314fa058c58b404f806e2ce44c68523002629f40278b170c82114c9da801323ae2ada027c037131a013c029c56b156d013e0048013217229f2026c009002629f49fe845515fa46e402b40379672004c53e8a33051a190c004802585ce1d2491e4013856a004c3488025000e01342f083c5009e0bfc7ce91f9036200dc4c68075012628cc0fc8bd11672172c268810b053605f40f5404f809a0024012804f00263e74026404f812603ea026c009009a2c5c57e8025000e004c3488ab51672172c3af8b3b0cc61fcc2bc861f282a07d49b6854b18024b1a026cafd004a001c009828f0506013c59d804d0baa14944c68a33156e50f439e9274809f172c0db944d0af208649b68efe809b))) (q (q (ReplayFast.packedGroup 6 0x2c0028505001a20dc3e4400d80160014000850506563ccc0048c791e6e143c0e740058016007c00484451a8e14241c483908003002c000850900e100062e6800b003e141400285e30002006c00c8604800b002c0098009000a1e8c91c87d11efe479490289c0800b004c325800b0146002435387e3205e05e400289cf27fa26f2002c00b00261a9c3f2877b0fce404c282801f001242dc0d390e521ea01cc3ef8005160a52d45704005897a3f1c7b384430009002e006800b0072001c00780130af60022007c00f0cbe000c00b854703a600a40114017801e004c004801d161e18f489287d11efe3f148f2801723f2271200ec03b001d002e00e8025000e00dc1a8800b001213dc34880130d16012432884bd08a63dd478b876f0ee209843bb8797005a12dc28d81611c7d012601b800f003a0094003803b801a004c004803b02de012c02489c6809706144b840499426435c8fc8b13153a04cc4b8403b80260024a5687d11efe479481d803b1326435c508403b801252b43ec90b50026093401a4037801e00742a38025000e00340098009006e2c3c507816f0f3200d41718185153247e40bd40378012004c25e87990141005e0c08a98801700ec3c084610c3e0024001801d0a8e009400384f71e463c6426d8351006e178400580168077187c007865f003a003434884d70052236c36f80f2806f11840068003002600240ca808f00b648e43e88f7f20762a1458682db1451009627f8edb095e143200ec00f0cbe000c011801d231e118401d8076803b000c00e8037214d0076001800f0cbe008c00e8025007700a40e94025a6e64a8c310401da6da016c00180230d221aec5ab806300ce01a41d1833f06be007428681030bc210ac0c682dc80471a4408781f31db60d7c01b8b56802f4a4415385fd2706109a007c00d0046000c0128461007601dc30f80130652165c05884d70a1a00a42578017000e01b4007402380060094230803b00ee003400980090092008c00340498d2213fc1df932d08fa044412d403b804a189c0068003001200dc0e984ff010a00e60dc8320804b00942a3918f000e4db402d80131776002427b800d155205bc3fb87e30fd61ac43a59123066621741738ab0805b19a433a82948053002c2864025a31e001c00680130012008e00780a700da11ac10a865100e9003e0048013005e1a943f287eb0ee21dec3a580231eea284ca7a8a5e801b000c3488025001a16cc0078273063e4f447ff877d0afe0a1c140400f8d2200342d98009004a01e400384f70c92004c007800b002e0a9c035402388d646bc58740178c9a2eec2be8114801f1a4400685b30012009403c800709ee192400980170cb615f414a811504c212ec007802f005a01ba007c00909ee453c00780ad0fa2292c9a38a8a802f005c348800d0b6600240128079000e13dc32480130d162eec01c86410b820d4401d818900460a541308049022a12ec016852708a600a2024c009004a01e400384f70d2200342d986410b820d442b68535039a51ac3cf8fc5009d008e00383510d2216cc00484f7000618a433486670c320abc3428143029a04143a98197013e43cc0b08e40802f1a4400685b3004a01e400386490bfa500c00b9475022a196c01c8351004500ee0c9853920ca514a011c3290a1a3caa00bc5fd086600240128079000e13dc32480130016045432691850d49003601280790006003400b85fd2522002ca3a400d801a009403c90a708c2189c004800709ee000c2dd83c50046140c8a1819500b6528401c4017801a009403c90a708c2001c001801709ae209c024819500b600ec01c4049801213dc194800b0e32037c0a082b08073002427b8013007212f45878adf0c7a152201dc01709ae209c006802500f2429c004800709ee0d441948f28802f00340128079214e001c03f8017009200ec1a88f2a809311840018195009215f4005929080934e0c8da9290807711ac00484f70026016ca5d8039097a2c3c1b68a988073004c2358653001200b403e8af6805b20a4004401780fe0ca4006c62700ca118431a84510012009403c800709ee192400186910026003426b86850a0606247bc819f02fa0754872829f097646d402494bb002e003c42f8b0e802f2bdc0268af4801b005c03c90a7000e000c004800d00764f6c08085ff05da00b402587ab23ba050c01c404b8202118c31386490d2205f413d829f2572008c0bf403b801a005c2318627000600ec13d92b9054900ee7e5867f001a005c313806500f2429c31a8007000640b44ed8c7904be13242b083a9014a0bb2006c017056a189c0328079214e118431a8007050a000c26f800d068e012c64887ab23ba276c0a1808b0cfe3f2c264803b185a0e141d483d905da046c1778733011a17e43e28186811b306c36080d5192d022e32480030d224f6c080829f0bfe03443df40658b0e49bc613404ba9ba067c9379290802f06c423186270c6a01e4001804b1ef2463416f8017033e019408140178c4e18d416f9231002e05f49ca81d880f3463c27f800308c201dc257877480ef1d849bb9290806f160c2a38461273e4a42012c0370c4e463c012406f9522294c02e8968809b18f48454025800e002427b8025006e196c3268013155202ac026406b9552013600484bd009a1f8c81d87af14b9013625e87390d62) (ReplayFast.packedGroup 6 0x279a001c0090026005459f878d00020034005801f090a05bc008800316a64ff400389bd162a351c00289dc800700240b78003030a004a001c00d002200240098015167e1ad43c6800f0006002c00f86932512071c28e85cd02e205e421983b10bc2351c1d08409072215c4022945e802b00340058013001225e40b78011030a273a008d1f9000500360058013001205bc00a800d16c629a2006c015001e00240b7800d00061a4c0098b631342080c02f8b5300210056001800d001e2664101800b143a1a4c009800900be02d4008c3a1000d003e001856b00010036009800923ca1f9439787e72026000432e800304420cb4020816f001a061410a86530dea0aec3958080801b27b44a1818b0fbe282483a8a2e80170004001928d000e3e740098009001a47e4007864b0d4e05bc3f486b5001625a40c289bc801f002400980030002003422d82f50c7209e44a0838b23f24a340038f9d09f600ac013806d0b221f643e8860d0ffe3dfc8f289b90be62642006c001251a001c0098009001a003c3d787e30d62453a007c00d0002000c94680071f3a0e2c10a800909f605bc34d8519133e00fc4f1400d80024a340038f9d002600240068a5302de176421a84f72431003600480130f5e1fa435a800100064a340038f9d071605bc5b18a09001713dc8ab40038002000c7ce8009001a13e400981ef0012000400684f9000641d400780130016255451b87b30e3607b2005c36d14ce1c1c10a4003801a002c32480010cba004c00180150fda17c42f5801f0b0615f4348845b0f721e9c14d81f7018a004200ac00300161924000865d002600542b6801f0cfe160c2c3857d0d22116c3dc829f03ee00447d183dd05510046000865d0016192420b82610026003454294c503ad000e00783290016000c17c850b18d212ac0084015801e0ca4006800b0c92000432e8687102e12ec80c8011002a00240078329012e003200ac00909fe001c63f816b018d004600783290a1602c2007c00d001619240008009051e0bcc00f87ed09f2003c00a85010a163c8a007c2f30c921fb440b827105563fbc38990750021003600586490002003483a800f051e0bcc138801f0e261fb47f782ab102e004600b8011098a131c32e87f1007a006c3fc844901320064121401b898e13143f8878300c207849b9824b28a10066224922f015d005e32482f30e26131426387ed20ea351c3f8801186561b72007c001001600340078011098e2a3c00f8d47098a1fc404483bb0c9241f400b87830e021b9c3178240802f11141dd85e1176e092404a401180022a3c00f8d47088a19240049025008e48d401880550e31003e000800d1f3a001c83a80130012071c5a98aa514d243ac592400d8002003422d918f0012001c27b800700260004006800b051e002490e806e801b002c0098009001a005400381c7001e2d4c574400f803e002c9ed84bb002600243c2813715490036004801300a6003482287e30e7240bc9fe8a69214205e2006c01300122ba45298b3f02e241fc3c685950c1605e2005c013001205bc00681d70e960ccc19a81db0016003c008884d109600d43cc80a704ae130425f9008802318fc00080091f3a00fc251881d03fd002e007800d0016002400989f102de0a2c31f81d7146e1d2c19a80350b8e020c86790d700ad003e00680090eb2004a006c00f0026003400580590e8a004400c8009002600040b78f9d002d00664f6805d1285005e6688a530bb2218410a401180120644869400f801a002c009800f143a0adc4e790d7164a04cc4bc400f80023e74004816f00020024009800d06821d6c85a865d001e074c0088139251a001c00b8a0915ee1aa427b8135056e134c1a8906b0b82036200bc0070012004c02c87930682166c2ec8fbd287a516a008c011208a1f8c39c87bd226e250a008cfbb141226f413290d7060a174c57d400f80021a44004801300b21e4c25d8089098e12b428d84e902b10036005800900260004552802108b63e7454890450fd21ad400684bb0a36463c114400d802641143f3875b0002002432e81d3155e3c7c94680068017002400980bd00264b640048013167e1e343ce80070996007c000802100a641d46a38a85000b09441744001800a002c0008ac7000e004c90187d11efe41540028013001202f4002800b00022b1c00392030fa23dfc00991e520761ebc4e0800d1605001600080070016004c004800516a62c12002c0130ca2002c0048001158e11a2000c0170016004c004800f000a000459f877f0022014c54e844507763f245e240118012005c0098b3f0efe003c002801100b6435c1b1802f0d4a1f8c7e3801c8023005c007801100322c4a008c0130012003c87a86a50fc6005c00d801d00660014007801708aa004c00580090d4a1f8c00e800109d605c425e811d076200441b18433178a01ba00ec7390086297a00dc0130016002400790f50d4a1f8c00b8455003e006c275824f19c22b840438a128037005c00cc0510011005e00580130012003c000801f160a2a9432881af0d4a28743f287e30ef61ce44bc8fc721420d8c534805b27b62c94049836915d1003e00280010016004c00484f9017a477c3e88f7f240a40ec54a8b0306da003686b8a56800b002c002850500020cac634800d00f6112c3e4855d0cf602c2006c0010656)) (q (ReplayFast.packedGroup 1 0x5740b785c703ae41c43a583350666094417284f901d21ecc31e8799014e10cc3e8869509763dfc11990450d4e21a42e886050b9a001c06e85f30022) (ReplayFast.packedGroup 0 0x1e0024009800b003e000c05e8001090a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29120 : (runProg 6 (evenMask 217) (s29120,get4 s29120 0) p29120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h64 h77 h78 h86 h96 h106 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s29120 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4148 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1062 117),(R Z5361 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨(R u120 Z2904 120),(R Z7284 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z228,(R Z4344 u112 112),Z228,Z228⟩,⟨(R u121 Z1280 121),Z5523,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2161 42),Z6638,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7464,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4650 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1464,Z5790,Z1464,Z1464⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6909,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3503,(R Z7720 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5176 u86 86) u112 112) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z6110,Z1816,Z1816⟩,⟨(R u124 Z2700 124),Z7087,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4188 u86 86) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5397 u112 112),Z1129,Z1129⟩,⟨Z2021,(R Z6454 u30 30),Z2021,Z2021⟩,⟨(R u121 Z2934 121),(R Z7315 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R Z4416 u126 126),Z330,Z330⟩,⟨Z1329,(R Z5559 u112 112),Z1329,Z1329⟩,⟨Z2226,Z6733,Z2226,Z2226⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7502 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4691 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5826 u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R Z2480 u64 64),Z6934,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3550,(R (R Z7760 u30 30) u47 47),Z3550,Z3550⟩⟩,⟨⟨Z914,(R Z5220 u126 126),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z6170 u77 77),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R Z7149 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4246 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1174,(R Z5447 u112 112),Z1174,Z1174⟩,⟨(R Z2055 u56 56),Z6518,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7373 u77 77),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4510 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1368,Z5675,Z1368,Z1368⟩,⟨(R u42 Z2255 42),Z6787,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3355,(R Z7601 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z689 78),(R Z5076 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R (R Z6998 u30 30) u47 47),Z2602,Z2602⟩,⟨Z3596,Z7803,Z3596,Z3596⟩⟩,⟨⟨Z964,Z5277,Z964,Z964⟩,⟨(R u117 Z1907 117),(R (R Z6254 u30 30) u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z7192 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4296,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z5480 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z6580 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),Z7430,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5723 u126 126),Z1392,Z1392⟩,⟨(R Z2344 u77 77),(R Z6852 u31 31),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3424,(R Z7655 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5136 u86 86) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1764 u106 106),Z6022,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,(R Z7044 u31 31),Z2658,Z2658⟩,⟨Z3682,(R Z7840 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u68 Z999 68),Z5315,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1951,Z6322,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7245 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4162 u86 86) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5371 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z6406,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7293 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4352,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1310 u30 30),(R Z5531 u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2210 u47 47),Z6654,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7474,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4665 u112 112) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1472 u30 30),(R (R Z5800 u112 112) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6913,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3528,(R (R Z7734 u30 30) u31 31),Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R Z5182 u86 86) u127 127),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6126,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7108 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4200,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1155 u31 31),Z5403,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2025,Z6466,Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R (R Z7334 u31 31) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4420 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R Z5567 u112 112),Z1335,Z1335⟩,⟨Z2233,Z6742,Z2233,Z2233⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7522 u30 30) u31 31),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4704 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5838 u112 112),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6939,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R Z7772 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z935,(R Z5233 u126 126),Z935,Z935⟩,⟨(R u68 Z1862 68),Z6190,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z7176 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4256,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1178,(R Z5453 u127 127),Z1178,Z1178⟩,⟨(R u120 Z2066 120),Z6526,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7395 u47 47) u77 77),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4524,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1373,Z5681,Z1373,Z1373⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6819 u30 30),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3373,(R Z7620 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z693 78),(R Z5091 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2608,(R Z7013 u47 47),Z2608,Z2608⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩,⟨⟨Z969,(R Z5284 u127 127),Z969,Z969⟩,⟨(R u117 Z1914 117),(R Z6278 u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),Z7196,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4310 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z5486 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2143 42),(R (R Z6592 u31 31) u47 47),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7444 u30 30) u31 31),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z440,(R Z4614 u126 126),Z440,Z440⟩,⟨(R u32 Z1400 32),(R Z5730 u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3441,(R Z7670 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5146 u86 86) u126 126),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨Z2663,(R Z7053 u77 77),Z2663,Z2663⟩,Z3690⟩,⟨⟨(R u68 Z1008 68),(R Z5320 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z6337 u47 47),Z1961,Z1961⟩,⟨(R u117 Z2848 117),(R Z7259 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4169 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5385,Z1088,Z1088⟩,⟨Z2007,Z6418,Z2007,Z2007⟩,⟨(R u57 Z2922 57),(R (R Z7298 u31 31) u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4368 u127 127),Z281,Z281⟩,⟨Z1315,(R Z5540 u126 126),Z1315,Z1315⟩,⟨Z2217,Z6674,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7479,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4670 u112 112) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1478,(R Z5806 u127 127),Z1478,Z1478⟩,⟨Z2467,(R (R Z6923 u31 31) u77 77),Z2467,Z2467⟩,⟨Z3534,(R (R (R Z7738 u30 30) u31 31) u47 47),Z3534,Z3534⟩⟩,⟨⟨Z885,Z5197,Z885,Z885⟩,⟨(R u4 Z1833 4),Z6138,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z7132 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4210,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,(R Z5411 u127 127),Z1161,Z1161⟩,⟨Z2029,(R Z6482 u47 47),Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R (R Z7354 u30 30) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4487 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,(R Z5576 u127 127),Z1339,Z1339⟩,⟨Z2237,Z6760,Z2237,Z2237⟩,⟨Z3331,(R Z7543 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4730 u126 126) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z5846 u112 112) u127 127),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2560,Z6944,Z2560,Z2560⟩,⟨Z3581,(R Z7783 u31 31),Z3581,Z3581⟩⟩,⟨⟨Z942,(R Z5251 u112 112),Z942,Z942⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z7181 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4271,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨Z2083,(R Z6550 u30 30),Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z7407,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,Z4536,Z384,Z384⟩,⟨Z1384,(R Z5688 u112 112),Z1384,Z1384⟩,⟨(R Z2319 u47 47),(R Z6826 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3382,(R (R Z7643 u30 30) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5100 u86 86) u126 126),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u42 Z1729 42),(R Z5994 u31 31),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2613,(R Z7024 u47 47),Z2613,Z2613⟩,⟨Z3642,Z7823,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z978 4),(R Z5291 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6294,Z1935,Z1935⟩,⟨Z2806,Z7200,Z2806,Z2806⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4322,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R (R Z5492 u112 112) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2149 42),Z6606,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 Z3088 124),(R Z7454 u31 31),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4624 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1423,(R (R Z5736 u112 112) u126 126),Z1423,Z1423⟩,⟨(R u42 Z2353 42),Z6884,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3465,Z7678,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5163 u86 86) u126 126),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1790,Z6074,Z1790,Z1790⟩,⟨Z2670,(R Z7073 u31 31),Z2670,Z2670⟩,Z3710⟩,⟨⟨(R u68 Z1015 68),Z5332,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7266,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4184 u86 86) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),Z5391,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2013,Z6434,Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z7302 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z317,(R Z4396 u112 112),Z317,Z317⟩,⟨Z1322,Z5553,Z1322,Z1322⟩,⟨Z2222,(R Z6690 u47 47),Z2222,Z2222⟩,⟨(R (R Z3181 u30 30) u64 64),Z7484,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4686 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u77 77),(R Z5818 u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2476 u47 47),(R Z6928 u77 77),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3542,(R (R Z7745 u30 30) u47 47),Z3542,Z3542⟩⟩,⟨⟨Z899,(R Z5206 u126 126),Z899,Z899⟩,⟨(R u4 Z1838 4),Z6154,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R Z7140 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4230,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1166,(R Z5424 u112 112),Z1166,Z1166⟩,⟨Z2041,Z6502,Z2041,Z2041⟩,⟨Z2946,(R (R Z7365 u31 31) u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),(R Z4505 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5656 u112 112),Z1349,Z1349⟩,⟨Z2241,(R (R Z6776 u47 47) u77 77),Z2241,Z2241⟩,⟨Z3341,(R Z7575 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z613 15),(R Z5065 u86 86),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5862 u126 126) u127 127),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2585,Z6976,Z2585,Z2585⟩,⟨Z3591,(R (R Z7791 u31 31) u47 47),Z3591,Z3591⟩⟩,⟨⟨Z954,Z5262,Z954,Z954⟩,⟨(R u53 Z1891 53),(R Z6234 u77 77),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),Z7188,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1205 u56 56),(R Z5474 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),(R Z6562 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z7421,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4549 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5700 u126 126),Z1388,Z1388⟩,⟨Z2323,(R (R Z6839 u30 30) u31 31),Z2323,Z2323⟩,⟨Z3415,(R Z7647 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R (R Z5113 u86 86) u126 126),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R Z1760 u106 106),Z6010,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R Z7037 u77 77),Z2639,Z2639⟩,⟨Z3651,(R Z7834 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z986 4),(R Z5301 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,(R Z6310 u30 30),Z1942,Z1942⟩,⟨(R u53 Z2820 53),(R Z7224 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4327,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1274 121),(R Z5501 u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2154 42),(R Z6620 u47 47),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 Z3092 124),(R (R Z7458 u31 31) u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4645 u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 Z1435 124),(R Z5742 u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u42 Z2360 42),Z6904,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3493,Z7706,Z3493,Z3493⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5170 u86 86) u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z6090 u47 47),Z1808,Z1808⟩,⟨(R u120 Z2693 120),Z7077,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3718⟩,⟨⟨(R u53 Z1027 53),Z5354,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,(R Z6366 u31 31),Z1972,Z1972⟩,⟨(R u128 (R u120 Z2900 120) 128),Z7274,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,(R Z4136 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4157 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z5362 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨(R u128 (R u120 Z2905 120) 128),Z7285,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R Z249 u14 14),Z4346,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1282,(R Z5525 u112 112),Z1282,Z1282⟩,⟨(R u42 Z2162 42),(R Z6642 u47 47),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7465 u47 47),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4651 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5791,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2438,Z6910,Z2438,Z2438⟩,⟨Z3505,(R Z7724 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5177 u86 86) u112 112) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6114,Z1817,Z1817⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7091,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R Z5398 u112 112),Z1135,Z1135⟩,⟨Z2022,(R Z6456 u30 30),Z2022,Z2022⟩,⟨(R u121 Z2935 121),(R (R Z7317 u47 47) u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4417 u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,⟨Z2228,Z6734,Z2228,Z2228⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7512 u30 30),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4692 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1590,(R Z5827 u127 127),Z1590,Z1590⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6936 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R (R Z7763 u30 30) u47 47),Z3563,Z3563⟩⟩,⟨⟨(R Z915 u86 86),Z5224,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1857 68),Z6174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z7155 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4248 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1175,Z5448,Z1175,Z1175⟩,⟨(R Z2056 u56 56),(R Z6521 u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2955 57),(R (R Z7385 u47 47) u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4511 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1369,(R Z5678 u126 126),Z1369,Z1369⟩,⟨(R Z2267 u60 60),Z6789,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3357,(R (R Z7602 u31 31) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5086 u86 86) u126 126),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2604,(R (R Z7006 u31 31) u47 47),Z2604,Z2604⟩,⟨Z3613,Z7804,Z3613,Z3613⟩⟩,⟨⟨Z966,(R Z5278 u112 112),Z966,Z966⟩,⟨(R u117 Z1909 117),(R Z6262 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z7193 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4306 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R Z5481 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6582 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3040 121),(R Z7431 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4596 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5724 u127 127),Z1393,Z1393⟩,⟨(R Z2345 u77 77),(R (R Z6853 u31 31) u47 47),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3425,(R (R Z7657 u31 31) u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5137 u86 86) u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨Z2660,Z7048,Z2660,Z2660⟩,⟨Z3684,(R Z7843 u47 47),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z1002 68),Z5316,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1952,Z6326,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7248 u30 30) u31 31),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4164 u86 86) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5372 u127 127),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u47 47),(R Z6410 u30 30),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7294 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4362 u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1311 u30 30),Z5533,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2212 u47 47),Z6658,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7475,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4667 u112 112) u126 126),Z546,Z546⟩,⟨(R Z1473 u31 31),(R (R Z5801 u112 112) u127 127),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6914 u47 47),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3530,(R (R Z7735 u30 30) u31 31),Z3530,Z3530⟩⟩,⟨⟨Z869,(R (R Z5185 u86 86) u126 126),Z869,Z869⟩,⟨(R u4 Z1827 4),(R Z6130 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z7124,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4205,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,(R Z5406 u126 126),Z1157,Z1157⟩,⟨Z2026,Z6470,Z2026,Z2026⟩,⟨(R u121 Z2939 121),(R (R Z7340 u47 47) u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4472,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,(R (R Z5570 u112 112) u126 126),Z1336,Z1336⟩,⟨Z2234,(R Z6745 u47 47),Z2234,Z2234⟩,⟨Z3317,(R (R Z7528 u30 30) u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z586 68),(R Z4707 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5841 u112 112) u126 126),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6940,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,(R (R Z7773 u31 31) u47 47),Z3570,Z3570⟩⟩,⟨⟨Z938,(R Z5234 u127 127),Z938,Z938⟩,⟨(R u68 Z1863 68),(R Z6194 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R (R Z7178 u30 30) u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4257,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1179,Z5455,Z1179,Z1179⟩,⟨(R u120 Z2068 120),(R (R Z6534 u30 30) u31 31),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2981 121),Z7398,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4528 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1374,(R Z5685 u126 126),Z1374,Z1374⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,⟨Z3375,(R Z7624 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z694 78),(R Z5093 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨Z2609,Z7016,Z2609,Z2609⟩,⟨Z3619,(R Z7812 u47 47),Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z5285 u112 112),Z970,Z970⟩,⟨(R u117 Z1917 117),(R (R Z6282 u47 47) u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7197,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4311 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1250 57),(R Z5487 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2145 42),(R Z6594 u31 31),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7445 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4616 u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u32 Z1405 32),(R Z5731 u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u42 Z2349 42),(R Z6871 u47 47),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3445,Z7673,Z3445,Z3445⟩⟩,⟨⟨Z758,(R (R Z5147 u86 86) u127 127),Z758,Z758⟩,⟨Z1787,Z6054,Z1787,Z1787⟩,⟨Z2665,(R Z7054 u77 77),Z2665,Z2665⟩,Z3691⟩,⟨⟨(R u68 Z1010 68),Z5321,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,(R Z6338 u47 47),Z1962,Z1962⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z7260 u31 31),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4170 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1092,(R Z5388 u126 126),Z1092,Z1092⟩,⟨Z2008,Z6422,Z2008,Z2008⟩,⟨(R u57 Z2927 57),(R Z7299 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4380,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1316,(R Z5541 u127 127),Z1316,Z1316⟩,⟨Z2219,(R Z6678 u47 47),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7480 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4671 u112 112) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1484,(R Z5809 u126 126),Z1484,Z1484⟩,⟨Z2469,(R Z6924 u77 77),Z2469,Z2469⟩,⟨Z3536,(R (R Z7739 u30 30) u31 31),Z3536,Z3536⟩⟩,⟨⟨Z888,Z5199,Z888,Z888⟩,⟨(R u4 Z1834 4),Z6142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z7133 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨Z1163,(R (R Z5417 u126 126) u127 127),Z1163,Z1163⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R (R Z7360 u30 30) u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4488 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z5579 u126 126),Z1340,Z1340⟩,⟨Z2238,(R Z6761 u47 47),Z2238,Z2238⟩,⟨Z3335,Z7557,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4731 u126 126) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R (R Z5852 u112 112) u126 126) u127 127),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2576,Z6965,Z2576,Z2576⟩,⟨Z3585,(R (R Z7784 u31 31) u47 47),Z3585,Z3585⟩⟩,⟨⟨Z943,(R Z5256 u126 126),Z943,Z943⟩,⟨(R u53 Z1874 53),(R Z6222 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7182 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4272,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1184 32),(R Z5462 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6554 u30 30),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3012 57),(R Z7408 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z387,(R Z4546 u126 126),Z387,Z387⟩,⟨Z1385,(R (R Z5691 u112 112) u126 126),Z1385,Z1385⟩,⟨Z2320,Z6831,Z2320,Z2320⟩,⟨Z3384,(R Z7644 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5101 u86 86) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1735,Z5998,Z1735,Z1735⟩,⟨Z2623,(R Z7028 u47 47),Z2623,Z2623⟩,⟨Z3644,(R Z7824 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z980 4),(R Z5292 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7210,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4324,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R (R Z5493 u112 112) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2150 42),Z6610,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7455 u31 31),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4632,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1424 124),(R (R Z5737 u112 112) u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u42 Z2354 42),(R Z6885 u77 77),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3467,(R (R Z7688 u30 30) u31 31),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5164 u86 86) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1796,Z6077,Z1796,Z1796⟩,⟨(R Z2690 u60 60),Z7074,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3712⟩,⟨⟨(R u68 Z1016 68),(R Z5333 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,⟨(R u120 Z2897 120),Z7268,(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4185 u86 86) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),Z5392,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2014,(R Z6440 u47 47),Z2014,Z2014⟩,⟨(R u121 Z2931 121),(R Z7303 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z323,Z4400,Z323,Z323⟩,⟨Z1325,Z5554,Z1325,Z1325⟩,⟨Z2223,(R Z6692 u47 47),Z2223,Z2223⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7486 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4688 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1498 u77 77),(R (R Z5821 u112 112) u126 126),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6929 u47 47) u77 77),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3543,(R (R Z7751 u30 30) u47 47),Z3543,Z3543⟩⟩,⟨⟨Z905,(R Z5207 u127 127),Z905,Z905⟩,⟨(R u68 Z1848 68),(R Z6158 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z7141 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4233,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨Z2045,Z6506,Z2045,Z2045⟩,⟨(R u57 Z2951 57),(R (R (R Z7367 u31 31) u47 47) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4507 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1363 u31 31),(R Z5661 u126 126),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨Z3351,(R Z7585 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z5066 u86 86) u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u1 Z1663 1),(R (R Z5868 u126 126) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6979 u47 47),Z2598,Z2598⟩,⟨Z3593,(R (R Z7794 u31 31) u47 47),Z3593,Z3593⟩⟩,⟨⟨Z956,Z5263,Z956,Z956⟩,⟨(R u117 Z1900 117),(R Z6238 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z7189,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4292,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 Z1215 120),Z5475,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2121 121),(R Z6570 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7424 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4550 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5707 u126 126) u127 127),Z1389,Z1389⟩,⟨Z2326,(R (R Z6845 u30 30) u47 47),Z2326,Z2326⟩,⟨Z3417,(R Z7648 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R Z5114 u86 86) u127 127),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨Z2647,Z7038,Z2647,Z2647⟩,⟨Z3675,Z7835,Z3675,Z3675⟩⟩,⟨⟨(R u4 Z987 4),(R Z5302 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1944,(R Z6314 u31 31),Z1944,Z1944⟩,⟨(R u53 Z2821 53),(R Z7228 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4328,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R Z5502 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2156 42),Z6622,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3093 124),(R Z7459 u31 31),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z517,(R Z4646 u127 127),Z517,Z517⟩,⟨(R u124 Z1436 124),(R Z5745 u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2362,Z6905,Z2362,Z2362⟩,⟨Z3495,Z7708,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5171 u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z6092 u47 47),Z1813,Z1813⟩,⟨(R u124 Z2694 124),Z7078,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3719⟩,⟨⟨(R u53 Z1032 53),(R Z5356 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,Z6370,Z1973,Z1973⟩,⟨(R u120 Z2901 120),(R Z7275 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R Z4142 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4158 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),(R Z5366 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1983,Z6394,Z1983,Z1983⟩,⟨(R u120 Z2908 120),(R Z7287 u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4349,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,Z5527,Z1288,Z1288⟩,⟨Z2189,(R Z6644 u47 47),Z2189,Z2189⟩,⟨(R u124 Z3098 124),Z7470,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z543,(R Z4652 u112 112),Z543,Z543⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5794 u126 126),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6911,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3506,Z7728,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z5178 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7092 u47 47),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4192,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z5401 u112 112) u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2023,(R Z6458 u31 31),Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R (R Z7329 u47 47) u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4418 u127 127),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1331,(R Z5564 u126 126),Z1331,Z1331⟩,⟨Z2230,(R Z6739 u31 31),Z2230,Z2230⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7514,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4701 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5830 u126 126),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6937 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3564,(R (R Z7766 u30 30) u47 47),Z3564,Z3564⟩⟩,⟨⟨(R Z916 u86 86),Z5226,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1859 68),Z6178,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z7160 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4252 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1176,Z5449,Z1176,Z1176⟩,⟨(R u120 Z2059 120),(R Z6522 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7389 u47 47) u77 77),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4512 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1370,(R Z5679 u127 127),Z1370,Z1370⟩,⟨(R u124 Z2276 124),(R Z6790 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,(R Z7609 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5087 u86 86) u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z5966 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z7010,Z2605,Z2605⟩,⟨Z3614,(R Z7805 u47 47),Z3614,Z3614⟩⟩,⟨⟨Z967,Z5279,Z967,Z967⟩,⟨(R u117 Z1911 117),(R Z6270 u77 77),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),Z7194,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4308 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R Z6584 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3041 121),Z7440,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4600,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5725 u112 112),Z1394,Z1394⟩,⟨(R Z2346 u77 77),Z6859,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3427,Z7661,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5141 u86 86) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R Z6038 u77 77),Z1773,Z1773⟩,⟨Z2661,(R Z7050 u47 47),Z2661,Z2661⟩,⟨Z3686,Z7844,Z3686,Z3686⟩⟩,⟨⟨(R u68 Z1004 68),Z5318,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z6330,Z1954,Z1954⟩,⟨(R u117 Z2844 117),(R (R Z7254 u30 30) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5383 u112 112),Z1079,Z1079⟩,⟨(R Z2003 u47 47),(R Z6414 u31 31),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7295 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4364 u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1313 u30 30),(R Z5535 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2215 u47 47),(R Z6664 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7476 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4668 u112 112) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z5802,Z1474,Z1474⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z6920 u77 77),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3531,(R (R Z7736 u30 30) u31 31),Z3531,Z3531⟩⟩,⟨⟨Z879,(R (R (R Z5192 u86 86) u126 126) u127 127),Z879,Z879⟩,⟨(R u4 Z1828 4),(R Z6134 u31 31),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R (R Z7128 u30 30) u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,(R Z5407 u127 127),Z1158,Z1158⟩,⟨Z2027,Z6474,Z2027,Z2027⟩,⟨(R u121 Z2940 121),(R (R Z7350 u47 47) u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4480,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,(R (R Z5571 u112 112) u127 127),Z1337,Z1337⟩,⟨Z2235,Z6749,Z2235,Z2235⟩,⟨Z3321,(R (R Z7536 u31 31) u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z587 68),(R Z4708 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5842 u112 112) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6942,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R (R Z7779 u31 31) u47 47),Z3574,Z3574⟩⟩,⟨⟨Z940,Z5249,Z940,Z940⟩,⟨(R u68 Z1864 68),Z6202,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R (R Z7179 u31 31) u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4259,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1180,Z5456,Z1180,Z1180⟩,⟨(R u120 Z2072 120),(R Z6538 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),Z4532,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,(R Z5686 u127 127),Z1375,Z1375⟩,⟨(R Z2316 u47 47),Z6823,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3376,(R Z7627 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z695 78),(R Z5094 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u42 Z1720 42),Z5986,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2610,(R Z7019 u47 47),Z2610,Z2610⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z973 4),Z5286,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R (R Z6284 u47 47) u77 77),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7198,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨Z175,Z4314,Z175,Z175⟩,⟨(R u57 Z1253 57),(R Z5488 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2147 42),(R Z6596 u31 31),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 Z3086 124),(R (R Z7450 u30 30) u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4619 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1406 32),(R Z5732 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2350,Z6874,Z2350,Z2350⟩,⟨Z3460,Z7674,Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5158 u86 86) u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,(R Z6062 u30 30),Z1788,Z1788⟩,⟨Z2666,(R (R Z7065 u47 47) u77 77),Z2666,Z2666⟩,Z3696⟩,⟨⟨(R u68 Z1012 68),(R Z5325 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z6340 u47 47),Z1963,Z1963⟩,⟨(R u128 (R u120 Z2893 120) 128),(R (R Z7262 u31 31) u47 47),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5389 u127 127),Z1095,Z1095⟩,⟨Z2010,Z6426,Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R Z7300 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,Z4387,Z304,Z304⟩,⟨Z1317,Z5551,Z1317,Z1317⟩,⟨Z2220,(R Z6680 u47 47),Z2220,Z2220⟩,⟨(R Z3179 u64 64),Z7481,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4672 u112 112) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z5810 u127 127),Z1495,Z1495⟩,⟨Z2472,(R Z6925 u77 77),Z2472,Z2472⟩,⟨Z3538,(R Z7743 u30 30),Z3538,Z3538⟩⟩,⟨⟨Z890,Z5200,Z890,Z890⟩,⟨(R u4 Z1836 4),Z6146,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R (R Z7134 u30 30) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4222,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1164,Z5420,Z1164,Z1164⟩,⟨Z2032,(R Z6494 u30 30),Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R (R Z7362 u31 31) u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4490,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R Z5580 u127 127),Z1341,Z1341⟩,⟨Z2239,(R Z6764 u77 77),Z2239,Z2239⟩,⟨Z3337,Z7562,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4732 u126 126) u127 127),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5855 u126 126),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2581,(R Z6968 u47 47),Z2581,Z2581⟩,⟨Z3586,(R Z7787 u31 31),Z3586,Z3586⟩⟩,⟨⟨Z948,(R Z5257 u127 127),Z948,Z948⟩,⟨(R u53 Z1879 53),(R Z6224 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R Z7184 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4283,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1193 32),(R Z5463 u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6556 u30 30),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3013 57),Z7409,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4547 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5692 u112 112) u127 127),Z1386,Z1386⟩,⟨(R Z2321 u47 47),Z6833,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3412,(R Z7645 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z5107 u86 86),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨Z2634,(R Z7031 u47 47),Z2634,Z2634⟩,⟨Z3647,(R Z7827 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5296 u112 112) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,⟨(R u53 Z2818 53),(R Z7212 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4325,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5497 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2151 42),Z6614,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7456 u31 31),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z493,(R Z4642 u126 126),Z493,Z493⟩,⟨(R u124 Z1429 124),Z5738,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2356,Z6886,Z2356,Z2356⟩,⟨Z3489,(R (R Z7694 u30 30) u47 47),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5165 u86 86) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1797,Z6078,Z1797,Z1797⟩,⟨(R (R Z2691 u56 56) u60 60),Z7075,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3713⟩,⟨⟨Z1018,(R Z5338 u126 126),Z1018,Z1018⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u120 Z2898 120),(R Z7269 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R Z4132 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4186 u86 86) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z5395 u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R (R Z7304 u47 47) u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4414 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1326,(R Z5557 u126 126),Z1326,Z1326⟩,⟨Z2224,Z6694,Z2224,Z2224⟩,⟨(R Z3183 u30 30),(R Z7498 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4689 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1499 u77 77),(R (R Z5822 u112 112) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6930 u77 77),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3546,(R (R Z7756 u30 30) u47 47),Z3546,Z3546⟩⟩,⟨⟨(R Z911 u86 86),Z5210,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1851 68),(R Z6160 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R Z7142 u31 31) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4234,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1169,Z5443,Z1169,Z1169⟩,⟨Z2052,Z6510,Z2052,Z2052⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7368 u31 31) u77 77),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4508 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1364 u31 31),(R Z5662 u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2243 42),(R Z6784 u31 31),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3352,(R (R Z7588 u30 30) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5071 u86 86) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),(R Z5915 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,(R Z6989 u47 47),Z2600,Z2600⟩,⟨Z3594,Z7799,Z3594,Z3594⟩⟩,⟨⟨Z958,(R Z5266 u126 126),Z958,Z958⟩,⟨(R u117 Z1903 117),(R Z6242 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z7190,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4293,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 Z1218 120),Z5476,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2123 121),(R Z6576 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7428,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4551 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5718 u112 112),Z1390,Z1390⟩,⟨Z2332,(R Z6848 u31 31),Z2332,Z2332⟩,⟨Z3418,(R (R Z7649 u30 30) u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z5129 u86 86),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R Z1762 u106 106),(R Z6018 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2648,Z7039,Z2648,Z2648⟩,⟨Z3677,(R Z7837 u47 47),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z989 4),(R Z5305 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,(R Z6316 u31 31),Z1945,Z1945⟩,⟨(R u53 Z2822 53),(R Z7229 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4338,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u126 126) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2157 42),Z6630,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 Z3094 124),Z7462,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z529,(R Z4647 u127 127),Z529,Z529⟩,⟨(R Z1441 u96 96),(R (R Z5752 u126 126) u127 127),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u42 Z2365 42),(R Z6907 u30 30),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3498,(R Z7715 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5172 u86 86) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6094,Z1814,Z1814⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7079 u47 47),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3721⟩,⟨⟨(R u53 Z1038 53),Z5357,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6374,Z1974,Z1974⟩,⟨(R u128 (R u120 Z2902 120) 128),Z7279,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,(R Z4143 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4159 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z5368,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z7290 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z251,Z4350,Z251,Z251⟩,⟨Z1302,(R Z5530 u126 126),Z1302,Z1302⟩,⟨Z2198,Z6646,Z2198,Z2198⟩,⟨(R u124 Z3102 124),(R Z7471 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4656 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5797 u112 112),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6912,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3527,(R (R Z7733 u30 30) u31 31),Z3527,Z3527⟩⟩,⟨⟨Z859,(R (R Z5181 u86 86) u126 126),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6122,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7104 u47 47),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4196,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z5402 u112 112) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2024,Z6462,Z2024,Z2024⟩,⟨(R u121 Z2937 121),(R (R Z7333 u30 30) u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R Z4419 u127 127),Z334,Z334⟩,⟨Z1334,(R Z5565 u127 127),Z1334,Z1334⟩,⟨Z2232,Z6740,Z2232,Z2232⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7518,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4702 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5837 u126 126) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6938,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3566,(R Z7771 u31 31),Z3566,Z3566⟩⟩,⟨⟨Z917,Z5227,Z917,Z917⟩,⟨(R u68 Z1860 68),Z6182,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7164 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4254,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1177,(R Z5452 u126 126),Z1177,Z1177⟩,⟨(R u120 Z2062 120),(R Z6524 u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7392 u47 47) u77 77),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4520,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1372,(R Z5680 u112 112),Z1372,Z1372⟩,⟨(R u124 Z2278 124),(R Z6815 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3372,(R Z7615 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z692 78),(R Z5090 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),Z5970,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z7012,Z2607,Z2607⟩,⟨Z3615,Z7806,Z3615,Z3615⟩⟩,⟨⟨Z968,(R Z5283 u126 126),Z968,Z968⟩,⟨(R u117 Z1913 117),(R Z6274 u77 77),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z7195,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4309 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1244 57),Z5483,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2138 42),(R Z6586 u31 31),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7441 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z436 u77 77),Z4604,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u32 Z1395 32),Z5726,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2347 u77 77),(R Z6860 u47 47),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3430,Z7663,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z716 15),(R Z5142 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1779,Z6042,Z1779,Z1779⟩,⟨Z2662,Z7051,Z2662,Z2662⟩,⟨Z3689,(R Z7846 u47 47),Z3689,Z3689⟩⟩,⟨⟨(R u68 Z1006 68),Z5319,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,Z6334,Z1955,Z1955⟩,⟨(R u117 Z2845 117),(R Z7257 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4167 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨Z2005,(R Z6416 u31 31),Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R (R Z7297 u30 30) u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4366 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1314 u30 30),Z5537,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2216,Z6666,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7477,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4669 u112 112) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,(R Z5805 u126 126),Z1475,Z1475⟩,⟨Z2465,(R (R Z6922 u30 30) u77 77),Z2465,Z2465⟩,⟨Z3533,(R (R Z7737 u30 30) u31 31),Z3533,Z3533⟩⟩,⟨⟨Z882,Z5196,Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z6136 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z7129 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4207,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,(R Z5410 u126 126),Z1160,Z1160⟩,⟨Z2028,Z6478,Z2028,Z2028⟩,⟨(R u121 Z2941 121),(R (R (R Z7353 u30 30) u31 31) u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4484,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z5575 u126 126),Z1338,Z1338⟩,⟨Z2236,(R Z6755 u31 31),Z2236,Z2236⟩,⟨Z3323,Z7542,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4729 u126 126) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1623 32),(R (R Z5845 u112 112) u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6943 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7782 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z941,Z5250,Z941,Z941⟩,⟨Z1865,Z6206,Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R Z7180 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4260,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,(R Z5457 u112 112),Z1181,Z1181⟩,⟨(R Z2078 u112 112),(R Z6546 u30 30),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3010 57),Z7404,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4535,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,(R Z5687 u112 112),Z1377,Z1377⟩,⟨(R Z2318 u47 47),Z6825,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3380,(R Z7633 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5095 u86 86) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u42 Z1726 42),(R Z5990 u30 30),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2611,Z7023,Z2611,Z2611⟩,⟨Z3635,Z7821,Z3635,Z3635⟩⟩,⟨⟨(R u4 Z976 4),(R Z5290 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1933,(R Z6286 u77 77),Z1933,Z1933⟩,⟨(R u117 Z2785 117),(R Z7199 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4316,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1254 57),(R Z5489 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2148 42),Z6602,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u124 Z3087 124),(R Z7453 u31 31),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4620 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1418 u60 60),(R Z5733 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2351,(R Z6878 u47 47),Z2351,Z2351⟩,⟨Z3462,(R Z7675 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5159 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨Z2669,Z7071,Z2669,Z2669⟩,Z3707⟩,⟨⟨(R u68 Z1013 68),(R Z5326 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,Z6342,Z1965,Z1965⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z7263 u31 31),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4182 u86 86) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R Z5390 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2012,Z6430,Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R Z7301 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z311,Z4391,Z311,Z311⟩,⟨Z1319,(R Z5552 u112 112),Z1319,Z1319⟩,⟨Z2221,Z6682,Z2221,Z2221⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7483 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4674,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u77 77),(R (R Z5816 u126 126) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6926 u77 77),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3540,(R Z7744 u30 30),Z3540,Z3540⟩⟩,⟨⟨Z892,(R Z5201 u112 112),Z892,Z892⟩,⟨(R u4 Z1837 4),Z6150,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7137 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4228 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,Z5423,Z1165,Z1165⟩,⟨Z2039,(R Z6498 u31 31),Z2039,Z2039⟩,⟨(R u121 Z2945 121),(R (R Z7364 u31 31) u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4491,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1343,(R (R Z5586 u126 126) u127 127),Z1343,Z1343⟩,⟨Z2240,(R (R Z6770 u31 31) u77 77),Z2240,Z2240⟩,⟨Z3339,(R Z7568 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z612 15),(R Z5059 u86 86),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5856 u127 127),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2582,(R Z6972 u30 30),Z2582,Z2582⟩,⟨Z3589,(R (R Z7788 u31 31) u47 47),Z3589,Z3589⟩⟩,⟨⟨Z952,(R Z5261 u112 112),Z952,Z952⟩,⟨(R u53 Z1885 53),Z6226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R (R Z7185 u47 47) u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4288 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1196 32),Z5473,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6560 u30 30) u47 47),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z3014 57),(R Z7420 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4548 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R Z5697 u127 127),Z1387,Z1387⟩,⟨Z2322,Z6835,Z2322,Z2322⟩,⟨Z3413,(R Z7646 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R (R Z5108 u86 86) u112 112),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨Z2635,(R Z7034 u47 47),Z2635,Z2635⟩,⟨Z3649,(R Z7830 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5297 u112 112) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1941,Z6306,Z1941,Z1941⟩,⟨(R u53 Z2819 53),Z7220,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4326,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z5498 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2152 42),(R Z6618 u47 47),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7457 u31 31),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4644 u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u124 Z1430 124),(R Z5741 u126 126),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u42 Z2359 42),(R Z6898 u47 47),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3491,(R (R Z7702 u31 31) u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z5167 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6082,Z1802,Z1802⟩,⟨(R (R Z2692 u56 56) u60 60),Z7076,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3716⟩,⟨⟨Z1023,(R Z5339 u127 127),Z1023,Z1023⟩,⟨Z1971,(R Z6362 u30 30),Z1971,Z1971⟩,⟨(R u128 (R u120 Z2899 120) 128),Z7270,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4187 u86 86) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R Z5396 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2018,Z6450,Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R Z7305 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4415 u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1328,(R Z5558 u127 127),Z1328,Z1328⟩,⟨Z2225,(R Z6704 u47 47),Z2225,Z2225⟩,⟨(R (R Z3184 u30 30) u64 64),Z7499,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4690 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),Z5823,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6933,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3547,(R Z7759 u30 30),Z3547,Z3547⟩⟩,⟨⟨(R Z913 u86 86),Z5211,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z7148,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4236,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1172,Z5445,Z1172,Z1172⟩,⟨(R Z2053 u56 56),Z6514,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2953 57),(R Z7372 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4509 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1367 u31 31),(R Z5673 u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u42 Z2253 42),Z6785,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3353,(R (R Z7594 u30 30) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z5072 u86 86) u127 127),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u65 Z1692 65),Z5935,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,(R (R Z6992 u30 30) u31 31),Z2601,Z2601⟩,⟨Z3595,(R Z7800 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z961,(R Z5267 u127 127),Z961,Z961⟩,⟨(R u117 Z1905 117),(R Z6246 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z7191,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4294,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5479 u126 126),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6578 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7429,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4552 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5719,Z1391,Z1391⟩,⟨Z2342,(R Z6851 u31 31),Z2342,Z2342⟩,⟨Z3422,(R Z7650 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5131 u86 86) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1763 u106 106),(R Z6020 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z7042,Z2649,Z2649⟩,⟨Z3680,Z7838,Z3680,Z3680⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5312 u126 126) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,Z6318,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7235 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R Z225 u77 77),Z4340,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u121 Z1279 121),Z5521,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2159 42),Z6634,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7463,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z535,(R Z4648 u127 127),Z535,Z535⟩,⟨Z1447,(R Z5789 u112 112),Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R Z6908 u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3500,Z7719,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5173 u86 86) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z6106 u77 77),Z1815,Z1815⟩,⟨(R u120 Z2699 120),Z7084,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3722⟩,⟨⟨(R u53 Z1041 53),Z5358,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7280 u47 47),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,(R Z4146 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29120 ok29120)
