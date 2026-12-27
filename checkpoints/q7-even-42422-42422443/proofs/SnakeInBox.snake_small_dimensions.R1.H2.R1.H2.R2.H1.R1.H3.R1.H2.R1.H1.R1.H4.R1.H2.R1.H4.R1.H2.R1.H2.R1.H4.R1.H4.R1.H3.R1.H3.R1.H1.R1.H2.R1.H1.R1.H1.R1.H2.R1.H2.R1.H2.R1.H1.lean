import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36247 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 999913476820959258) (lf 90117)) (node (lf 3825606697) (lf 1035945571099918422) (lf 3825606697) (lf 3825606697)) (node (lf 100949364581849158054887438) (lf 9371909871923351961676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 6789068428839538032652) (lf 1859787) (lf 1859787))) (node (node (lf 2885787659) (lf 3506547) (lf 990899681167441956) (lf 2885787659)) (node (lf 62125695688749) (lf 17046683676) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 1022395190134030348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085497268139327664) (lf 999880490666328078) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 1089580) (lf 118759872987196) (lf 10403111059)) (node (lf 1116994424494424216) (lf 1144039658134208556) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139103322218701) (lf 138003608682518) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466164312) (lf 8559982885914686996500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020867438799962132) (lf 14362001415) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1646665) (lf 9371981916323250487348) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 16845766704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326221) (lf 8560009908611962896406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3178841) (lf 7674638256163890004000) (lf 1597579)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 9298276019115222040654) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 6936669403027247153164) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 104464745218086) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 126450682986524) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 124809469067276) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 6493974567954688507918) (lf 2023651) (lf 2023651))) (node (node (lf 98966248267908) (lf 11677319173) (lf 114362363281476) (lf 98966248267908)) (node (lf 12819341497) (lf 131953073193006) (lf 12819341497) (lf 12819341497)) (node (lf 139652943757518) (lf 138003608715290) (lf 139652943757518) (lf 139652943757518)) (node (lf 1121531562716496056) (lf 6494001592850987663380) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 123159127523406) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 124809335242812) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 7010609507207108591638) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3490145) (lf 7969930276531855818784) (lf 581639)) (node (lf 26941189349415) (lf 1144050653720461432) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573325) (lf 1135043453861691476) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 6494001588452941152268) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190414786694) (lf 229381) (lf 990906279042613296) (lf 927837190414786694)) (node (lf 103916265447573) (lf 1144039658134208540) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1044959917650018318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 990895281644470286) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 122060556337232) (lf 3825475609)) (node (lf 4765294659) (lf 9371972905825460846638) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 16845635616) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548160517701820) (lf 8560136008302017871892) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 125358687682646) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 124809469542470) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 14765178902) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3359083) (lf 96768029491236) (lf 1384583)) (node (lf 105015240155279) (lf 12080021532) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855378520966094717072) (lf 9150621013826612281444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992432) (lf 103363488743436) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 126452763508764) (lf 1044956072177893432) (lf 14026940559)) (node (lf 4228276263) (lf 13825065004) (lf 4228276263) (lf 4228276263)) (node (lf 136904298930391) (lf 1022435872601735188) (lf 136904298930391) (lf 136904298930391)) (node (lf 991351) (lf 999917874062229518) (lf 991351) (lf 991351))) (node (node (lf 10403070090) (lf 1116991672560844852) (lf 10403070090) (lf 10403070090)) (node (lf 1026930679425286276) (lf 139650057355316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 14765162516) (lf 3293443) (lf 3293443))) (node (node (lf 6912598055) (lf 125351037140997) (lf 6912598055) (lf 6912598055)) (node (lf 130306960662733) (lf 139653278580836) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 1802339) (lf 892971) (lf 892971)) (node (lf 3227973) (lf 999895884634652698) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 118757591285786) (lf 548883)) (node (lf 11879653543) (lf 1117010364392734806) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 9298194953222417596492) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 999880490532110348) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 3408249) (lf 1044956070835716132) (lf 11476770955)) (node (lf 11879702673) (lf 1026932871938015260) (lf 11879702673) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 1022401787203895308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 5903633721598635327502) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 113258623778860) (lf 990899682912272446) (lf 14161240211)) (node (lf 68723570810909) (lf 1144050653250650156) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499295948) (lf 1022405086678351898) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496542763149099064) (lf 6789122476433113088020) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228128795) (lf 15033491552) (lf 4228128795) (lf 4228128795)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1022431476971077688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 999889287296352278) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 101165807632416) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1080990363332509798) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1135024762163740756) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 8559982881516640485388) (lf 16980484325) (lf 16980484325))) (node (node (lf 918813498284261508) (lf 3408255) (lf 127554489745446) (lf 918813498284261508)) (node (lf 33538930286613) (lf 139646433132572) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1022398488803180558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 999887087736193038) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 14765555780) (lf 963853893275631750)) (node (lf 12819308705) (lf 9298077843139431333934) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401054597152) (lf 1022407286104293408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 17046683653) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 136353267253326) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 16845865020) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391789) (lf 990896381692985366) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3424613) (lf 122060555943968) (lf 1630343)) (node (lf 34637904994319) (lf 1144052852273938439) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 8855446079352376918102) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 7231916387398939181068) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 112159112134684) (lf 14765391920) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 1144040757645852700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 693635713119502356) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 104463134605326) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 12080021511) (lf 122060556402776) (lf 10805780631)) (node (lf 13624729795) (lf 9372026949020989390894) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 1022420480512458788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1720444884563640382) (lf 999903580813508628) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8338730055520019054755) (lf 113255335444485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 138552827412566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899561) (lf 1022435876628267088) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 6051252716781923729434) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384581) (lf 3539307) (lf 7969822192339821985828) (lf 1384581)) (node (lf 96218744414351) (lf 1080962874132037660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 8560172032700990390284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 131948911755271) (lf 7231979464182001549372) (lf 11879587985)) (node (lf 11437512784544570687526) (lf 15301640236) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 136904298930377) (lf 9932922900) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798679) (lf 14899331086) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403070090) (lf 1144013270325116980) (lf 10403070090) (lf 10403070090)) (node (lf 56630687948871) (lf 963869282075836468) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 1022431475763118118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 126452763508820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 139653412798566) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 1859806) (lf 811083) (lf 811083)) (node (lf 3211591) (lf 101165404979226) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1044957169676255258) (lf 1335429)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 1026933971449708622) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3506553) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 16174686353) (lf 113255335444508) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 1022418279878557708) (lf 48934106587159) (lf 48934106587159)) (node (lf 679987) (lf 990874390923231246) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 125353251864620) (lf 14765506622) (lf 46732801187861)) (node (lf 16912982196) (lf 9371756733043346669614) (lf 16912982196) (lf 16912982196)) (node (lf 140202833862871) (lf 1022418280818081818) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641238745) (lf 999887088138846228) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812127759) (lf 15436128358) (lf 1812127759) (lf 1812127759)) (node (lf 5973352521) (lf 125358016593996) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 565253) (lf 3473755) (lf 990896382364074016) (lf 565253)) (node (lf 26941055082509) (lf 1144040757645852677) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 1117018059967332436) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 113258757996549) (lf 8560136023695180660784) (lf 5301985295)) (node (lf 93091568025198314593337380) (lf 1135024762163740700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1022405085873045518) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 90169483231246) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 95666437783598) (lf 114362497499206) (lf 1253401)) (node (lf 12685025441) (lf 8855364992568851546158) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212113) (lf 1022420480244023328) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598770236) (lf 6936804515414115024916) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 123156108083344) (lf 927853682350473292) (lf 123156108083344) (lf 123156108083344)) (node (lf 614467) (lf 15033172052) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 1022431477776384068) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359023) (lf 990900779739562006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598021) (lf 3408231) (lf 127554087092256) (lf 598021)) (node (lf 91277957943850287122169870) (lf 112155286667292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 9298239994716249522262) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 96766418878476) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 5637373957) (lf 990895284463042616) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 1144050653250650140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 1022408384810631188) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 8560172033800502018062) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 98961684070405) (lf 1818844) (lf 12416393365)) (node (lf 55531042054213) (lf 113261777895476) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 1022431475628900388) (lf 843875) (lf 843875)) (node (lf 140204310257855) (lf 107762072190996) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88255274378863047984037892) (lf 1026933973664432206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 131956428636256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579048063144) (lf 15235416144) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 7010483408616565243930) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646737) (lf 3441009) (lf 7231970443788607258660) (lf 1646737)) (node (lf 131404458745999) (lf 688156) (lf 131404458745999) (lf 131404458745999)) (node (lf 680003) (lf 9298240003512342544486) (lf 680003) (lf 680003)) (node (lf 132507057856689) (lf 8560262104693537964044) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 138547391594524) (lf 104466221613116) (lf 1204243)) (node (lf 8120639541) (lf 16912449580) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570648) (lf 1022405086409916438) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 13691314252) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1144013269855010868) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 15235072038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 999883789738131478) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 136347495596037) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 138555109113976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941731) (lf 5460875833932270125068) (lf 1941731) (lf 1941731)) (node (lf 3440973) (lf 103364428267546) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 90170691190816) (lf 1335431)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 122609439662223) (lf 8412679181188222074958) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 999881590043754508) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3391869) (lf 7010609516003201613862) (lf 1155085)) (node (lf 12148170915) (lf 1144027563506122780) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 1022425976460066828) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007267) (lf 7010456380421731205134) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 138547391594540) (lf 999907982081310788) (lf 810731505810817156)) (node (lf 1040447) (lf 117659421818926) (lf 1040447) (lf 1040447)) (node (lf 123160269340878) (lf 1022425977399590938) (lf 123160269340878) (lf 123160269340878)) (node (lf 1121531563521933528) (lf 7231862348601457147924) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1288063580436119574) (lf 16107233392) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14027399367) (lf 138552156323916) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 1022424880169648188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 96767089967126) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3375457) (lf 7674728328156437577760) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 1135039056419192944) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553310987325458780586000) (lf 1135033558256894036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 6936714439023520940044) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 95666437472284) (lf 8560172052492199690288) (lf 113811198697611)) (node (lf 103915996995749) (lf 1144037459110920220) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 1035923580733145134) (lf 14899789894) (lf 5972893719)) (node (lf 104466222547104) (lf 1116988373153251374) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025113761) (lf 124809335013408) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104127525053) (lf 101165002326036) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3422855203) (lf 963882479369502796) (lf 3422855203) (lf 3422855203)) (node (lf 13758980235) (lf 16643981396) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 16845930564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 999913476552523798) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 91270471270436) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 138546786959388) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353737) (lf 8486529217773582450784) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 101164465455116) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 117656804573212) (lf 108863999754296) (lf 5436219409)) (node (lf 3825623063) (lf 1144009971319816236) (lf 3825623063) (lf 3825623063)) (node (lf 103972048106303450790821912) (lf 1022421578950361108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1026919677798285319) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 125356405981236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 15235055652) (lf 1859747) (lf 1859747)) (node (lf 1148555360443547838) (lf 114359142055956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526037914533249156) (lf 1144027563506122759) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 126459138850916) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052578913616040) (lf 1044959922616074328) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3350935) (lf 6936714446720102334490) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379454317793767374980) (lf 3359091) (lf 103365099356196) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 15435874332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117661905731730) (lf 9372081023002843512934) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367919587504) (lf 14899314700) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 95666437472300) (lf 108864268189756) (lf 10134659219)) (node (lf 16711622837) (lf 139646433132588) (lf 16711622837) (lf 16711622837)) (node (lf 23220338762) (lf 1022425977131155478) (lf 23220338762) (lf 23220338762)) (node (lf 16577781975) (lf 6789095454835348815892) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 1089620) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486430125394151096454) (lf 9150611980239078457396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 936845486160740400) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 6789122477532624715798) (lf 3195149) (lf 3195149))) (node (node (lf 7046766631) (lf 139647037456468) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 9371873843126332932172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958115) (lf 5682263784414951669772) (lf 1958115) (lf 1958115)) (node (lf 3408207) (lf 104463939911706) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 114359544709146) (lf 90119)) (node (lf 7046832169) (lf 1080981567239487574) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 8486529206778466173004) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859755) (lf 6936642381429482881036) (lf 1859755) (lf 1859755))) (node (node (lf 5033385995) (lf 3539315) (lf 107763145932836) (lf 5033385995)) (node (lf 11215841098488869093392) (lf 927853678659469340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544182333624451366932) (lf 1022398488668962828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974965) (lf 8559955861018387841038) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 112155286667269) (lf 14765490236) (lf 12013723795)) (node (lf 1548349) (lf 1117019159478976556) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 1044959918186889238) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466164280) (lf 84672327663636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478020865789331144716) (lf 14362402902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4899528773) (lf 9150666023434607001652) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 87970996813846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3211609) (lf 96767761055776) (lf 1335443)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 9372081009808703979598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 7010456379322219577356) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 8560172046994641551398) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 131948912214044) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 7010483402019495477262) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 11678031918) (lf 8560262135479863541828) (lf 1237015)) (node (lf 12819341489) (lf 136351119769646) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 1044959918455324698) (lf 1843297) (lf 1843297)) (node (lf 1121530463204868280) (lf 6936723450620822208532) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214830105) (lf 16912523388) (lf 2214830105) (lf 2214830105)) (node (lf 15638012101) (lf 125358150811726) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 1044959920737026108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 999902481436082198) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3514795) (lf 990906277968871456) (lf 1171591)) (node (lf 26941189349391) (lf 1144050653854679160) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595533) (lf 1144050653250650196) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 7010510422517748121612) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190347636870) (lf 1089564) (lf 114361021104176) (lf 927837190347636870)) (node (lf 101716973625493) (lf 1080990361923141660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 15234875406) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 103363622961166) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 14765654096) (lf 5972959257)) (node (lf 13356277955) (lf 8855473078959908634670) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 1022408385884373028) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9335178535360133824700) (lf 103364025614356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476983971) (lf 1117004866700378188) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 126458199326806) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 1044959921408114758) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 1044957169407819798) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3391851) (lf 6936804524210208047140) (lf 1646727)) (node (lf 131404458762415) (lf 918833285130780700) (lf 131404458762415) (lf 131404458762415)) (node (lf 8855446076609906966672) (lf 9298194966416557129828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111225344864161882050265136) (lf 990896381021896716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805715085) (lf 126452897726492) (lf 14765457464) (lf 10805715085)) (node (lf 4228276247) (lf 688172) (lf 4228276247) (lf 4228276247)) (node (lf 123709622509721) (lf 124809334915092) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 118756785979406) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269906) (lf 1116991671687872519) (lf 1269906) (lf 1269906)) (node (lf 1026932878448541828) (lf 918833285667848244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598382910851810972958756) (lf 1022424878693253158) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3416479) (lf 14899380244) (lf 3416479) (lf 3416479))) (node (node (lf 127005338443943) (lf 125353251864660) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301325) (lf 131956831289446) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 1859804) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 96767358402586) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 122060555894810) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135024762768031830) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 9371981929517390020684) (lf 122609573945543) (lf 122609573945543)) (node (lf 9224444023323630321834) (lf 8559955859918876213260) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 3424633) (lf 14899511332) (lf 13624254603)) (node (lf 16174686383) (lf 1080976068271767580) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486509076) (lf 1022405085738827788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 5637505029) (lf 990906279982137406) (lf 7748434236364146507923)) (node (lf 68723570745373) (lf 1144052852273938476) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244364) (lf 1022407285701640218) (lf 16913244364) (lf 16913244364)) (node (lf 136905775456473) (lf 6936696429023057936404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214780943) (lf 15301640197) (lf 2214780943) (lf 2214780943)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 90170020102166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3359067) (lf 990895282852429856) (lf 106501)) (node (lf 24741897609229) (lf 1080990363466727526) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 1144031961552699476) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 84671790792716) (lf 15906676941) (lf 15906676941))) (node (node (lf 112159649513604) (lf 3441023) (lf 101166881374256) (lf 112159649513604)) (node (lf 31339638464533) (lf 1026938369496236060) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 675618016075104270) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 87970459942926) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 927837185984806917) (lf 14899773508) (lf 963853893275631750)) (node (lf 12819243169) (lf 927837186387722286) (lf 12819243169) (lf 12819243169)) (node (lf 193520556769312) (lf 1022408385615937568) (lf 193520556769312) (lf 193520556769312)) (node (lf 208915598835820) (lf 990888684977258516) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10625756950164750401552) (lf 17046741118) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5302231115) (lf 138552290541646) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 1044959920871243838) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440941) (lf 8560145016600784257046) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139269) (lf 3457381) (lf 14765260832) (lf 139269)) (node (lf 25841409253391) (lf 1144052852877934716) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573265) (lf 8855473100950141190230) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194287) (lf 7674638245168773726220) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 112159246352412) (lf 14899609648) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 1117024657037197340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1022401787740766228) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980582645) (lf 7305793436785970806798) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393367) (lf 12080701492) (lf 14765719640) (lf 12416393367)) (node (lf 14161600707) (lf 9298276001523035996206) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 1022421580024102948) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 210015244697662) (lf 104463537258516) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1351717) (lf 113258623828046) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 139652339056726) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803273) (lf 124809335406672) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 6493974574551758274586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646725) (lf 3285391) (lf 990893084097576996) (lf 1646725)) (node (lf 105015105904783) (lf 1144013269854748700) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 9298276031209849946212) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 107761535320076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 136348368306204) (lf 7969849227131725791292) (lf 14027071633)) (node (lf 11437512784544570687510) (lf 15435874348) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 136904298930329) (lf 15234924564) (lf 136904298930329) (lf 136904298930329)) (node (lf 974951) (lf 127552879132686) (lf 974951) (lf 974951))) (node (node (lf 18143888236565) (lf 13690830853) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 1026919677798547508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 7010456384819777716246) (lf 3383707) (lf 3383707))) (node (node (lf 1035920284480454790) (lf 126452897726548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 2056414) (lf 614443) (lf 614443)) (node (lf 3342663) (lf 990895282449776666) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 14899429402) (lf 1597573)) (node (lf 15637749925) (lf 1080987064797626464) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 1117005965339295822) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 6124994649384040972300) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3187075) (lf 96768163708966) (lf 11476885643)) (node (lf 1080961229026295952) (lf 1008919572671741980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 1022420478901846028) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 999881590177972238) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83417800140907063963435012) (lf 131950321729580) (lf 14899724350) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 846761398985261082) (lf 140202833862863) (lf 140202833862863)) (node (lf 136905641238713) (lf 87970862596116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228079639) (lf 15436144742) (lf 4228079639) (lf 4228079639)) (node (lf 7047094345) (lf 126457528238156) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 15235219512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522845) (lf 7969741119849947774998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3490139) (lf 999903581618815008) (lf 1155205)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 1144039658134208596) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 990879888347234316) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 9060384773) (lf 103365904662576) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 1144031961552699420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1022420479036063758) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 7305658328797149446158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 963865986695086126) (lf 999917877820325958) (lf 1677910037)) (node (lf 12416589985) (lf 9150512897748741242926) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 1022424878290599968) (lf 123710025212065) (lf 123710025212065)) (node (lf 1711436585663037500) (lf 7010591491709087449108) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1335331) (lf 927853682484691020) (lf 1335331) (lf 1335331)) (node (lf 614411) (lf 15301640276) (lf 614411) (lf 614411)) (node (lf 108807751488355205353373736) (lf 124809335308356) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408175) (lf 8560181045397803286550) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335889) (lf 3424615) (lf 6936723459416915230756) (lf 335889)) (node (lf 91277957943850287122137102) (lf 5637505052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353741) (lf 9372026971011221946454) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 6936804511016068513804) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 8926167068) (lf 103366441533496) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 1144052852273938460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 1022413882368851988) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 98964972666932) (lf 15571058792) (lf 14563877013)) (node (lf 55531042086981) (lf 12080283700) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 1022435873675477028) (lf 1876195) (lf 1876195)) (node (lf 140203773386943) (lf 999907978860085268) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1080977167783411717) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301387) (lf 136354475212896) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 16846028880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522871) (lf 990879889286758426) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384601) (lf 3457393) (lf 7969840206738331500580) (lf 1384601)) (node (lf 7010555477762724118670) (lf 14362001436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 679955) (lf 9372026979807314968678) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 118756651761676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 138547525812252) (lf 990899682778054716) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 17046683692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 1022408384944848918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 999881590580625428) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 13825515598) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 8707908163813707907236) (lf 16845684774) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260681) (lf 8559982887014198624278) (lf 3260681) (lf 3260681))) (node (node (lf 2751782949) (lf 136348368306260) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 139654620758136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 5903597691702104670220) (lf 2056429) (lf 2056429)) (node (lf 3457357) (lf 990896381961420826) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 6494001599448057430048) (lf 1597575)) (node (lf 1400875) (lf 1080989263820882020) (lf 1400875) (lf 1400875)) (node (lf 131406606491791) (lf 9298122896727891165262) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 82472767504396) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 3416479) (lf 7231970444888118886438) (lf 42334217805837)) (node (lf 12148170899) (lf 117653516222492) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 1022431474018287628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 990876589946519566) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 139646903238700) (lf 7969930296323065118788) (lf 83572884127876)) (node (lf 8523341871) (lf 123156980039726) (lf 8523341871) (lf 8523341871)) (node (lf 139653010940118) (lf 1022431474957811738) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121531563521933496) (lf 7969732111551181389844) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288063580436119566) (lf 16643981317) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14564270279) (lf 139651667968076) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 1022425979681292348) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 6936804516513626652694) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3408225) (lf 7969876233336327274528) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1144046255673950320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901283135817486237712) (lf 1144040757645852756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 7231862344203410636812) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 95666571690012) (lf 107763951239216) (lf 783705509597364358)) (node (lf 103915996995733) (lf 1035953265466703900) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 96766553096206) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797333) (lf 1080959577006932014) (lf 127556637229126) (lf 2214797333)) (node (lf 104465954111648) (lf 1135002771931168814) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961617) (lf 124809469231136) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054703836) (lf 7010609506107596963860) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2886000675) (lf 1026932874152804428) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 16912449620) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404873) (lf 1022431477910601798) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 114359276273686) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1106053) (lf 3260777) (lf 7231916400593078714404) (lf 1106053)) (node (lf 97318524510351) (lf 139646432804892) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 8855464099248444571744) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 7010609501709550452748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 123154228576284) (lf 114361557975096) (lf 9731956877)) (node (lf 4228325415) (lf 12080021548) (lf 4228325415) (lf 4228325415)) (node (lf 103972048137830297584074776) (lf 1130511268542185492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 1035926879268028468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 131953475846196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 16845668388) (lf 1876069) (lf 1876069)) (node (lf 1148555359906676926) (lf 118757188632596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026919682161262724) (lf 1144027564110495822) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793849485) (lf 131956697071716) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 15235481688) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3391859) (lf 7969849213937586257956) (lf 1138699)) (node (lf 8781505959783715618958) (lf 16107044892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 9298276037806919712880) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 127552744914956) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 95666571690028) (lf 114361826410556) (lf 10403094675)) (node (lf 136901614280873) (lf 1026938369496236076) (lf 136901614280873) (lf 136901614280873)) (node (lf 23220338714) (lf 1022431474689376278) (lf 23220338714) (lf 23220338714)) (node (lf 2039929) (lf 6936669407425293664276) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 1106004) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 124809335144496) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301))) (node (node (lf 3288670245) (lf 1026938371710943318) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1026932871938080844) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 5903624713299868942348) (lf 2056431) (lf 2056431)) (node (lf 3440975) (lf 107762474844186) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155659) (lf 3260753) (lf 999917874867535898) (lf 155659)) (node (lf 7046897705) (lf 1080981567373705302) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 9150611993433217990732) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3252619) (lf 114360215797796) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 963882476215304220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623764) (lf 1022399588180606988) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958563) (lf 81373390077966) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 112159112134700) (lf 14899707964) (lf 14161207443)) (node (lf 33538661785629) (lf 1144040757645852716) (lf 33538661785629) (lf 33538661785629)) (node (lf 15034196172) (lf 15234940950) (lf 15034196172) (lf 15034196172)) (node (lf 13872496543863466033208) (lf 6125039689778361270292) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813719) (lf 15033171973) (lf 2214813719) (lf 2214813719)) (node (lf 5436416071) (lf 9372026952319524274228) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 1022421581366280248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 6125057705276382412822) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3227993) (lf 7969822190140798730272) (lf 1597587)) (node (lf 95668988559498) (lf 1144039658604183652) (lf 95668988559498) (lf 95668988559498)) (node (lf 8781650092566125265038) (lf 1080981565829988436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 7969687071156861091852) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 118758396592166) (lf 81000834017453136398098436)) (node (lf 29140480991253) (lf 136347495596060) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653084887) (lf 15234859020) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 7674566188674247294990) (lf 2023603) (lf 2023603))) (node (node (lf 712727) (lf 11677319175) (lf 118760409858116) (lf 712727)) (node (lf 12819341473) (lf 138550143057966) (lf 12819341473) (lf 12819341473)) (node (lf 53332287299617) (lf 15234973722) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072827) (lf 7305658332095684329492) (lf 2072827) (lf 2072827))) (node (node (lf 6509830173) (lf 16912449543) (lf 6509830173) (lf 6509830173)) (node (lf 14564335817) (lf 126457662455886) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 12617277500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 103364159832086) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3375461) (lf 114359947362336) (lf 1237127)) (node (lf 34637904994343) (lf 1144052852273938437) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 1144052852273938516) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 7674593209172499939340) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 229383) (lf 118759067680816) (lf 1187857)) (node (lf 134702591025317) (lf 1117019159478976540) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 16845488142) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 990896381156114446) (lf 7852564565) (lf 7852564565))) (node (node (lf 5973155865) (lf 12080021509) (lf 14899871824) (lf 5973155865)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 1022413883442593828) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2089087) (lf 7969849205141493235732) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 1144026464464650316) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 15235334214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473717) (lf 14899396630) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187973) (lf 3457387) (lf 7010591500505180471332) (lf 1187973)) (node (lf 131403519221903) (lf 98961684070428) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906933904) (lf 9371981942711529554020) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 999903580276637708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 131948911755269) (lf 14899675192) (lf 11879456909)) (node (lf 3422871575) (lf 14362001452) (lf 3422871575) (lf 3422871575)) (node (lf 136903762043081) (lf 124809469132820) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 14765113358) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269898) (lf 1135006071070359604) (lf 1269898) (lf 1269898)) (node (lf 1026932878649892996) (lf 9371864822732938641460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3449251) (lf 127553281785876) (lf 3449251) (lf 3449251))) (node (node (lf 127005338427555) (lf 125351037140999) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 136354877866086) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 2056412) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 6936804518712649908250) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1044956070164627482) (lf 1138821)) (node (lf 15637749927) (lf 1144031962022789206) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3449251) (lf 127554355527716) (lf 10403045515)) (node (lf 132503030849681) (lf 1135019264605519900) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 7010438366023221690382) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 5637505031) (lf 8560262132181328658494) (lf 1220629)) (node (lf 1423171020843745308) (lf 98967723868206) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 138553499295948) (lf 1022408385213284378) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456441) (lf 7969714097152671875092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228128791) (lf 15301910628) (lf 4228128791) (lf 4228128791)) (node (lf 5973286981) (lf 117661435084876) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 124809469427768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 6494001593950499291158) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3391835) (lf 999902482107170848) (lf 172037)) (node (lf 33538124898317) (lf 1117019160351539302) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 1035953265466703956) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 6493974566855176880140) (lf 16980484301) (lf 16980484301))) (node (node (lf 112159850864772) (lf 3473791) (lf 7010609521500759752752) (lf 112159850864772)) (node (lf 33538661720085) (lf 1080981565829988380) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 1022399588314824718) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 7305649321597894688782) (lf 1859795) (lf 1859795))) (node (node (lf 117657945956486) (lf 927837189676056622) (lf 127556503011396) (lf 117657945956486)) (node (lf 12685090993) (lf 7896134300734210031662) (lf 12685090993) (lf 12685090993)) (node (lf 193520556703776) (lf 1022413883174158368) (lf 193520556703776) (lf 193520556703776)) (node (lf 1711436585663037500) (lf 8560081965106489327636) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813465) (lf 17046757502) (lf 15100813465) (lf 15100813465)) (node (lf 630859) (lf 139651802185806) (lf 630859) (lf 630859)) (node (lf 66528037642313) (lf 15235268670) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 104463671476246) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204805) (lf 3506533) (lf 1044957170078908448) (lf 204805)) (node (lf 34637770711055) (lf 98959536521244) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 9150621006130030886998) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 990888684440387596) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 113254932381701) (lf 127555160834096) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 1144046255204073500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 1022405086275698708) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114405) (lf 7674728318260832927758) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877015) (lf 918833288956182580) (lf 14899937368) (lf 14563877015)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1022424878559035428) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 210015244632126) (lf 7969876226739257507860) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 55528894341157) (lf 113258758045774) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 125359358771296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803241) (lf 124809469624400) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408183) (lf 6789122479731647971354) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253521) (lf 3375473) (lf 101166076067876) (lf 1253521)) (node (lf 105015105872015) (lf 13690830876) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 9372063007504822370404) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 108861046964236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 136347495137287) (lf 999903583497863228) (lf 14027202705)) (node (lf 11437512784544167936022) (lf 16107044908) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1117015867454570696) (lf 16845537300) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974935) (lf 5903633724897170210836) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 13691297868) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 1080962874132299828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705543946405) (lf 138003608813606) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 7969687076654419230742) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583082487942) (lf 131948912214021) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 138554572243056) (lf 130306960629901) (lf 130306960629901)) (node (lf 13355938164704931299370) (lf 15571116136) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375437) (lf 999902481704517658) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 127553684439066) (lf 1138823)) (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1135020364117213262) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 7010438364923710062604) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 3219847) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 1466419) (lf 1080977167783411740) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1022421578413490188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023669) (lf 82472901722126) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 136347495268357) (lf 127556100358206) (lf 83418980732527781374738436)) (node (lf 516143) (lf 113261375242286) (lf 516143) (lf 516143)) (node (lf 140202699579599) (lf 1022420479841370138) (lf 140202699579599) (lf 140202699579599)) (node (lf 136905641107641) (lf 6936714443421567451156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228079631) (lf 16107044869) (lf 4228079631) (lf 4228079631)) (node (lf 7047159881) (lf 131955086458956) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 16845832248) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 91269531746326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3539291) (lf 8560145022098342395936) (lf 1220741)) (node (lf 33538124849165) (lf 1144040757645852679) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395921) (lf 1080990361923141716) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211023) (lf 999887087601975308) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 8925839388) (lf 104465416306736) (lf 96216999387275)) (node (lf 93091568007182266614972436) (lf 1080987063388209180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653068439) (lf 1022425976594284558) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 7674593210272011567118) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 963865986829303854) (lf 118760544075846) (lf 2214797335)) (node (lf 104466222612656) (lf 9298086850338686091310) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179345) (lf 1022431475360464928) (lf 123710025179345) (lf 123710025179345)) (node (lf 139104664527069) (lf 7969822183543728963604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2617548835) (lf 112155823800325) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 15435874388) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440943) (lf 108861718052886) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335897) (lf 3457383) (lf 7969741127546529169444) (lf 335897)) (node (lf 91277957943849737030778894) (lf 131948911886364) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 9298276023513268551766) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 7674674273965792755724) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 9060384796) (lf 7969849224932702535736) (lf 3288604689)) (node (lf 4228325427) (lf 11677319212) (lf 4228325427) (lf 4228325427)) (node (lf 66526963769369) (lf 1022418280415428628) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547829) (lf 7969885230639977381902) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 1008905281503756340) (lf 15571075176) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 117659824472116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 124809335046180) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678942) (lf 108861583835156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 810740302977712260) (lf 1135020364721520718) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082829) (lf 138553498501216) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 124809335472216) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277113) (lf 999887088541499418) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646745) (lf 3482023) (lf 990895283120865316) (lf 1646745)) (node (lf 8781505959783715651750) (lf 15033171996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 9298276032309361573990) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1044956069225103372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 139646903238684) (lf 8560172059089269456956) (lf 1812111379)) (node (lf 12416622761) (lf 123151745450028) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 1022420479572934678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025421) (lf 13825531982) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 1022418282294476848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293449) (lf 84672461881366) (lf 3293449) (lf 3293449))) (node (node (lf 3288670247) (lf 136347495596039) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 139654889193596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 7674485122781442850828) (lf 1941707) (lf 1941707)) (node (lf 3490125) (lf 999903581216161818) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 7010510433512864399392) (lf 1204363)) (node (lf 3154485291) (lf 1080989262411497479) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 9371981930616901648462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 5903651734897633214476) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 990895283255083046) (lf 80999653353768227677749252)) (node (lf 98968060313746) (lf 123151745450012) (lf 98968060313746) (lf 98968060313746)) (node (lf 122610110882003) (lf 1022435872064864268) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 999883789201260558) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 139647037456428) (lf 999913479639531588) (lf 810731505810817156)) (node (lf 17114325167) (lf 125356003328046) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940110) (lf 1022435873004388378) (lf 139653010940110) (lf 139653010940110)) (node (lf 1121531563521802424) (lf 990882087907393556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1288063580436086798) (lf 16644087928) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 15638012103) (lf 13825114190) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 1022431477239513148) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3440993) (lf 107762877497376) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1135043453861691397) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 1117024657037197396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 7674584201973245181964) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 98964972404764) (lf 7674737344151785357360) (lf 927820697673220230)) (node (lf 99517816152213) (lf 1080989262411497500) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 124809334865934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 7305739393590442262542) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 1116988374025961518) (lf 999917878491414608) (lf 3825410069)) (node (lf 103366442483872) (lf 1144009971320127534) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 1044959918857977888) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703804) (lf 990895282047123476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532131) (lf 1035940073407561804) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 17046683732) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 1022435875957178438) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 118757322850326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3309929) (lf 7674638258362913259556) (lf 1187975)) (node (lf 105015240155303) (lf 11677319196) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609906966728) (lf 8855473106447699329120) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 990895281510252556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 125353251864604) (lf 118759604551736) (lf 10805715087)) (node (lf 4228325399) (lf 1144013269854748716) (lf 4228325399) (lf 4228325399)) (node (lf 103972048137830297449857048) (lf 1022425976996937748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147495) (lf 114358739402766) (lf 8121147495) (lf 8121147495))) (node (node (lf 237595) (lf 1080962874132037637) (lf 237595) (lf 237595)) (node (lf 918844288368394372) (lf 136351522422836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 122060555845652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682362613892) (lf 117653516222469) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121510062301381) (lf 136354743648356) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 16846094424) (lf 893027) (lf 893027)) (node (lf 3178821) (lf 7010510430214329516058) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006739467) (lf 3424627) (lf 999903581887250468) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 16643981340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 9372081028500401651824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 5903624714399380570126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 98964972404780) (lf 990910677894496316) (lf 12013707411)) (node (lf 16711622825) (lf 1117010363385823276) (lf 16711622825) (lf 16711622825)) (node (lf 23220273178) (lf 1022435872735952918) (lf 23220273178) (lf 23220273178)) (node (lf 66528440295513) (lf 990876590349172756) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537050976269) (lf 14362001413) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093574) (lf 8855473082258443518004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 990879889018322966) (lf 3260685) (lf 3260685))) (node (node (lf 3825541157) (lf 1026938369496236039) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1080976068271833164) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 6051198665889813790732) (lf 1958091) (lf 1958091)) (node (lf 3457359) (lf 990900780007997466) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548875) (lf 3342673) (lf 8560262112390119358490) (lf 548875)) (node (lf 11342766245) (lf 1117010363385823237) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 9150621000632472748108) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056363) (lf 990873291277369356) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3375481) (lf 118758262374436) (lf 10403029131)) (node (lf 11879702697) (lf 1008918473160097820) (lf 11879702697) (lf 11879702697)) (node (lf 102762974708232082422267924) (lf 693631315072991244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 5682272792713718054926) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 113254932512773) (lf 127555966140476) (lf 12013756563)) (node (lf 68723570810925) (lf 1144046255204073516) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913268957) (lf 16845553686) (lf 16913268957) (lf 16913268957)) (node (lf 113643491687329514818043960) (lf 6493974571253223391252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214813711) (lf 15033475168) (lf 2214813711) (lf 2214813711)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1022425979412856888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 6936714444521079078934) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3277145) (lf 990893083829141536) (lf 1597603)) (node (lf 26941055131685) (lf 1144039658738401380) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 1117010363385823316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 990876589812301836) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174300680324) (lf 3383707) (lf 14899527718) (lf 79174300680324)) (node (lf 33538930286629) (lf 138546787287068) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 16845471756) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 990879888481452046) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 11678048302) (lf 122060556238916) (lf 83573018345606)) (node (lf 12819308721) (lf 139649654702126) (lf 12819308721) (lf 12819308721)) (node (lf 193520556769360) (lf 16845586458) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089211) (lf 91269397528596) (lf 2089211) (lf 2089211))) (node (node (lf 6509830169) (lf 16912539772) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 131955220676686) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 15235252284) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375405) (lf 7969849206241004863510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3391845) (lf 118757993938976) (lf 1368199)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 8486511197877514797142) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 8560036924712169029644) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1105948) (lf 1044956071641022512) (lf 1140973581)) (node (lf 134702859460757) (lf 1135033558256893980) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882133) (lf 1022399588717477908) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 999903580410855438) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 12080685108) (lf 127557308317776) (lf 10268893333)) (node (lf 14161584323) (lf 9371981913024715604014) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 1022418281489170468) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 210015244697710) (lf 990896381558767636) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013887651) (lf 1144026464598868044) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 136353804124246) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 16845946950) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506485) (lf 127553416003606) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1253509) (lf 3506539) (lf 7231952429390097743908) (lf 1253509)) (node (lf 105015105904807) (lf 1026919677798285340) (lf 105015105904807) (lf 105015105904807)) (node (lf 8855446076609772716176) (lf 9298240002412830916708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 104463000387596) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 131950321729564) (lf 127555697705016) (lf 14026940557)) (node (lf 4228177943) (lf 15033172012) (lf 4228177943) (lf 4228177943)) (node (lf 136903762043033) (lf 1044959918052671508) (lf 136903762043033) (lf 136903762043033)) (node (lf 1040503) (lf 1044957168870948878) (lf 1040503) (lf 1040503))) (node (node (lf 10403070090) (lf 1144013269854748677) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 936839988602601510) (lf 130307766132933) (lf 130307766132933)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 783718705347707014) (lf 125353386082388) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629957) (lf 138553901154406) (lf 130306960629957) (lf 130306960629957)) (node (lf 909355) (lf 127558584352872) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 990893083426488346) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 14765211674) (lf 1204357)) (node (lf 11879653541) (lf 1144031961552699399) (lf 11879653541) (lf 11879653541)) (node (lf 131406606508239) (lf 9372081008709192351820) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194661) (lf 5682272791614206427148) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3473785) (lf 7305703377987562766374) (lf 11476787339)) (node (lf 16174686377) (lf 1144026463994478620) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 1022408384273760268) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 7305586271203111387150) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 117656670355500) (lf 118760007204926) (lf 46731190542357)) (node (lf 16980091061) (lf 810743596075876398) (lf 16980091061) (lf 16980091061)) (node (lf 123710025162959) (lf 828747000475746330) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775325369) (lf 990879888884105236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228128783) (lf 15301927012) (lf 4228128783) (lf 4228128783)) (node (lf 7047028805) (lf 123158993305676) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 138003608961080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 6936723451720333836310) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3440987) (lf 103364830920736) (lf 303109)) (node (lf 33538393350181) (lf 1135033558995271782) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 1080989262411497556) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 6789122472035066576908) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3506559) (lf 990895283926171696) (lf 1171471)) (node (lf 64324987297813) (lf 1117010363385823260) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 1022401787338113038) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 7674584203072756809742) (lf 1859763) (lf 1859763))) (node (node (lf 117657878806662) (lf 95663149137925) (lf 8560226107782356140102) (lf 117657878806662)) (node (lf 12685090977) (lf 8486430111093989425198) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 1022418281220735008) (lf 123710025212121) (lf 123710025212121)) (node (lf 208915598835772) (lf 96766955749396) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 15100813457) (lf 927853678659469317) (lf 15100813457) (lf 15100813457)) (node (lf 647243) (lf 14362001492) (lf 647243) (lf 647243)) (node (lf 108807751456828358694338600) (lf 16845881406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522861) (lf 107762206408726) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3359079) (lf 14899478560) (lf 335877)) (node (lf 91277957943850287122169894) (lf 360476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 9150666042126304673878) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 8560081960708442816524) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 113258757996572) (lf 7010609525898806263864) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1135043453861691420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 1022407285298987028) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114357) (lf 999906878945787918) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780629) (lf 927840484519739397) (lf 127557845188696) (lf 10805780629)) (node (lf 55531042021443) (lf 112162266251316) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 1130511269615927332) (lf 827491) (lf 827491)) (node (lf 1720444884563640382) (lf 8560172037099036901396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88253503491431971867082756) (lf 963883579015348302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 126458870415456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579048063176) (lf 1044959922079203408) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 6936696432321592819738) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384593) (lf 3408241) (lf 7010609514903689986084) (lf 1384593)) (node (lf 131403384938639) (lf 13825064988) (lf 131403384938639) (lf 131403384938639)) (node (lf 712787) (lf 9372081021903331885156) (lf 712787) (lf 712787)) (node (lf 132507057856721) (lf 114358605185036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 136348502523932) (lf 8560145037491505184828) (lf 7674638256168252850316)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1022401787874983958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114800375) (lf 6789077440436839301140) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 13690830855) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217821735768226848774) (lf 1116991671688134708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 990876590483390486) (lf 3211529) (lf 3211529))) (node (node (lf 1035923583015338118) (lf 131950321729620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 139654083887216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 16846225512) (lf 1958125) (lf 1958125)) (node (lf 3391821) (lf 8560136011600552755226) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 6936714450018637217824) (lf 1204359)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 122609439694991) (lf 1144027563506171982) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 7969669056758351577100) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 101166210285606) (lf 7453250302387237781643)) (node (lf 434227) (lf 1135020364117164060) (lf 434227) (lf 434227)) (node (lf 12618104419557713788950) (lf 1130511268005314572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 136348368306220) (lf 990900782826569796) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 11677630510) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446862) (lf 1022421579353014298) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 136904835801273) (lf 7010501419716539875348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228046863) (lf 16107217008) (lf 4228046863) (lf 4228046863)) (node (lf 13490512069) (lf 136353133035596) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022421581634715708) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522847) (lf 999895884366217238) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1351813) (lf 3318163) (lf 104464342564896) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1144040758250029158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418129) (lf 1117019159478976596) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 87970325725196) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198713999) (lf 9060057116) (lf 990899681972748336) (lf 113811198713999)) (node (lf 93091568025196665124454420) (lf 1135030259721961500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 936826794463068174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 91268994875406) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 1026916381478387758) (lf 14765572166) (lf 3825410071)) (node (lf 104466222612640) (lf 1008901980485746734) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025179297) (lf 1022435873407041568) (lf 123710025179297) (lf 123710025179297)) (node (lf 139104664395965) (lf 990893083023835156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2885984291) (lf 112159112200268) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 16107044948) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 15235317828) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 990906277297782806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3506535) (lf 8560036937906308562980) (lf 598057)) (node (lf 97318524510375) (lf 136347495268380) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 9372081014206750490710) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040714415) (lf 990893082486964236) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 117656670355484) (lf 104465953177656) (lf 5436088337)) (node (lf 3825623079) (lf 1116988373152940076) (lf 3825623079) (lf 3825623079)) (node (lf 103971162662587912732344344) (lf 1022420479438716948) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748852) (lf 990900779202691086) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1044959919126413348) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678910) (lf 999913476418306068) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026913085091496068) (lf 1144027563976278094) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793849541) (lf 139653010145376) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579047833768) (lf 124809469689944) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244349) (lf 87971265249306) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1646761) (lf 3506545) (lf 8560136017098110894116) (lf 1646761)) (node (lf 8781442908838841073806) (lf 15301640220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 14765096972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422773267) (lf 139647037456412) (lf 107764756545596) (lf 3422773267)) (node (lf 12416622745) (lf 131948912214060) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454455960) (lf 1022421579084578838) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 5903651739295679725588) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888187405) (lf 688133) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 8855464075059188760628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 1022420481317765168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 6125039690877872898070) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 139646903238740) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 7896134317226884448332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 78074720927756) (lf 1941675) (lf 1941675)) (node (lf 3359055) (lf 8560145018799807512602) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 91270202834976) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1080989263955099748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8191291231262545068174) (lf 9372026966613175435342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 6789095450437302304780) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 103365233573926) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 125351037141020) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 124809334849548) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 84671925010446) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 810743599364210734) (lf 8560226106682844512324) (lf 98966046916740)) (node (lf 17047216302) (lf 126455514972206) (lf 17047216302) (lf 17047216302)) (node (lf 1144037465621446862) (lf 124809334964250) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9187586568371679461560) (lf 90169885884436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288063580033433614) (lf 16644104312) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14027399365) (lf 117661569302606) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 1022435875286089788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 101165136543766) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3473761) (lf 990900780410650656) (lf 319495)) (node (lf 1433647) (lf 1135043454465704056) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 1144046255204073556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 90169349013516) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 98965106622492) (lf 108863462883376) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 1117018059967332380) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 138003608616974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 101164599672846) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 1135002772669693998) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 1597507) (lf 9298122879135705120814) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 15235022880) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054572732) (lf 999902481301864468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 123159664394326) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 124809335324742) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 122060555862038) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3342697) (lf 990888686051000356) (lf 1253511)) (node (lf 97318524477583) (lf 1144009971319816220) (lf 97318524477583) (lf 97318524477583)) (node (lf 8265082710607389065360) (lf 9372026976508780085344) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 999902480764993548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 125353386082332) (lf 122060556140600) (lf 11879456911)) (node (lf 3825524759) (lf 13690830892) (lf 3825524759) (lf 3825524759)) (node (lf 123709622509769) (lf 1022431474555158548) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 990910674807488526) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403070090) (lf 1080962875541815348) (lf 10403070090) (lf 10403070090)) (node (lf 8412634141899923931268) (lf 138550545711156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162371) (lf 1044956069761974292) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 117656670355540) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 138553766936676) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 127558584336488) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 91269800181786) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1812045835) (lf 3473779) (lf 104464611000356) (lf 1812045835)) (node (lf 1450033) (lf 16912449564) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9372081032898448162936) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 7674512145478718750734) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 360453) (lf 8560262131081817030716) (lf 14161191059)) (node (lf 16711622809) (lf 1144031961552699436) (lf 16711622809) (lf 16711622809)) (node (lf 190221015138330) (lf 124809469149206) (lf 190221015138330) (lf 190221015138330)) (node (lf 66527500640313) (lf 999883789603913748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10477894764999764770828) (lf 14362386518) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 15235153968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 999887088273063958) (lf 3293453) (lf 3293453))) (node (node (lf 7046766629) (lf 1026938371845161046) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1144026463994544204) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958059) (lf 6493920523659648335884) (lf 1958059) (lf 1958059)) (node (lf 3490127) (lf 990906277566218266) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p36247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ec03c91b30092163c4c98def1ae615ec6e35291a53e1a9c34f85fb0d2e4a9c94885c30cf219dc2b7871b0ae20854076803900f2006410a82f903a94a7e34f85fb0d2e172c33b9293874a1c62948d29325222f7c6d482f9253e2d62954c0eb00f14a4e95392910d3e1a5c38d85cd0b9617ec4c7898d252601e433e80eb06794a9e94886ab0d3e1a5c95285c31b520bfc38e8d9502a60b3467682a916b14a9634f86970e32056438d529f860e2ba2948c6970d3e4a4438d85cb0e3a4a7c95284e125394a9627792a39bca14bc6f552a18a76141a94fc6970d3e4a4438e84eb253b141c6f2529b869a120294cc457252f140c6f245178a2e37aa94ac80909094a4e4c7898d25014a4617c8310a51f13743b9c0590ee6209a945d28b0ee14a36412928b910a200a944c32d0cf11e7e442879ea50f28945138078a50b038403c528382b201e20b2c28b0675058e0b2801d02c54a06148828f00f149a68ad86c10bbe1caa8c3c7270dea19343ab482ba30e20aa8fac6ed24d12066446881890c317b432f91f510c11ffe42187fea1171574845527f8b9e455293ec159042a49ee0768078a4f31f4442ac87510a949de1ba858ca4eb20ec2955273913620ea938c3691b8949be44b87f7914e1fda8eec55123b949b618c9170a4d71b8c31c8746a45f1afc30b8313245d49a609282eca4cf0da42be520d90824832932c08d02c11cf6312873ca4c7026c1a983cea4c3110c210525f874601e292ec4290b2a19da92dc3af24b311bc27c52578ee6016292ac46f092d494e3138676a4a318cc341524f8c661d1a926c64b0cf9219643285eca497191c3aa5249824a3f12923c6f70ea949161b491388ec71d8c44c5233885a1992911c3ad22b51a0e420868324191dae91988188d0720ac3a3876b0d06488a921c8a71055483627e84fb0bca4832920c1a5209d48fe0388075036148f631f874ca477191c3ad523981623b1a420c8a511521dac3b18897105a48e23b3c767108148e627e84fb0bbe1a1c3955237820204ba8f4c633232513c6284915089db187c8f444bf89da01d427844b9897e1a8c25c52358c821b9c18b8748a46722344555231877a0eec014522f8e564584916c6e30c721d222c1c5510b0548ae2aa864f06ea1be42c95229841a081c2b852278aaa15640f4515fa2be1d1a912c76b10c217b2431c5ed049e218c44d87b290671d9c4195223912e1caa910c61d243d484e909882ca43f487c395889722fb1dac41588a522f9487e1d7863f0d061a1c3a3921d88c613e290dc89b10594866308863323e21d1a90bc74708c7118c4165215804a0582909c463232548462cb857ea41f4784455520d8d121d1a905c5570ab200a2904c6e50e8d481e44f87f390ea1fca902c5010c5a1d02901c89724031b9c8e651ff8ed622943a451fd8d7e1cb28fdc6611132226c43751f9a2ae21b28fbc61523be19843d891f5914e21b28f9c6bf0e5547c61d688a90ec620b4452876b112e1cac34384f8a3df18cc3a451ed91561d228f5c5530da218a42b851e98e62479e44b91cd8ed622943a35161a39a22923ddc55122c11da63b487baa3cb15fc8f1c7b523c3223442951df843a0a04127515da2ba17b28eec3690b05476e42a88751035472e3a791cb049d47662f6883110ea21928ebc5e10bd619941218402a3ab09542f58402a3a711ac24a51d189f20f3441588a70fd9473e41591cd914e225a3dbc8750f6d472e3db8875115904a606180c1003a01b409451c983ce19440f5477390d61dca8e3c34306f10b4e01b8207037a0762164c2c90d3a0b4a12ec047041209740f340ff912a1e6207ec0ff01fa1aca8e2c0350d9e04828e1c6a50d6212da8e0c49d094a1aca8dfc03502a201e2258c587073a12c28dec1bd03ad46ee0248349076a0dda20ac41506920dda8dcc1c3044917462e891b906fa0dec205834307dd46e61cb839907dd174620a85d0a36f193c8dac3b50c1512c602384b0a367011c1058078823303ec08c479d8f3a0a0a258c1eb004e0dea256c4b1095a1aca8d8c399081611928d7c049073a01e28d6d0510cba41128d5c327204546a62aa87270dea1aca053c033014d1a2e347868b0bda15fc431889b10a11e763de88950f39468e02391a2a34f081c02381bd03d5469612e8002a34707ac00880788007011c10481ec8003001c001800100b20dac3b687e791261f9a8d0c7270dde466a8cfc44f00f146763b588970e65466e32a831d0ead46660e683050ec9465e39286290da21cf28cac2fd05fe01e28c9c6e706321d3a8c8c3a700f1463e07c811e8ecb0d4c362809b0a9e15944248765231b1eac3f8916f0bd60f3a8c5c06d09dd219e3fa85ed0ece219a8c4d1770a4d461e453883888c71d8c454445d88ba01c4231516f8c4245ba8b5c54f0d8e186c8b551858c5a14128c1c82b08da0d4c3b58809090146062628526a2ff154c2b7517d8c7e0ebc3a3868909f1458e0ae9162a2f70be4166517987421c628bbd15710711cfe392873ea2eb225c3b588a522e145ce361861f060e1cb28b8c6e70e9545be04d823ca2db1c9439e516b839a15928b4c42b0a4d459e415882d0ed61d8c44b88a90e5645962ed8746a2c70eb427e51618e92457e2f688a922bb226c431515b88da13e28acc343072e1b341b05157914e22922e8c34906fd173e2e780770ba1) (ReplayFast.packedGroup 6 0xdec2ab834b0d65042e7088eed02e23d9a04bc6b30216025a972c47508ee00a2971d02f21f6149488040978c06025a690c13f0062348204bc601012e482a970c6390afd1026070840925b90d261a48378a5bf1a643508718a5bb024405e52db8086011c13b52d98d9a170c38c42378c36073411b52778de619242aa85b924ed1c8639092d7809212e296ac3ab0856100a969cec9048e42822b7c6cd22f215ba968cf3902d63fa2391c6f309761a6c38e47218de612e425d834b06f11c4e39086950e45056e389871102b540c6594854c9e8f398c7a3817720612ca62748b28a59f05ac0bb8e26a59b05340a5871ca597139c25e52c98c923d5e1da84229ea7139c25c4e8180c200640ec4e7d9eae3a041fe8f529be73a5c6f981711cf93df67e98f7d03223a9a963c015002e0582962c649088619f295fc649089a19f202dc037006a268c02d8303257e4b0e17c82c880b7016c3bc85b9134624048d0899113564806371863909d9363e9008844926b455c422405b934600e4399803500b6004401b80691b1e1b3c17c893505921a940f383030e364a5c2ca92c312014b062a8863d0dd64b02961c61f131a248c4c8854f0d7e078431e86eb0afe46768ce884ea4e749cc44c4d8f928e00e4399898d12462404008805b00d2079c0e69297006e363c4c852c183c215fa95fc947257b0c1c48052bba3c6093a95cc641256f1b9c95ad1ff112d4ac62a788450f821584158859505de1c6a956c6bf0c2e1cb294bc555252d418e3778992a0a709fc33c4f87a0c63e1c16f90528f5b21d43d6529fa0f23d0c15590d2a53b00cc01c845307f13f2e1d7915a9e0f05c46844e2d9f963c1c0b88e2ca53319242248424a52f16e43788908a52309fc127528b9e26479671b81711fad43be0e69078a1d31924224867ca0b316e47e7c6450cf138c60e690609c4311bc27d4def9bde43ba3fec8750ff937be2ae90e89bbb374c71881711f9d374e0b581771c41348623f8d20926b00d401b89349b8f0a743594db98562212e42588750f89363e0f090589ab708dc3d5c849111a1eaa6a7c50f0a95094e31e86eb03c2479412947b1914e1ec266dc1f31add32fe65f8058994f00e48964c978c92112433b49938c8e1d5a484c6450b1d214e37984e10e311de6325828b0cf11cce2a987328ee3214c44687fa8e671b342e1856e839307244c992910e4e1dc433a87330886268c4848779123524d617c82ce9213185c3bc921f12111cce4b689a30b2a1ccc4bc4779806600dc3bc482590ea212a3bccd811ab608c46534771839200cc01c89930b2a4a4430283f3134625e44b687338d7e185c01a8033006e00e42a786ab0d2e0d4c2af8c9719b6353c424888d113a1ccc1818235055a0b4447e474f8c7215f234fc8850ee2016221ec43d0a2f4a2c02c41c98a2e1a5c94f89930b9a17ec3bc867d25221d3c49a85b90b2a156c35586a70c0e196434f8717052201e40a681531b1e0a2c0ee8825000607226c7c6bf0c2e153c16782cd03960c0c2b08d738e5a2296424888d113920966838d9503d2229234fcdd30d2e1a7c49f8d4101ae1bec38e8ddd0722050c292843d1006221441284dd09b612346b9837b004a0d0c6dc847f19da054408d4d73891a1c9c30285fb1b8e124c6838deb029601e406f84210a41145e1fd89930ef224d42fd867d253e1c9c34f869705224a048ca871d09ce13ac28b493fa54a24fc38e4b2989d601e249fc1551bdd24d62fd860500860124210893f0e2e24d46b98b2890f7226c43d86929ae7374c6e383fd19892ca6354804500921a7c25e89cf1bba124c6e34935808a341a3bcc993253e2ca434f86970ef21c7433a91951bba3604354869f0c0e17ec0228043008e01246838cc51ae609dc6e384bd048e124c49a4d219a4204546b6c8230f0f22543c34d21871a1372680c059013a32fe953876e968b20944428b358f3606aa3bcc7791653116c94c47798e2e17343bc8535149601146808b2905be363a594c0471ad91de694b84430ef224fe02380451b2a341c452c2df1ae51de6393807909ce145a3a7c9930b7217342ca9291253e17ec94e867d25621a7c34b871d0bf6181c39392b5127e292c95b86050e9e1de413b81eb004e007c0118d2102d232fc416c14d024d1de634f86970e3a292c39380e104da01e4273814d0a36363c68082df1ad91d3e34f86970e3a17ec3038727256a24fc3a792ad0ef210446f5477981c2030207fc0ff0ef11d3e2618b4d168a18e4371874f114a22a4453889b101220b459d86c508da120427c8353075e2ca42218b34a55b1a7c34b871d0bf6181c39392b5127e07b46b98cc5048e3602690ca4b089a01e4273851b06f6109a65fc7270a3a32fc68081911a41292e2758a2f88b601e249fc54f0086011c5258a2f04ee18e4371893f03c24ab42bf52b78d3e1a5c38e8daf256b0c4c4d392b500f2055c19d52b5862603ac19d52b3862e2c92958c9930b9a4a4417c855b03ba2bc45af81cd1ab51f3e44687cea55f1b1c43ec88d10fa1a4a951c88510491e0e4498782a53b4a7c34f8697253a1c7417f92a2a55b483c3a752a3934e4a028edc6e9092a476c2be529da5464a72955c801254f22543bc52a582ae37be074807893274a4494f85fb0cf219dc4c98037007237bc6ad855d1b71264e07686970d3e1c6c10a92a50d4e)) (q (ReplayFast.packedGroup 6 0x4f1618e9186a78708340f353c18c2e4cc29dfc1c503cd4ef623f8f62a7770c2439653b98d824cea9dbc6290da21cea9dac39b073a1c629d9c6b90abd4ec64428420a75f21e438093ad9086221a9d5c8490b2a1c029d4c72b274f1d8c40b456f8b8e15ba9d2c62b06b645fa9d1c87b11514e8641987a4a6c318a49b0530586a64c129cfc08d01754e76365930b07521c729cdc76311114e662069138a72f04049cac14b024d4e4e0128378a72308642e9538f8d721664381538d898a49d69b29274a7171adc265936511121c129c4d21b1f954e1e1d7846f10a2215c90d87ff103a13fc202819109354e1690d915a844309e413d822103d54e0e23784c722b64e0624a937f903220ba9bec15102394dee0e68892a6f3023406153778bde45fa9bac0fd02391efe82890470dfe40a2142c76f0f7e0a129b9c599259718649655305a60a488a9b8c8a926df486c911536d949645529b5d1cf0e594da630f872ca6cf0d4c8945345834a05749a25365a4361d8c934536386a6131423586c509014d86368917ea6bf18b439d535d811a02f29adc53d0e254d6622083b508394d5e32a93558dde1d529a8c6e9115a4d44455535385120a1c03c535190aa20643a78495269f16542618712a69b1954923534b86fa49129a4c31d268f19543ad534589f620ac29553438abe4d06240933f9022213299ec5050e754cee30e872aa6731bdc8cd53378b9e16648aa53358d6e4cce30e931d2663473c395532f81c20302996c7fd10614cae316916ca653194c92353278996149a992c0eb03614c8e0c3852ca643128c27a531f899604440e68f1aa63b11bc98dc3ad09f14c6632985130ea94c5e3fe8402a62b404c0c28fc4a62702c477253119d56063474a530f8a560c4c0d0833aa61b083c0ee530b8d961c6a984c2170ba54c1e1d784f8a60b1204981c80d105d4c060128126a5ff040409352f58d76132c38052e1897212dc23b8126a5970d4c2af52b989921c02958c20f03a9499e10b85d6a3ef062c82751f18dde477e3298754a3b7206424a51d781be03028d5c21d10c9107e2fe841e9ba742942bd91349497439437f914c914f0d0c1bd489b875a219244ac4c70e01224e36392b08f77190c3dd488d862a4ae2445c64323ad221602192f4910715448ed488188b2292a43fc28123ed15be2a9856e84a7154412948798dd2499a43ac61123e1174602485d08ecb18843b248738aa24b82435c1791ba51d3e2a8874e90d31bcc965485b8c6e477a094c0450251213e19491aa8b0315442c0455f8a9e157a089c02d022515f62a8857c83a300bc0e841cf805e073a1abc03106ad0d56018835486b300c41ac40a180560282051c02b01450276015809c813f00ac04f40a58056029208bc02d022d02ce01d80b2822b00b408a436d80820db21b5c04106d50dbe020836e8aff15442bf47a991361ea23f7c89b0fdd202e44d880a908f226c4234775914e1dd2421c8a7109d205645388148f97229c3e547e390d61f8a3bec86b0ef92016435885a8fc321ac40247db910a1f823c4c8850f111f4e3ed87d28f931f6c3e447af8fb61eba3cbc7db0f2d1e4e3ed8792903b210c40e4811908620423fac8430fe91e56421879490cb21d4432485f90ea21ca424c88d11151f0e44687c2901b223440647e5911a21223ecc7d90fc920de3ec885e90531f6441448078fb2201a3f5c7d90fd5087e41b821e90bb20dc42e47bf906e1efa3d0c8370f411f7e44a87de8ebf224c3af469391061a4a3d2c8810d251dde43f86928eeb21e434945ed90d217b210fc7a5043d01663bb80588edf1dd402c476d8ede01623b0c76d00b1002e3b0800aa42318c42a892108ac3153c2b045638a9e158a2b2c54f0ac946663109198869301241a452dd80864b72416c0451059418e393906293271c9c4c949098aaa2422964c44325914b1631392c4a53b189c94e41c98e4a072291dc72724751cf6392873ca4971c9c92552478e4e491a8e4c04723914bf607280a6a453154c91451c78092471a91bc045246d48163929204a5f718fc9044415809210528dec207237912c610684b0823300d408c52f9810e029a8cdc7272335079e02381e683d3011c0f441eb808e07aa0f7c04703dd0dee024837a86ff01241bf437980920de21bbc04906ed0df6024837c8eb31c9c3ac47578e4e1d5a3adc7270eb51d5639387548ebb1c9c3ae41ed808e07b20ebc03703ad02ae01980aa823f00d408f411b806a046a05fc043017d030e02180c28b2715542c9518f806a463a095c045025504be022812e825b011409640c18086030205dc043017502f602180bc815300cc05440ad806602b208ec0350239049e0228126824300d409045718aa615c22bac5530ae916462aa85908b1f15542c7458d8aaa16320eac03703a9077601b81dc83b300dc0ec41db806e076a1afc03906bd0d7601c835c86c700e41b1436180720d821b2c03906c915ce2a985728aef154c2bb47438e4a1d0a3a0c7250e811cee392873a8813010c2044e81806e3a02399c6230e65489e0239226a2b300e48ac52f7846608bc71f475f8ebe002a97ac0bb011e0246048860aa5e7016408987870edd226644d88990e594bc638092ef91124bb644d88990e554bae7ef901f030e3ada974ceeb030e4052854c59f21514b9e2648fbc9f1b04940f08f8c9c23) (q (ReplayFast.packedGroup 6 0xfe42fa83f0aa2f0fb41ed860aaa2b00241ab5513829e046aa30c14b04160c028dac36106ba18ac8da4b45897e13dc03994610bad015e1d384670cde19a4305405582ee0452029c05700aa014c5a284d6aa23188c2ea550f8a7619f2212c6d50aed107e20f8424aa1b14948a6478186aa1f643c0550b81da119a8a7c06d09e9374e6e9914eaa130f8c233550781ce11927abc6531ead54162f785fd07e9540e32e9154aa03165c1ab51fb8c2247eaa7fc3890d3d53f61ea83e50c1553ee42a8776a9f315ac1b04107820e1acaa7bc0f3022953d60e081d8a9e7081c0f347a181f6046a3bfc7a10efd53c607a8171022953be20584b306ed53b604380a88f1b1e843c654eb8dee1d5a059c07d016553a604280db0179539e10781d8a3f747ec395525f8072497aa72c56b06c9538e4248702a9c31b1436386b916dd537e36f84c90929176e2ed8748a9bb1dd444354db914a157aa6cc0cb01924082750c0d7019a3a82a6bc02d006200bc78c54d58722373aa69cdbd1ad615ec6ec54d18f421dba9edc6c327b5533e35286b10975229e1cb88a6a99b212445554cb836a073aa64cce7055a355aa63c36107dd53168bf93a5114d2bee30b861f15f5530e0a98120a983055c2778071036152fe1fe849aa97b131408894bb88d61212a5cc0e3015952de0a4812ca96b037406054b3810e058210fc0db0159002e10f800a9d47064475154b1852e52be08882b2a88b0a5ca2254ad86164da63609368a957131429554858c325212a54c77d0f15529e1d683cea947495ca514791a4861e42a52c6db0e95528e41384d8a9431b2c38c54998c3a1cc2a3ec29705d5519e10e943aa8872e9c2158b94a7d3130c9f453d78db651f2420c84127ae14cc2809467288620d43c9949906060c3c5768b5b176e29ec5ca809b0222060aa4cc82f101a20c43f98163232e2edc53d8b9517b611b41d686c50c320d4c24483cf013205f46ee53d7a7ae510c27d846d176d2db63648b6ca7af20d43c994430a0a18b4a47949906062f445db8a7b27ae2d6aa4cc5050c5a45b435a86cb16b629ec5db846d105e2034088848517a2132c5f551cb8c82472a5b6d49916d9527e32786f906ea1632a4ec3a90bb1526e0e686c70ac152663628b76a91b0a5c43e5467a91a143ca33549782ba13eaa4ac31b0e951cbe360872ea8cf2f142379466a9271b7443e549181d206c2a47c6d3061e45b2a46cbb71f962e9aa45c1cd056152260ae948788da13eaa42c3530ac912b62568420a9070ebc3218404a90307848fa5231a462182aa3fc7d30d2517b63b485eca8fb1cac8b0874aa8f7202c454547988da4fcaa3bc4e128c551d62209473876a4ff632793fca8e31b548bf53e58d9a4f92a37c5e909f12106420944328db058c809546b8dde1d62a07c655281d51a630f872aa8cf510c27d4c4f8162094a420cbed189e21045f753d98d9a4f625a1c641168521063738319108151963789452a8c71bcca2953bb8d864eeaa30c6f90b25517e0ae8aa2a8bb0c643a5545b8c7e464a627c5070a5e14442898c4f17d951463779452a83f049424bc4c7092d313ea0f8c4f184a5144417881917d62edc5e29459824a515e2639254989f1bb43708c4ea83f1bbca298c25283d515630e936aa83f514441988a114f6507ca2a8b5b052e1b0c3d285dd0e5951563768bc4a8a71b3c17c871ca8a313e427d83af02ba2a52a27c12506d2126a625c6eb0dda312a9d1d44d09f217942f493a323255136373882f106621f445785e32325512e90792c0a8931bac0f092c124f349e417454478dce4faaa22c5510dd621f2420c8412887057453d484190821d2a8d5c643235551062ca858ea87f0f9c305543d86121b0c397543b8162190c12854398eea225aa1bc07700e613daa1ac1e121414e2e370938aa5ab02c432192d4a8671adc99d5431852e2d6aa17c12524a945ee367917a984b11bc2368c24a85b049437684c524a950ae09286ed24a950a61d780b10c86100aa13c14d0259509618a8b20a847038c1f9542197da507e1848b5aa83b1f24349541b841607b2a0cc06f00e606c2a0bc5950ae150560aa81b100de0c02a09c06d08cd50460a48126a81f0c743ae540d8f0e1db2a05c62b06c15026360933b239e488aa03d2730a550a8e406884910fa12141518704a80b0e4c10294038a2e10ea9f9c6db27e54bb697688a8a3e7185c8f95401811e030a9ffc089014d4fae23693eaa7cb1bc49f253fd86ea10729fdc6b327f30d1c1ae53f78dea19343aa51e788de1b9435a91e6a7eb11bc37293f38d6e479e8b384f90bbe17948f3872aa7e31b2443e53eb8d824d948b384f911524faa9f7c1890a55476e44e836723b51dae3b58496a7db455c27c93eb8bca1d1a9f4c5950e314f9e2ca83670b194f962db8590a7c720cc27d53d7834a04440c045918b1a16442f7865124524f5c0f353e18b2a130c38053dfa2c21cb29eec1c103a94f6e088830909121cb440888a0a7b31bc42db87190e36130c17e849506ce16342c885ef23924f5e0de8570a7ab0d0c1bb53d3830a125a9e8c0b11d7d207640e87a4a7571adc36f9383098e456c1b3882f275616329e7c6b908de131c982535f8a024d7a9e6c64d0dea0e6c1d4858ca797193437a85930b1a08342ec53c18d7e4f029e4c4e90b7e1c629e3c1851f5902d611180b504f1) (ReplayFast.packedGroup 6 0x5bc70147d58faa05ec0b78c88ac37124c681520b811a482a6b0cd1d0a4a346a67bcd851ac20b7c67b56198a4a362ab0bcccf1a8e360c1568cd4ac0f032465c4d37999a04fc69b4c2d8b3e30b2052c3c501a602926dac2a9027a044a603c597180d2dd62a9855516ea2de42cf8b769b6336c46da838b1b9d336eb038cdb1aad58560a1813b19c1584e92b878b0229584606d808501751f5668a816d19250bce92b86ff0faa0bcab07c0cf00fe0272a73c5530ab2539ab06c15309ed582e1d0836099af051c5c1c0f902352dfe5c18b7e999f582c66b82a7199d582e15482ab1a915826070808507c602a2b03c1ff03f2350a6a6c031005e35326d8c393071e36c2b02d60502f205bc665560599ae05ac68a5603819e035c64d560187d20d8aae5c1792b9557fe00a805d015157f61618dc0abf71a648b655f99b9e14946ec55f7810a02faae5c17b190535766ae8d7d03ea35ba6aec20303f235726ebc39b2b9537366e685251bad57d6670852519bd57ce33a9390abe305ac07a8d20abdf54246f6552d8c1e54b2a84c5530aaa5422af6c53f0e7557ae0a78120986f30c42cb8c36abb703ec08f5509aa12576caf4c59f0b4a2aea5c1c597170537062a985591b81579e62d8c590b4a317262dc5990b3e316aaf2c01d0151342e6888d0b0556332a67cc041007a33e2af1c01d0239578635086ad0aaa155c25e84bb08160de2aefcded1bb61bfc6c955dd87521752aedc5530aaa576656185991579575e2aa855903d557562a98559042607629a1c61906a64d0aae9cdb708fe376a699cd3308fe34daae8c41129d1573e2a9855706c1573642e876eab9715542ab84a306f5572645e88bf00f122e645c88bb00f157166ed8dd10a4a34faadcc3dd073e0d7a511c035144554262a9855515972afc5658597158951860a8812099ff33fc53253b58aa6155403180610ba54a4e64f817719c545660f582749dc7039ca844edb8d421a641d392929da71a8434c93b49b8308440ec4d2f915648b267fcd2f1a520aac6664cc59b82375c2498cfe944703ec043920a93fb154c2aa807500e6174a4fac3af09f9279607684648e871b443a149638c661b6c3a442c5807a0b1474a47738ee6135a4acc5ef0bee09e23f1c14d0952162e1cd84f28b131bfc2ae8a228adb0d0c1b042c580823b6cae282c489631f8c41342c5858a01d409642c592b23b8c0208edb007e3adc2588eeb025e162c0208edb004a008c07c837b1d0a16242b686d506c23b4c23f89f513ca1bfc2ae8ebf058a3ac22b6c58b007e3adca308ebf0dfe27d44b1847f05563b4c758856d06c116260208edb007e3adc2c486950d9e456436695b91da63ac423f855d13c925660208edb007e3adc2588eeb0b1605341cd812b09e603e436791590e2a1b347428ed31d7e0b4c75882ab0aba25622c5c03f1d6e010476d8cc5198627f40a684a9073604ac012951f0b160deaae3d51f024d27f64fe80411db657162598ee8ab871e643c3811293fb00fc75b80411db627f42c58cc3198a5706a8f812e93fb3b8c01f8eb700823b6c4538ed32b82469c2588eb10aea3bac2ae89e513fa131c51155c1896257040a58712ab8304ac25880230e2656fe10581eaab7b03e40a3812aab7706f40ea54df88de537aadcc1d905a6084c2c755b78b264f0c2c655b58aee084c8bf55b39fb238e40b88f14aa731ae4a9c55b181d603b419c55af81ca03b41f9542381d6508aad6c6730cda182aad5c46f09fd56a62a581ad035e56942e595a78cfe0ccc38955a5a32a01e42e68712aaaf0d4caab55a38a161522ad0c1270971567e3738748ab3b0ed422193fca39b4734443559b84220772accc6450b7219da93ac4cb24e9565e4438704a8ab515498e53dfa7be1d1aacac46f2b19564eac9871309d213ac340d2810cff1a042f7867eab27116c29a8459232a1c4aac8c62708a619da43cc55110f1563e365873cab1b1cac8e79306905720ac993558b8dbe13249785589852e561e3768774a64710bc1d786350c221cac44f889711421ff4921876708064c8c27e558586ea527cabc84c10b2620b410695838046079aac0c367085210729d7c6350aa2167c9d7557f829604b2abec843112d55ee44f885f0cbd55e61ba86f9096d2cd634f8b34aaef165432f55758b4a1c028dbc555236d4ef689593bd22991ef6a9b856085070344141809d254e1ef2ab9d5370e0155c614d80fd05a155be2368774aadb1c0cab5c84910e155a61e484290ced559e2da95658c8a19daab1c647248d558691287a6aabf14449fb555d8a264fdaaadc51323e155664128830aaaf157c1e495558fea21328bcc365074645e2aa9c21303b955461d18364aa9f0a5c3ba554d87460d7aaa5c36925f622b43fe83feaa930da44415547861e1cfaaa2c3ad0791550e31986130866197aaa0c62d291d54b631986db0b4a54b43a4553f8d4a0b2aa99d533115954f6423886ea9c7538c455553baa6e1c0aa9cc5a50abd54de4238888aa6b165c2af553390be1982a98c6110e5554be30886c30e5554b68fc865e8fa71b0439542eda582078442c87d305d94efe2e093bf0b25549ea93882caa57173402d8078aa53117423380e1084d549e08181052a4b1c4438586b2aa470aac0e755218256547e08281030d65547604280db014d546e3288274aa3317bc2fe83f287f3)))) (q (q (ReplayFast.packedGroup 6 0x5d4e1d684feaea358fc05447cb85d61f2c443574f8c1e1694a9c953d0cc15d3607280acae9717bc2fe83ee868b0d141b157498d8a183c2d2846d06a60eb42af955909fd5d1e31b8660ae8b1bc42c75727ae3a5c9c1ae521580424852ba1c34506b95d06b1f92fcae7f01644038438ae7b1b342db93e50ae315c42ba8397068618ac1ae573b8dbe131c382573982a60472b9bc07709e55cd614b971ea5f3039c97c5733908621b29d8c5ff0c0618249d85731829a04aab97c59f18c95cb60838160ae5711b427f5729840e15da8e1d1c3105a1302adad5b50bae45fab93d71d00ee0e8c0ea8570ae4b185411d5723ae3e2222b90c63b06d24e1c2c1571f88da21ea899c6bb22655c762bb95b503a94dde9bb858cae37189c32483b525921074a8e856d07e54876904846f24395c6604380aaae2f1edc3e8553f8d2a54fab8ac82510be15841178660ae2755fc096814705994d36288934cae23185c35f8560ae1f00a402496e88697009c1a596e8a33f11548cf520d82ba48322f6c3af0bda50eab86c5a52e17538c4b156f38d721afc62052bb83c24aecb7957098c4a264c34a916caa6718cc30789630b4a54cab83c6190a9e073410e8305244a1e9c8b757058dde1d5a93cc1e124f25c0e2cc92c0ae03458493656ff8d8e1694b7856fd803e5bee0118160adf31d0439f85ef2def1a543ab556185020874ab0823aaadb55b43304e3981360c1471c48a3860e087414091730f5f08dc3d788a2945f116451756f5854e1cb2b79c597258130b62d28c2cade30bc43708702ac8f1544b234b4587522d12a95c5cb2a554bb630892ec822b04fc08a40a383e6028a9dfc6a5277d4e0e36f9382a83f1bb4a0f4e11809238428e8c3ad23a112c61c384b0aa9718fcaa542ed8dd60bb2a62c62b298951663769458a60b1b14982487f8c6e21fab74c64d2dd15aee1cf96baa55301149545637827a58dab1ac0d12c69587606f961c80ab04ec02a552383fa548a9e4c6f127914e3e36e938eaddf0e8427956ed88224cbab2bc1572cad56ee29a95baac931504b2455398c1e54e2b07c16d2c1d21e631d8878aacf188cab354ef873253ba059c0c701655bae10781d6a9b30334a6c4ea181b23a82439c6e310e51d3e371874ea8e3036ca3842c580760b122b6c3970ad957de06d95f6a7ab0e84ae745f3872e4f520e4c5f30391471e1cb91c6a37b00dc8de56e98dea56da976d2ed2b3d58b609f962cadcf1bbc92556e58b8a4e92b71c4630e915b861f1867cadbf02c4321831b0e9222b43db87fd04aa17ac20256dd875213da941c21525055b6e10b85d8896304e41a0849306b212c426c56d990f61f34174568d86ba5a341b056d7872203643b056d581ce02b2b69c3a509e551c604294e90cae02ea0fcc03d02721a7a0e8c1d528e2075a0dac1f90aba06d40e856d18d9a15c2137c22304de0242b67c0e108224d72b66c5f508455b2e32b8420a9cb0e8ca7256c9828a1a7ab63d67b02355b1607292f8ad87037c9cf56c1a54e5a3a07fc0ff03555afe07383e329d95af600d8360ad7700e407383df00f2006c1af5191842e464204ac0950126182ab5cc0ed042e19d414956b781d6119aa79c1bd29e55ad620880e108bd5ace32483b52d63189c30555458c3a5512954c14925515abe37b8992ad5b189c1da92c92d57096cb54c0df11095a9e1d583c8ad4b1b2c9af56a38d361a8c38e56a187320de28a7c7270caa1d54350860a84f701c48a7427384f617fc139569f8ca619543268b2ead3b154431892248e8718a43a1569b8b721c4aa05d40b07e90fc61f883f50c5615b2b4cc89f104a1592a9ac60f2a6944f6217913ca75f038c97c513d81623b72899c6e9098e4eba770cee1227a0ff4899569786d2165c44154f7826653dab4ac4b302555a4e92b882709b55a461ae966b068a1072084c3772c820dea083c109020d5a3e03e80c7013d5a36315857098b7316c5f1568b80822cd26b6c41929d1045608a8d6d09b15a263f58058ad0f104407080bcad0b1dec04f83c106b932fe0b8807f01a632fcb3356838a7a5a060ab84f6acff055cb1c567d8af207aaae1d5c3035559ee00e80a6acf305c4b32567787460d82b3ac39d06f559ce1f480a8ace3056438b83a909e559be07180a8acdb038c053566b86860e5c1ae5669874213bab33c0d3078a027ab32c07f013d1d7637b85150eb9598e1c2836aacc3086403c565f81820c7428f565d8bea109ab2dc5c30c4619e2b2cc6530eb5595e1d2854109e9595607d9626a9ff0104a7f5653801e005c03c565183820a72b27c00d002a01e28e2d1c50235593607e811aac9701b403884f6ac930e94075845eac8f21ec4288582a38b471407e564584321752b21c44b16515906327858eac7f0224045860aab770e940a684a709dd53e61d194f8840f081cadd563d80e604b2b09c02d2c2558ee016813f0722584ab1cc03301c601e23aec6530eb94ca628a9328a9970d1c1b1477f8c46325a12dc25b04ca182a051c0a30efe532ab1bc0f50556044ab1ac231014158ce29981b0ac630534253812aac5f009c0ec562d822a35b426b562b895e04140955629882e4b72b13c1530235462e038918aac4b08641088570ac4710649ae5621a74213fab0fc39708324f528c8c0ed2321587612f81e9003e02fa6fcc031071a495a435c86b1bf2) (ReplayFast.packedGroup 6 0x9fc1458b1b15ce1904a4a821d115a22ac3db87cf2fea094417585e9032213fa623c46d289a488c5c7864530764b145e68ba10a9e601ca2d4497875e4e0a171d8050d761b84c00846d188e191cc3896af05c60b545df8497098e205c40a921b110e3f2c911870717422e3c2ca92538886494a623d8010dc2311cc375877aafa4b02c3ac77904e60834110583b8c4660eac39c3a708bd61c63709187179e5dd440b986f08da5abca0f8bbeb0df11b435d8bd517a21844bd8c72b28df227444b887d248651babafc6bb0b4a5ec2ab9c5a52ae654e2623c6bb17aa2f44308872b113a225c4249243188e5cec5df875d2fe5311e35d8bd10c221cac44b9243113e215434882d705b25e9c5e786f5188e4c1cbaf586d8f820aca9bfc12502ba49549bf84faaebb0eacbae58118c7e60443a453738d764dca8f1d1e304a961ae10681ecb0d30784bd3586785e2438a2edc87b10fa22a444e85dab0cb167c2be58638db6493ac30c8110909482671084632411617e3199208b0bb0a2c96250d58e8e22ac86a88a8ae37110cb8d47ab8aaa173c6f642378c1e0a04a4d87ab046d5ee6424880d0d76122cbdc8700b0b75184af58336b0b30734a4d884b056d615e5739199171d615632484432f9615b41f74f15839a0c1478a524d85164932c29c8a90e9161460b58f5aa52b1aec23584c70eea4a52c26c5a50c1e1b6c35d984cb09f0a04a99584d915a22acc22882510920a862b082a10e05612e23184fab09322bca4a58478c82485ac22c5a50a9e1b6c35d88ad1156209442497b110f9610e3048278a62f20c42169316b08318943a04883898e220ac1fc7fd0cfa10a4a14583dad521082c1dc5b50cf160e632183ab244960de41897b3875e5ecabcbc4852f2e0aca2edc5db0e5560d631f8746a7c3527c9f09578b0671664a4d45838c72160ac18c89728af490c7e54c598b4a3162623c89d188e193424a8bbe988f227440c889f10aa311a24ac6df098e11ac40c8849092a4f9c44a538386d24e0a62ed1cf290d31263078864988f3124bd397d1188d312662e8c490dba515ab0ec2092c3960be06e80bcb05b0824149582b915645c2c14d101220e1bfc869582781363942c12d6d52e9a19f2c11c6250e7560860e582b0b03f0ae4359581d873e1072c0dc037006a0b42431c5510c7a07844315217a42e488a3a1c5050e8560664b189352f0d605e2da949eaad318641a983ad0c8e18949118831104a1fccab492cab02b55441b2839f0ced55a62ca9568aef30d4cbbc58139ec2452c23f9128b023118c7e550d590fa486ca374f45a1aa51847a257cb88865f2cbf7580fa08e3ef40c29008b01b118c983580ba45a5dd4454580988c6521ac03d71f115160162839110b007440487b847f1e8560065ea947917ad5ffe1ce84b8affb12ec25c847506f15e2e2a883af2f155ab6b5692c4aff71b442bb57f982ba3f5abfbd04b1ec205dc73b57f5a91a2d5a998d3311f955fce7e58ba0afe302c476157ef8c4e110cbb4575f8eba2e82a1dd75f28755fb605d8420afd7110cbf4c3b507e55f9e1cf8364a82f072c3689416ae5b0254b9657e582fa3872415c42f10563f2abf1c8311f951e46b6e83a90f215c8e35d8b57179a5bfc14b854f0dc25c8aaa7c6e12a9d5f86326858ca67f4cfc24257df87420d92433c8672d4d5f7642f883eafb71b44becc6290aed5f5e26586bb2f0e1694be988250d12223c38057d5807200dc2bb57d38d760d4c9a09786a5371aec40688490e121c142ca8689253645fa982c46d2609591e1b49646aee311acbb857d188d6125abe7c80d0901524e2a89492af9b5ee424046fd901a1b042a792cb06a621f437e8480af97547421057c9ac7e02aabbcc89724863f9c236889d101a227c3f99779294d5f1e360846b2eed5f1603a8460af8715741ab57c18d9a5c72a5fc1250dda52fc0cf4fb38b2e3ecabdfc3532d4d5ef60888968af77195c21157b98b2a0d348bf57b78de21632bdac13d09095ece3218864af631c0423d9538af5f05ac24257ad808e01242c957ab875a0f32bd4c1e110b54aae9558438af4f18c42cf86dd0afd5e9607a8112af4700b40188488af43200c3ed8356af3f167c36e8702af3b18ac2b9579b962a2c64a4f8b1eaeef1544bbb579981fa047a6e3c025004e371abcbc8110f8d5e5621696a6af270434242579190aa21e2bc7c61b0abd5556aaa94a68f4b120440887a4af1b154431d8864af1718ec9125789a4863f9a44ac6bb11295cee35d973aaeeb1aecbba577f8c6a5dfabc3c3532a715e1600e811a83031e4c0c048958dbe2252bc1c0750f2301cc2ec41839fce1e440c157818c1e169432f577f885a197abbed5392a7b54f432f577b869a1222bbcc17109115dde374887ca8831edc42f824f0cc2077ca2057758aa21b74b8f57738c9a1bd42c75771898e1212bb7c369270e21e2bb6c3c30cc95dae1a3976a892f1b7c24b576b87460d72bb4c3b507e95d3e1a9974ea91b1b84a4657678136188411d57659e7a39740bb902aaec7131c62b5761a8765d54bafd21b0f655d763108864aeb705f4815562188da0eb4b1057599c6a05f4788575782a21e82baac46d075e13fa919c635246531ee2cf825298cf31ec633859918e10fae2d28c7487b30f641f5860aadb3154437581e12db13f9e23697529caf3f9c813816d1cad)) (q (ReplayFast.packedGroup 6 0x49f438d4199834a0574c8788350f2e066c0cc80b1024a6422c87c4fd09f60ebc2379908b21b2e9458f80b1296a3b92c85c2331ced59861d39660b2132f0c9948ba4b1eb058cc7a590782c660dac82c3ad24394dbe9b78888b2070d341a9873317b14746310809b23a1640601192b0b1ff1b6c3a358fda8ae1fb2c7dc6c115d556a622495a895d751a457558f9852e1b2443d58f782c629e4c7ac15d202563ce36d9216b1e30e9c9c858ef8c1e18445ec8be70da24d7ac76c15d14f163ae28d841cb1d318943138b98b1cf193c34a86970b1e46dc12bc2090386095c0f352ef8d7618449778894880b1ff420258e5825a049c379951eb1c71b2c39d50bba18a3cbc23f90bab1c340f4823847f1e25621e09f80f5310d637e010801f2e4d637696583532aa9463604d862123196186c3087c6b1b7131c44488912436202c3b394872ee205ac29558d9803a01b408e58d7860a36e2723c59903c2391abf8d173060e0734bf8889cb1ab5c4445291f2b17b189cc5e58d3a3d6081c2c758338c3660ca3d5c5530f555f0e1c797c2aeb705dcbad587f8dca61faa42c6c52909160e3718582afd7189cbf552cb8d8a4b2ab79c6c52de5526e30d949ab1a31894a4742a38d7a0a8ac67c5950b32163463958cd80de17626dcc61b293607346dc58cb8c4e19e2c56c59918d1505e30c98ac85631f0c42482b1282e1c1ac64c5ef318f144492356b5874e5ad240fc769103d631634a924ab1871d643ad86950bde45b22eec46d28de1cb42ee85df10fa20bc8ad56f78c4e191c229920526be19f419196f6afc31bd4bf058c188a60fd41fc9505076e59dcac858bfa58a1462c5ec4530cf962ee3d98254b173110c20e573782b25cdc18058a980ea62a22b8d4f30ae162de107833cb16b1b4c9af58b3a4364962aa3c6d32a8d4e6e9cd91f2afab18a4bea58ad86a662b2c58c5b50ae562be44f87f331595b5e036845ea6e716649b9953725e94e6e2cc939a8ebf1d7cb6b48678756219ac56c42b2d4d62ae30785a52aea55acc5358a980da1182c53c635085e197ac52cfcb183d628e314948ea4bb132c44e88a110921d9c97a925d0a4d478e0f091e32e054e6e9cd92f4b14347ccabe9702a75b1b842cf9869275a4bd2c4fc6290da2132c35d880d10925f32c4ec34d0b2a4d823c7c7d90f1e044abe6d7cd25e953762a794dd2ae9626e2889562a467184c91957818c6a10bcbc058838df2620a1afc34306bd62663248420b12f1a3498d58958b2a4bd2c49c6330cbd48c63249230b12317f41fb56f18d7a5bc2c47d49f155555d635c9574ae2b1ae4b8a5371a6e21d22c06d80d30fd4ad695a91a6b11b110c926588b8a1e150ac44c4c90a4d61be229986eb10f503408b58858c4a43a2a96c4332a59620e1ba84c0a4a7192492958818c4a1de2c3fc63f0e9161f6a2c8ab0b0f761b40ac8546b0f31be4328858eb0e301bc0368300b0df189c926586d8a8e5b4c2a4585782ea38dab6bc6610cbe5b5c380425d867a097419b585588a619fac29c55129f64b021b9c5bb0df219141b9858cb0970a2c18f47a58a9e0d4c3d254758a1e51d2a33c28128cd1f2e37082f1052e1f2abfac46d09115d9e182821d05025d9abafc0b1290551f6178947ca96351649b78816a52b11b437084c726fd21fe42486bb0a9e5d7a3a5c59f03c221fa2f1c3b530a9094612886bb02c61d2c2f186d10c5245b4a47832114ea52c45ab815d08da1f041788d0f2a9d1d2e370874b17ae178c53a983b179a5fd45ab854f26520a5c0889295177d60ee187983aafeb1aec53a85e3179a2e842a7815d08da5d5441787c32fea52c4c1dc6d3291e461439f583782ba403a2f1c74b17ae178c5ea5809821a0b22bafd75f10f95c8e454921b29111d2ec04874b04a20c4c5e88963115a22ac41287c3306e52c4a4791972e4552c653a86bb06060c3ca588b56b06f1aec314862d179a2e3c2d292cab0130944189980922e160ae53a9857179960263a586250e8a094418f87790b2a1d2c312948f0d7622ac42496f116ad1d2e370874b27d6057455b58078c925ab2c02d8371f954f4617893d0afe7040c09752b58c8a60ea2f1c6e10d76178c5df84c7285e4d9440b45e3a6525fcc41988a128d22b9a2edc46d0bb617742f192b50e551f2e3e5973aaae71aec1a99572b003516440c982aaefb1694bbe57158b4a5c52bf8c7c305615e5e0ae98090e8d3176a56815d18b95dc635d9770a9630bc4a5851d98aa218f48ec573580da0a4ab44d21b08da13fc2f4971eacc711b486a54398a9e50e48f9474b88da0c64c25874aa92f05540d8541f860e5fc29f3d17f2cd616429c1c4c72fa54436b4496629e8b1a544c942e382221dd4c36425185c61aec3708251230e2f3c9c18bd10b3e4f9c5df8f4508d6154437086bb283e206c40b88552e3e0b84bd34f458d760b8c3708251230e2f3c9c18bd10b3e4f9c5df84c70df612fc88685cf0c52523c5ab8a7505e204447a253e7a30e2f3c2a886f723361d5c58d85ef2582523c428973516ad4e0e17182510d761894b8496af291e0c0c5df8b5714ea11ac26382f1052e0444bcb425197ae0c645eb825117a211b44b188a92436525c53a4c478756197c9f383fe84a32f5c37082e30c4a523c5ab829704a22f3c31c977530a509461718625291e11b45ab829705e21b8435d944d188e) (q (ReplayFast.packedGroup 6 0x3a9e0cc92690b32020c2d2909d18e525be75385371dbd1f5e04186d317e9069e0418b9b24d2069c5c58251322e066434a91f3112e490c7e593191711069e5c586b5322e49a426581992762227440687d711421d9c44f88250a461b5436786d3053e14ac29381a50352069c2818fbf224e16542d485a50b565f844b7940307f61464251914aa24f4ec444e884921bf1b8497a4fbfa2924f341b284f7224e05340ac815306a23efc86f8f5d007a03ccb8092f2b22f1b4c5cc59158b4a18dc14091fab2271a6c34a85152955644630c990381366372c3ec8a527716116324841cae0316ac0fe9710a97716945f453ed8c164ffc1f94a8da4864fb24d2cfcb08c660d2484c09b1ced1d7e2658250869f209496541b98c3646aa041d70124da22a490d948724d222ac7e592231032020ca5d890904a21b54369815d152e61f4c818a8c81075c0423694bb24d21b6c0cc86d30d6a26944d08bed30c6183c31985a52dbe61145f488ad115622a4268882510be212490d95390ac2521c27c834f03fa06e404180f70ebd64363229590861b143c18659038a1e5c6ac7dc76323e560061858a70adbf1b6cc3194cd2ae9242693486db03321b4c34a926d063222ac45488af10921d8c3b39701099660049d892f52aea2fb45e485950b3229e43228909293e16340ef8bab06ce5b7c592828b0a4e45a421498e90cf55c0693688a90ec6066436991f3177552ee0cc970123e52abe3728aaea763185c3e950af898a52ea84ed86f08a6189c36a86990d2e1924b5992c505224ec42b697412fd53b068578ec1048e4272c7bc50b0a852e4e2f58b92b09b08748ae57a1a6d63f2ab2dc46b2cb55d7e4569234adc711b41a984889bdf37bc837565b898a12022d8c3ad08da18641a9854f163e488c9828831105e20943f98865101a4b2c1e783c90c7212240ff839301a604fc2d8555586a65554a42474f86ce165c3a74ffb8c1e0d4c7fd93b8ab9b225c8ab91e8ab0b15b4896557d8dca4faaa8ac6e327d549a63678bb924d206648f98897248652243678a7ca9c7185c998543b8b2e094a9f0c59710f149ce21787d324e646029d5c6e92edd49a636986cf17e130d661a9222a40f03b42304ffba40e5e526b9cd73259530be0cc846d0c2e1ad4ac641998d9e1b540cc8bdc983309fc8e541998daa06645d94afb8d2a466a3c7c31d13250c3635a869b27c106667fd819928760c349fb43b1873a084c2ec430d861a0944a1d85130a2206643268c2f0daa1ad423683b118322becac643b18d6a1a549d584950bbe227439543578c221f4a186c46d099630bc14f86b524ea0c3444e8897101a490c242835702d6521a186cc2f09964d9441d852724ea11b414f86b50e5e49a4417880d090a05e409d830c86af11b49b29269290e488c27c883b113a0ec4293880d090212141c580f502761e3c1ab54ab8c9e5612a1dc6d517c14ea67f391cf277119c6338860aa71b50ec7e5518990621ff4a4147d7805a00c42454199833230bc36a87d728f231923ebc6dd27d62f820ccd38d0daa1a543eb8251263206643aa8511231229e440d87fd295506660cc87d704a214443238c2f0daa1ad45ed8611275246220ccc6d50d9e191c2e78bdb0332456e2cf91548faf1f5c93a8c2e8faf11b42658c2f053e1ad4a04936510764c9c06b9345034e0c348ad8c6b03310c36a04846d0e5e51a4934830d105e1f5c40687890fb612142408113071654528adc46d113a225c406924309024c1c8ad838b08760ec4bd054ab97822e8c1b4975ea71b4e3436a8b1ca71b4e347fd86d517c21a549c9c6550ead4e3636a8ffb063a2f828c4d45917813feea3c8c2e98d71b74308859f25e130f630897a72afa1caa61bc42f1f9630d69969428985f1b543698bde985b5b8c7104be98db6538cc314be7985e30f42cc8c3497cb30b461b4bd98b3e165c6354bcf97be4c145cc4bc380ea01cc2e98712976b0e749c9419b8d9a066a5d2c5c30cfd2e4e11583ce8337191c377819a8b6357342d84aebb09a618a53cc19917d249b453c972317691d362199188833306645e18bb50e9a2f3c262846b15d52c7e911955929091d363a68be703322f0c5da8a7902c60574809900f0a62144c297850120062e948048b93098e10b45f28be30dde1894323990325b260547fd419983321444c7b4199979e1bdc8cd8b1f062a0662575d34514f11d365da8bd9179e1b04b2d99110e9a0c4cc868be932262f0ca55883b0ec62baa3a6d9112cb62f645e78bb5271a6454c898be931f6225c92191570e9a17948ad5915976a2f645e7903717861314a60910eb2274ca4b578ba5085e2f8a9c6cbd90e52141c9c6590db21a2ed29c6cbb5271a2fa4c86d70131f54e36c88904b271a0c74c86538d97b22f3c5da9329271a2f0ab2dcbd9179e596c5da8bd9179e14b49b2883ab2232f64b2d8bceb1db194c20e4bd997b263b45f44bd9976a63bc5e1846b32222e4c3609365102e2224c898ba52b1a1834308861717c62f6422986470cee16542e1889517c9644e5da851323e251645f258efb2222e4c5da86c108da63b45f4932931362e945f198ef2b1963b6c888b93176a4d944549235163e61bc5f186110c6663b43415911a8122ed2c87c41d32130e6c1bd565b834a29e293ec2850402080c3814199833229e20cdc6230b86596c96c856f0cee) (ReplayFast.packedGroup 6 0x133c3aa851123362cb2267c8492d3e524c61e82d7271d10ee0cc80f723e6227c42f889d24d21694307829f0d6a629c0cf4351985e03da186c6dd3155067e265846d101a12041a88485260a47cc93a9365112e04ec41d9243264e521c06b97af01ea044c3c587e10876169489340f7833e03dc5db419f833e0664186808324d21ad434a924b176247cc44b924309a22ebc28a8b9d075e133c27e44d1913a212440c86e1099211bc92a870505b251ba1d9c59910f103de07b819f176103de35a819924d20c340cf80f70b4a185c0418b9d2b164ca45d740f78b4a185c5d880f7314d067e041869526322e741d780830d2a0ecc4c983133136466c58b80b1175e11bc092819f099f0574538419f833e13fa1d9c69501064c645ce830d24d22edc0cc85a50106185c36a86cf0d6a0ecc2889595175d0ece9fb927e861b1b4c5dd428d95f6020a0cfc8350f2e067a07bd8fb10dd020e07b80831779073e36f92b8837302c48c48fca83470e741bc417f8a9e06e2087c1a50a5103de07b808324d206642a786d3053e1ad414681cf18fa2924522860f021e133c268817f0c6a0ebc7e58831104a217c43285610cc2197c0db81fb0fad05fe36981cf010649a408784c718ae134426784c3061a148c0cc828d18fa183c5228a4901ee1ad434d86951846143cabc84b718f20d9c36e86310afa21448f08855108e21c444797870ac2198432f938f03fa0364b9f410f861a148c04181cf0da611b45228a49051a31f407b926903320a7c35a8ad302ba5f4c6078517184605fc087888f112a55d462b86dd28ea31e2087c60f0a9e20942af856106a2043a0bfc46d0bca18c427f8c79105e51d4424889518ad043e42f815d08da198432f81fb01b210e440188010f3e1a7c95381b70346043c43284850766204cb1a879302fd145e236860f148a29242a7829f0c6a0ebc7e58581106220bc384882510be2194406855f0ac2198432f81b70a2e0d440fe87d7886253422c0d38911110c3604181cf0da62d320e7c19923e649a4370830c836f07ec11381b7039d145e26897b50e110c362c087d70332185c07b86b5113e20942af83512e2200bc934889d1092225442f88970472020c380870325ea1d7c2689701061a21fc8fd865f01b2515c21c85171006283c34f45178872145c4019475146a1a7a28bc43913b2145a43fc30d0b022274424887e861b49a444e88490d6a03dc380875f0b02225444b9243051a020c6298c73061a629243fd2690d6a03dc380875f112a020c43f8a79061a2f2a43fc635175916063eb81990c2e03dc35a889f104a157c934889d1092225442a828d01061b7437e938f0e02094423d943910fe18bc318863b18a6307c1da850f0882160420e487f8d6a0664934889d109203dc44f88250c2e1b742af870108f650e49c7885505ae15fa3ebc19901ee227c412889d1092215411c828d010649a460681a718161b74908938f05ae21fa37ec6dd27350a3637e828d01ee020c93481990d6a1a6c34a91f3113e227444b882510aa212492192cb112a069c6008c0b08da3f2c36e938f29262fe49cd870104a2130c28784b70b030d9c16b85808dfb0a3407b808303321b4c60792cb108a490c7f3815d15a50b1e9658825111e132c97a868926850a3616386090c4e03dc0cc86d30d6a1bf476f8453051a3efc1a683ef0fae0fca146c0830da60a346114fbf8c2e536c8f94edf8a3a317e28391508dfb0b1c30485ff18be110c31386d50d321a5c37e867d0ada60f262fc6270daa1b4c2f1986f0a0d2d362368c5f24d10a3604186d30332427431384530bfe19f4304821b2fc6114c31380f7010606642a786d30d6a2094bd9855f169a0d341468ede858f020c34c86972d662eb40cc82c705ab60c48f942c78da6020c34c86972d66308c7e58831075e1ad40cc926901ee0b1c16a854f30de2d340dc8b0a85ab09443af8fbf08da0b527dfc75f04a2185c3e9889f113a209440688492e224bd438481cb0d120bbcc04848498bf09443af82d5a68a2b4a163c6d301060b5434c86972d66308c7e5882f10920b1c07b81990d6a317c7df909d8c362c2a62fc0f724d21ad462f87009f7f3f2c41888250abe11fc5698a3182ba058c78142d58d6a066493480f70c2e0c0c956889f104a157c5188c5f113a2124380847b28721c0c23f82c705aa61bc18f8f4a98bf1b849344a3181ee49a40cc8303255a227442490df04a11f5e2ff862701124bf4b7046fd8d321a5cb5997eb258a022497e45a988da4d0a11cd87d259503de35a819924d2020c3eb823901ee069ca0483ad23e6225c9218c5e81ef16ac2cc85a9053e302c51a8a3118760d4c236861727724ea444f889d2ef220943f9880d0dfa5514a5396e3090203dc069813f25e5317e27e815d1551307630483ee847306643eb861724d216642d285950106153c34a8c1d04722f8c61f8c5f2762227c44e88971032490c7e58fbf183e633ca4f836729be314a11ccc1d01062ef493481990fae185c2cc859501061ad43af846d0fa6227c44e88970f5a203492184811f960d342ae8bad0c4e1a6434b864908865accbf5867b0436026413f98e704722c1260ec595183a64340419269033216945f74fbf8c9e194460f8b49075e46ac5834edf8d321a5c9f64ea7ac7e029a60ec7d7033249a42cc808318764f047538fcb1839))))) (q (q (q (ReplayFast.packedGroup 6 0x4ba6b2780a6923b246c48e8974a5730ea492242c78d8a0b1a6c2cd85251305dc0b68ccaa50b08647df5245842e145a580c5530aaa4914580527f8bf217c4196867ca4eb17e42f89288961749a45858b86a4d32bcc1838b60a4c3154c2aa821924c136662fc85f10cf9324e6498d99078a3672930c3a30ba92ffe30085f107e637446528db724ba2ffa6b9c6171ae54976ae98cea97ff0f145ff4f07991634b41188d28995f33bc657818b1a1136167838ccc9a8b07f41008d449a9715542ac828f051607a266ccd4b1b0a0aac66c52558d421a6438e44a98aaa155c254837a9ac7350c2ae8d62a48b2c242cc8b04948728dc2cc8a42961731bc0e68b0aa423154c2aa92109aa70aac6a9521196f6165c5c0520b9ab235fc1188ca4a3fb35646c982ab19d547761069226a387154c2aa8c7780e201bc2e941a38aaa155c0d14c6d8aaa31b42d2859718ed31b62a985552e5e31b28d5c65d1afd46262a985592dd52c1e0e68b06a2e307346ac4db39aaa15746d9515b800a01528a4c71d07524c2289cc1012415449e35085530aaa1a642e7820d0e3a43f61d485d2a1e70aa41559074a1bf592c84ec3a508c940febde88f4846f087411b4fbf874e145a76fc4e129413b1e5c38ad302223112745c5110eb1395636d89a49c8b0e949424c7d8c22487a2c1d26b241e160a629d0191c6e08c48114c4984a22f4a606c111039a3c7a604d0c3210a08c473749a78bde5b324cfc9711ced23c6478830512c92666183830b2b91263e1d1969093131b6c35d875f151a565a4c1c75f0e0925ee30e86b70b3e55ec99d49758b96173403c4971a09605dc0b68f610f42403a4b7c983181a26244b7805d0092010c03189712d4a1b2c4bd89751846118429d982292f71b2c20f853b12f525c602f806312e213ca4bdc73b0bde59724b8c99f181a26244b7897b12e231244ba49719812260c606898912de012402184c3083e4a644d3853b133225c49db9573131d31264cf8c09189226944d64c49933e01840318b31313629e42eb915b1331260e6248043009225bc60689891306269c6118974989330344c4853b12de45424d3c441083d260e4c189a6985f1adc6354983930626644b88c0d131225bc02e80490086018c6178975083e14ec8a84c2f87f610b42309144930730344c4896f185e260c4d64c2f92e2010c024896f181a262494c922112e9308e8a2913907fa3ba24c1c04300924a644ba8b312ac629e49228982983f49ac53c4c0f8c92012402183b524c125be4b78989181b130c4bd846d268a231a605c3ab2a95302636d86dd135a2cc453c4c019cde400c0b88f5897f318fcc7f4b4d8b2e29e2598c64d0dea5eb2524d2e920a125be29b852f00be018c261896f12ea143c4c1846f149229e432797ad0de213ca596c3af243925be29a852f165a14dc0248017002a010c2618b3112de06140b48e9a9663062c81f83fd20852cb60248043008a3ec47db83fd1d2129263748017002a010c022851302d226b47be863914921d2461688ab10324f4a524c18d03123dba522c39b074a107251ac31d0a264d1a507c5b92f6d133e18484ce93b3187cc2648a5804a0dda44ace451caa082c0f3487f8dba4dca439c04500921302423c6a5238520ee9608a789003096c44247a58d8a1e9212ad1f52e2e09523f0c2ef0e111f5e8798f3d08fe43f23d4c68d2f651e7614b97768f2722bc8b8470988da1b2417146fd842a0a4a36ac61f06161cb2369c0b11d151b3e0c38ec68b230ed4bdd4581a45a483c4394165863a0592146c6e9051915c623693f08a530a0491943d18a9e31221e5c3d10bbe0f2a28bc5550aa6175227fd3b9114a5212268c8252935133e308872c887718648fe43b184320c021a8c21303ad0b667d2818b1d850a3631d91dc84771b8c9ef41d38d92044415b41a7810e00a20ccc083006e00d4167417f83a646f42c983b10b1d03de2da85910ae2163a041c6b5033249a40bf80f70dbe11ac263808323e650e444e881910921c1416c9254810749a407b817f098e1b7c35a80830e02221c40a942e8107066493485990b4a165407b817f091a020c34a93cf034e0a3432392532b2214643aa41a78da6069c604419f8f5208ea0bfc19924d203dc21d825102fe4ec444b9243113a0a7c35a8fcb033d06de1da98b882ff066407b81b706a2020c369817e88770d440db808324d21b4c34a989b0a224fdc3ac831308762fb453c874b15e110ee0cc9269036e0d44041851127ee628453c4351899e066421d8617036e03dc04192690a9e1b54367869506a21b8432382510ebe12fc9d886fd113a29e442492f50b2a5f8492e856d0c4e44941a98b8c899f2f1421d81b724d2066435a991515c910ee3698bc888633afc7cf818b20510d4698c8b9f300a0874572417fa6522eac7e583af106205fc578428d8da62fb20dbc1b7051a2c640418695249603dc93481990da610c4370989b0ebe0944323932927621bf444e88a124ba21243b3862725ea149c28185950852452c33f84a323ae5f8489b8ee507fa2cba0dbc1b7178a020c34a9329233610c41a88b30836f06dc218c0830da61a548cd8b24836f1ad40cc860f24d216948f9889f104a158442f854f053e10ec31a83af23f6197c432822703f610c43ce81b68877020c34a926901ee10ec1289319033247cc44e846d0d6a) (ReplayFast.packedGroup 6 0xe1cb644d9b8cea4c226cbc46b0911360e2a985572c0135deaef8beb1ae737b48d58dd09ae3154c2b64d6b8bf2154c2f885550b9e491433e4d4b9a9637a26b4c0450202069a6afc0eb1a9b055c0d84d4b9b6e34fcae7807100ea58cc6f14d4981c606c26a1c0fb2b9e34ce03a811a9a2b1a843568d0d808a012425e4cf5865e4952678c3a52c1933be53c8bc706d22ea2667cb0522d932ce2a985552bcd32c62f886990e7532b607383e301590236021808c834f15642ab8033034d31ce104825f244d31b603f80d101392e0e2a9855906a12e061fd836a969b09849cf4b49810a4bf25a3c27d05ee09e221ec5f90be2352c21e91dd0cf110f621e85f10ef249341068fbe887b1a8434c8bff08792c063508699224e1c6a4b3c5990b2e2faa4a1cb49030a061c656443d887a1c6a0a3c043008e09f202dc05b1b26051c16d85550ab2250c0a3831300b6259c6f685f90c06154c2aa843d04ea0a2c52185ce83b31a8434c871b0e3a054c4ba4147828e07641918dac94871a842a985550d32452438d42f78aaa156410481ea83b3180c2fc82f7168e0bdc521814705ee2d3419286030bf20bdc96d81d9028e016c3578699062254741678cd716022a045798f07030a05b46424b4d92ce016c35085f90aa617c42ac869906a21c6c33c87aa969333c40c88cb0968f09dc21e89671bd92d060ae8a809487259c5214b01811a345c1368b00811b00d42ac8557011a03ec0144a438bf2180c13a843d1b55259e02d86a10be21a642ca87790e3631b217bc2f7164d07660a3830f03b2016c6c941d99b5a051c5b0829705e20c0c19183250ab2154c0ed85f90c060c7c0ec8595087a09dca8e8af30aa63c1c5f08a810d8e186c0e6985902ee323221ec5550ab208340f541d980b61a8434c871b17e5051e17b8a43087a365c02d86af0d32076467a814719ae0b320a3c14716c1166e35784a98aa6156434c96eb059507660a3805b1b061abc2a985550ab21a6401e82df026e357c0f581ef04da46948d381f1041a32cc6bb82cb1b46032c4b38b7b2422166c142414780b615542ac829f028e357c0f581ef04da469c0398cb32c2e2e0c67a8191023234520a3c05b1b060bc414f85530ab20b7c67a84a9024e01cc0a381d9199d12a614f805b1b061a842a985590d3203e466795d503b2368c03b857b1b3612a438f8bf2961749a45fa443d8d3217c4579916d08792c066868cef05be3442521c55514f128de2f895fa85ef15542ac823f03de0bdc6b8494383de35c217bca7903c22c9a0d1c43d14b5016e0d18ded17fe068c2fc85530be21554585894300b619e46368c7305f207846e08a371a85016e5858a4317de085417b815906022c0434c85f122da068c2fc867700b60e944d692809487085458082f702b2068c2fc86af0aa617c42aa869905f2606c636867705220e949408a43250d250e5858b0105ee05640d185f90d5e17c434c8b41042a2d1c17c981b18da19dc3bc8291074a250c03c4b47842a0bdc0ac830117de1a642f88b0122da0bdc0d185f90cee1de4148805b074a250c8ca4b41961617c40d185f90cf22fba585c5530aaa2d345f04b01834637b45ff8b0106420cb40d19275161635c45c08dac9617154c2aa8b471692165c5a042f783461a8434c871905ee34ca580c5f90c060cb4190827485ef15642a981a30be217e433c828f03ae49d434c873d0cee1a8438c8d591bda2c046d38235194a2f8458582f72d762b62699cc6d1bd931a66348dba98db31b42a9855517d662b46394cf399e60e541c98dc899e753546ec4cd18aa6155cadc4c699b9e15ec6b44b11962237b2632c6170d7e5a648f94bff8aaa1564adf4b119ae215ec6e24b079a663332582c2c128c12b666f68db70aba3562508c6c51ae507ce67595f11a49068e0f98a1105f20c440f982f90aa615540d19391074e4ed48e1821913fa497c56c87170d324d7ca3080ad17fd28460f982f92baa17c434c916d1422369a51bcc69160e2e12508c5531621068e0f987170be21a640d18c6514220bfc148927f1609284635085f90c021ab42aa80450086012451b8421097a276c9388a10834707cc2e58ad90e2e15542ac821903d617e42f8867d21d2068c6a48cd10aaa011451b89432bc207845088d6b19e6124c6b24cd183e60be46a485cb15b217e42f8867d08b615542ac821903d646fc8ca8a33128227dc0f0903f19a1352656c85f90be207cc33e845b0aaa156410c81eb0c061a6496d827505fe0c845824ad995b22f5a632c5530aaa352256ccc6515b135261d395f298cb07cc38b85550ab208640f585f90c06154c2f8869905fe3194193832106524b6c13b916d2b8a03841d3952b272131962aa8559043207ac2fc86030aa609d46a4828b31e12e061228d7e960b45b4a954ad983e60be4aea8b0503e60be4aea85550ab208640f585531ae235640f08ad916812c162a9855518ca2e048b88b04927f086435085530aaa1a649c8893f1b3135260f982f92baa1c5c2a985f10d325714197916d1b4e2c465858d5895b32c440e68ad883e715542a985cf04323efc2ea807524fe0c04c6883a9073a0e0432c92610ab207ac2fc85f10cfa0d4419995c503e6324e579843d97ea0c2c54041f39a9a34c46cf8d9d1a92357c6cd814301ae00fc0f98059087a201c1fe843f1966547464952f381ca)) (q (ReplayFast.packedGroup 6 0x169453c956514f50c362618b7f0d9629f453886d114ee1a5453a84bf061a2a0436d91550b3229e4a4f89a514dd0c369fb956323be29e453d830d14dd2dfe3658a7d14e21b4453b86b50d361a542ca8c7516fe2a0436d8b8109860ea42d496dd00e6053438085d50982221c1ba9157306a29ba5c0c6d10b2a31d453880830d361a5425b84bb0ada2e02640c6192aad31d63658a7d14e21b4453b86b514e611ac263934314da140425f914c98d3492c53d4b81a31e4ef25bfd3f72ac6173a2d4c5010b5229b25a6d11d07fa446241bc40b106d2a6e35086ad097a0e64af04a07829e06c23cdc14f2c65196e06780c90f36580c640865b190a281c0c28c88940f5b3c650465b819e1e6c32d96030d3e328c0648c8118e6323c4768c990af62a6c0219139140d2a6e00085530aaa00dc50b855d1919281e067879b19121e6c067865b01923204b018a0703123252503c2612dda32823cdc0c90f36330a476c40d106f15542ab96a08f372d2432d469f874e366a1b5c34106d5196e06a8d7e800336dc9ea8000811b4a9c3c3915b013d00066db85530aae59dc00040558aa615646ae96eb19b5000600081f1011a154c2ac81d700a9044e06f8b4c80ab2ffc66d4001811a352c000805502a21e8468e818519ae33f202ac00124be36f402a8d4b1b6e378c6688dc901ae37642a985572c2a338401694ff0f360d8c1f48a07193901566db8de319a2352c0d095c4800336dc6f18cd11a96196c6a58001011a36dc6f18cd119e6497c41481130286154c2ab869f005a1db402c92a70f0e1fac1b18db71bc6334492f8d4b0a4a36ec6e68523028600e435086ad07820fa464d81771ac2027cb478005000e32e402a80432272131425e8b810a311a7e6a580010a4a02346db8de319a233cc92f882902860bbc2a985572bea58040a88363153620dc64d83c10eda4a9c47640019b6e154c2ab91bf1b6e378c6688d4b0cb6378c6db8cd119e60234089925f000220a46a5814305de1a7c5bf8837194a1db402c92a7100e23b46348cdd2eae3462634ccd118d205443d08d2498d30fec66f8ccb087e0ff432e8ca919a6037c9ae4b7f9b0636da34fcde31b6e3344679808d24be20a46a581430aa6155c016869f0f36281cb008ca4940f352c0bb81aa800320a46a5814305de36dc66880390aa6155cae7836300c601d41f49603106e1db402c92a7100e10e46dd8c9b11da2a6c68d8177013e5a3c0008cb9092644e467d48ed82da599241bc02d005e00ac6a88c8290532ffc6b2471f82d61c7a32dc0c516fe580c0429672822736dc2a9856d1a9636dc6f18cd11b9e035cafc814319e6154c2ab8dc30082196c651802b02261db402c92a7100e573c1b180710782027cb47843900f633041fd80bc8cb736dc6c18de2811b36dc6f185530aae20a4046865b2c02328a38fc0f52c25196e6db8de31052023435086990e3e352c8ee8cd119e6154c2ab83630ada0f041f48c99193a326c64880410dfe149406b8bd30a0220dc66b8c83005a23b4ae5865a906f32640208c9d0d421ab425e8c850926281cb4948298aa615640f88829040a07fc0eb8d46905307c42aa85591b2207dc0f58d6e811b20a46a591dd1b6e378c6688cf3011a044c6a580cf005636dc2a9856d2d16370a089cd4b1b6e05dc0b68ce71a86348a046cd4b1b6e0234089817702da33546a18d10822736dc6f18cd1011a20a46a580cf005647746798d712d16361a046c8291a96033c01586a10d321c7c8ee8db71bc6334467985530aae044c41b8ce12b9e0d8c2b68075078236f43d094ff1a3a1dec0b6808c906f352c067802b1b6e154c37f88ed02da05ec2b68bd319a2154c2ab95cf06c601d41e085011536196c0208cf919ae337232dc5530aaa01649478807106e10fc21c865b18d216bc63a96f3266131a65ec8c4d8d825e8254dccdf0f42346a476c6ff11da352a089c8291a96033c01586a10d321c7c8ee8db71bc6334467981771ae2044c37f88ed91da2cd2089c1131b7920a66a591dd1b6e378c6688cf30aa657e454d95f51052362c089856d1b79044e1028d4b02ee033c0158db7008253fc3bd802b0eda1e1c2a985590aae573c1b180770782027c002811303ae354a414cd4b1b6e378c66895f9153657d40bb8dcd0a46033c01586a10d321c7c8ee8cf300721ab42aa85251b121bfc1028d6124be36ec02094ff0eda01643bd8787105249c42628d9f2b9e32e403180772272575c25e8c69189949c62fc860129ee136467d848d008a44e42108518a4bf35c46db4d619a9605dc6db8de319a2033c6b0925f1ae236ea92fc07f0056154c2ab94ff0ef646fc04f4a9b9a96033c01591dd1b6e378c66885530aae573c1b1856d00ea0f043d08d6100fe05b404f877b153653fc6de85251b752a6e54d82052c3132ee10c925e811b027cb47807f1976023468e4d51991a57f46484a9b840a07fc6c495fd1aa12a4654d8aa106d22a42934cd1f02d6338a930cd1f02de3682913c6c730b14846020838716693596020803f1ac947760a181411b152dfe06b960696fb3764b0d8dc296eb15545ba8b7f12ce16945be51bf87820d8a8d5c5331bd12dfe2aa8b7f16e932ce6598bd2a2e3577c5e951498cee57ba893c60f2ef93c1eb0b88be9b572c445004d9f8aa6155c1b18dcb07820fa4b478c9a9b37154c2aa8d9a9b3b) (q (ReplayFast.packedGroup 6 0x33544d14cdda2ae2fe266accd516fe0b844ce8cdd19c233e435c8035006e337c902894d059233cc67d4cdf85c2019c01b806b09ee1d7cb6f8cfb19be421a67dd8d1132d33e635c8035006e254cc6882c913de33ce17794ba99c3337401a803719c23c54088897899c3234c66e8cf3039a0a7c4ce806700d20c046704cf3a40a2322670c067006a00dc03584f70ebe3c6c83982a920d1337666e88c299bf07344a982e100ce00cc03584f70ebe5b7c4af828b1ce608c48624cdd861e251c01a8037181a25e266ac9a316fe2674480897906a606d41708033007201a40358cd531a20c3c4cb85d90c66169466e4cd592f20d4c0338069060233544a34cddae9e39a411990f499ab00dc01c82f1039a419a669c09b0222381a668c353039a4202665c6333209330e0e698d4998345a48bb8bf899730dd42ea4ca98d12493a651c6230aed31d663a83f699430c3c9614c9d8a9e4aba64dc1cd1c712076237881d285532660c88f7e992b14bc3aa4c919fa23a8c7bd42e185c246844d54c8f8c2249ca646c035006600dc70382311e3932161a9809b1c9131d61da846485c30b844d54c6b9c063c2c0b68efa9893050479a42e185c2003c006815e85c325e44ce82e100ce01ac128934d09e62646033800f025600d4019897f098e04947788e171eda05c446142e180ce01ac29184f7133a0b84624806b002612341bb84cb12e60c748c3899106d244d2624d33912fd0b86994897f133a132c36f8067001e4ca4095806500d201ac18e918723462644a178125102e3e9c7c982e12ee92e061b491d296ff26340da89a2953b1b742cf92f48f971adcac547a3863a1d723cfc6c526851d3e1a9916a8b53466448d41b58da25f52050d68f07fa4aaa003c0d1046206d43d1879f0fb21decbe1800701410e5e06f982c86bf0e5c1af44ff8cba0e4c142430d80de01ccaf180a6854b530c041964c8547312454e4239847229d41518a81061a29f41528a7f0da229c453b875f260a16a453642a58106298427f88a90ec60a9227fc2a315020c3453e86db28b90c36186874f14f50c3653886cb14fe0c3453984ff14de0a8c54092772a2a29e23a7c6cb14fe0a8c54086cd14ee29c4ae693b0861b08e453a830d098a29c2186c2a315021b9427f8a6f0d6a0c3453d985f115622a442487630f9629f4b6f870114ee167c53c864f0e9d1f2e36586cd14fe29c49d88a76861b0a8c54086e509fe29bc324830d14fa1b2c36687cb14fe29c453b8a7908d64ec48ed8a0e861b08e437d848d16fe29fc18684bf22952dfe15191e715011d3e1518a810dca1a543688a7f14e2125444e88ab22ca1f4a27fc6b509fe29f436586cd14fe1d3c53844ff89fe0a8c540808314c21ad436d8bf91156212417887048f970a8c54086cb0d9a29fc5388a7724d645849d844ff85462a0431f84ff14fa1b2c3668a7f14e229dc90193b089ff08e43af8a70854708e453a84ff14f629c41518a6f085e3f2c92188390f964c9c53e47cb8d6a1b2c3668a7f0e9f538c53b42a394e208e453a82a314fa1b2c53f932914e61a5e9b284c5102e50aa151c23914e213fc53d86b50d2a1d7c1518a770da229fc3088c6b0fa629e444e88190d2e503cc89945914e51a5e3298515092a29ca151c23914e21d7c27f8a7b14ea11b4be982a314d913fe34a89930106298411c8a750d6a29c427f8a7f0a0e1a5c53e86cd14ee185c1888a4f039a0c1c58f97a120ea29b4537955324a51b5e37598528d2f0bc49c544ff81062984365830d308229f419098668473020c5308239150213fc53f86cb0da229c453e8a770f96293c53d81cd2dee2c7c53644ff8d2a08e4540931914de020c5308a711f9620cc45082a5a2e6293a11cc6b50d2e29f436586cd14fe29c453b823929c629ba11cc69714fa1b2c53f86d714f61b3453b8a710106298435a869b0d2a08e4abe91f314e6227c27094750a1e2154c77874f096d08e6536835309fe08e499d85950b2e227453c880d293e29cc372846b1b2e0a94a1c46d78d2e29f43668a770d9629fc30b8a710106298435a8b7f0dae29ba5bfc6b5010629843658a7f14e21b3453b8b7f14e6293c183945514da45cc929889f0b2a13425bfc8c7118613845bf8a6f0a1e56a25bfc6170daf1b5cbd046978d2e29c236bc307149d1a5e34b8a770da251e453f46978df6020c530855b0dae1f2c53d8a4f0d2e186c324864b0c8a29bc52e8a79043a60ccbc588448f971694527949b104a223cb7846978da229dc527861b010629840e686250a9e29c434b867d0cf243a4c5e845b0b2a554c5378a6d302a02b4965863f07560d4c4228e3b20b608a491246978da229dc1868a4f0c36020c53081cd0c4a1d041818a710d321a5c13f97410516630452e8a6d043a356ca42430d861a1b2c53e86d114ee29c43af8a750a0a0a8e236854f0106298435a85a915022dfc53986df054620bc41e84fb0a5606140c487ca96ff11b49948a6f1f96523441745a988da1b6cb6f89a5151a29ec5378887312a494a186c6cb14fa29c43688a770a0229b418693cf244629cc419850f0a2222bc5378bf915010c3653886d114ee140453683530e6a1b2c53e869b0d2a2dfc18685a918ea561425b45a994e229dc53683530b32169453c8a7b0c8a6054895430d96fe1cd43658a7d14e21b4453b86b509860c3429d85a90b32) (ReplayFast.packedGroup 6 0x236e464829f1b3d234e464829f0216019c01a80691b363d0a464c10b0d9645b439f862d0436141245ecd911b1122e60858033006e22d68598e51046a4182085c30f0215219e170801100d2079cbb943f7806a00cc71643c38d8e522a085c00f001a0f0c46183f7064a057c4a38067001e049c00682e100ca02ec10d8729006a00cc01b8b7f130e24040d281cd1be6042c0c88fc887ef0d3c37786cb043606d43928067001e0044034806b20c651ac8c387570ba617e438c829d238213ba1e1c21b036a019c01b806b09ee0f0c46e88eb11b6234c45e88b50996073484343c38436019c03584f70e5200d401b8b7f130e25e44ce8947263e24021dfc4cb1eb50d3e48889aa849763f4a0b421b8e4a2444170800d0026092c36596a507ee153c1e1862531c622e4464805b128227146a5861911ce325c4eb83bf0c860d3c214886704360874ad68dcc869f56641a748e787ee092cb5289111192271430c83c311ea22e403380650b2a637404d891c869f244451982e1128201940068013007201ac05f89d706f2235c1a792230de620c4506885511c3078414648d7969a3b3a1a7c52f24461c644188595069d232612583c30c4a638c36586ef20c65b9c32385310a5e19f4193871c9173092c1e1862531c62444170893113ee1bbcb73864731364c6446485310cee277c4e589e90b2a1ba4321976e87870fdc12596a5036a2444032801300d201ac1e189f7136e27bc37793191192272c23089e906f2174c21685971dbe44bc1b489de87870fdc12596a512220b840328069117225044e28a3b11ea246c1498281078522e61fb824b2d4a1b2c0da82e100d201ac37793191192174c38c84c311ae22e4982892891af4c144d848b984961bbc46486431171232698c82e10022004c035864d1b0d22e6236824b0dde0fdcb5286cb036a01a403585d30e323b7c2619305138226e4b4b89bc87ef092cb5281b512220b84033806500d201ac943893713c626ec377931913a20fdc50d842d18690fde0da891100d2019c032806b250e092c377931913a2278c17089370d965b9c312989b304614c44fd959903720da450b424b849606d44c6424b836a0b840338065006a01a4035824b127a22e41fb85d9119224a428098b51262247c14988f90222323479548c985c20fdc49d89310b4a183c01a80392e9263741a981711e9d0fde170891112821ae44ab89292ad224c2125c911049629041fb8957138627cc2d4c6c52ad10fde12588eb17d627cc034806b036a17641708065006e00e4149891705020f0c4e18501218e42dc2ae905e878700cc01c8c84849725e4488824b11ea0f0cc68895712d216a44e243c3922223d40da8035006600e4034806b0bb228ec2d283c31a963d3c734903f02fa0c3c87a43c3922200d4aa08501207e3d7a125c1b505c2019401a803300d201ac12598b531a2176414983c319420d4c2d2890511920a041878f2d1c9e05f485843c380ca092c170806931a20a4c03581b50bb262d41e182e100ca0034008803900d24ca428880bf27ee07a44c890a32172091c76843c388da0f0c47388c92706235a1e1c06b00ce13cc1e184c7140626e4487860f0b4a640a1e1c06900d606d42ec8039224636f44c8424b8d7206d41fb956906a618641e082e100ca00d4019800d002200e4034806b0bb225349948511017e11849fb81e913224b2c7a78e691da2447c85188451a2223841e1824b2d3926462d2859914512536034806b0bb20d4c0338035007213cc4a685a51a2237fc501494d86a6329a1fbce03132201a403581b50bb20b840328035001a1bdc9948511017e1d541fb89c1129a26c42d280b11d050fde2fe85ef006600e428083f6932301ac03384f3001e00340b389909c07255c4b64dff898e3d326e6c9110cf2191c48d4dc38c4a191c33c4dbd85c20044009806b2aba36de32686f51b0f4fdc28883772b6d352e48889c506a627da650c9ef06a627024abc501253925364a689b6922324046c18dbd1942255c4af8d87122207346db495f92be0a0447e49579942251c4808d831b7a361c650891100ca0b840348293006e38c2488c06505c201a414981b5006a00cc01b8a1b1222255c14090611e5e39446a582ab216642ac19788dd02ee408a6a5c035006608d41568dfe994332846de8d831a960c5c4cb8901309e2dfa650cd87194226726decd871202352cc688db7128e07345bf4db7918600cc01b8e3f006a3c7c007800d02e2059c7ed4d9f80ce01a46cdcd91060236226cbc035006600dc78f82351c19364601a80371b170a9c1548f1e9b1300d401b906d055a3ce2478c901053e23c26c3cd4b1345360e17089229aff00dc01c979c9ae30444bb84d618dce4862446c88d2559283e3228a0e9abb1adc36189609ab7188c01b80393161354e14b8c9c9aa31b0430e936b244533568b0953085c30b8466a8d4ba88e25e24adc63306324bb2470c8e10222256a4a6c8c9022225326a1c6cd1a3133564bc8cd505c22dfc4d1854f0d8a32844808947039a1b9c14b88c3060a044415b956f0f81347621991209a3724640da89109a3300dc01c862b0aed34464af811111cd33f6319866099f7183c3304cf98c4a638a679d1570f8133863109262994300d401b8ca099bf05b40b58e0c99ab25e466f8cd528f20b8266fccd513e6511c1704cd59202)))) (q (q (ReplayFast.packedGroup 6 0x217c3fe842d188d0f1e1d5863507fd0efe219931d248620e4c44434fa0e2554c87a42e1852e0bc41e142af9e8605dc7304243827e035c29281792b8503fe0b680ff2c1d086e219842d174107a636585950b2e1c640dac6f114f10666864974d1ced042e2458687090501ae00380792506085c38d4069800e03b48c892830e35019631185c32da100e60b89636806f442c73183c5221100d6360936b2e5500cea14932d2ea90046041832705920b3410781c103ad003e313864508a216ec33b400da9725d3419c4007922226ac003800f052a0664041981b065a0c8403482e10022079c00680390ab600cc01b806b230e1754491899d120229e42cc81e11c8e415c1189090801f003c1a791f30071003e006899d0dc20b8449189111356003c17780690022079c1a780390d7e185c2a7889f113a209442a884910fa5c0c53c97730b2a157c383847b12f1003e003800d069e00e435f861712220b8401a8033006e0b240cc83030d4a26ac491899d1202230cc8a872d132e227c4c9885506460c94b818a791b7a261c0d28c52801b01a41708011000e079c1a780390d7e185c0418911006a00dc4d589230dde0be438d82c90b2a0c0c0068997252e29e48ce92c0801b240446182e1124624444d580390ab60194007800d00d201ac32c82810526174c8c38dbd064a261c0af81a507ed00e6003808305c201940198011006e00e40348923131a109468c85750c46079c4b689010526265c140810b133a16dc4618a7901360784720410b85c2248c01c8007131a240401b84250c46265c1408637010615d42ca834f017f1adc8fd40678a260dda009c7ad113e1cc2003cd8300d2019c0038301001a019417083bf017e251c4b993d11339001e009847d000e268c1df89470d8625cc99189868027133c033800f024e11f41df81b50436090c1df806b00260de40f4810b05c201a44968929127224cc6a18369024a24dc2e98fb284870efc035801306f229e4006806505c20efc05f80070486275450580b106d20494747424383c21bac31b8947052e0efc361897312f225fc120c46b2c8d07a60f483bf12e507a6032806b02160efc1e0846105c200cc01b806903d224ec2168293181223e20f4c1e90c42087412183ab099e251c0858007048210b451c9173113e5e349fb8a288483019408582e100d20a4c03583bf0782118400680bf128e00cc157824104620f1c6fa42af8c420874032810b05c201a41498643075601ac1df83c108c2251c0038035006e3ca482e8d79055e0ab48ae975d10de227c332872d1471090e20080b1048507a60858007122607a448c4401899e251c0858007085a10ac51c891314261b0c183851128aa280a1e3c2e1006a00cc00880371c0a38f472582ab048e2252121c06502160b8403482930c860eac03583bf0782118400680bf128e001c01a8033006e00e47668df51d5e39fc75c8403078e08c415682af0ff2226448c42418216019403583bf0782118400682e1017e00dc0588eae83d3184c4a386c30e5610b4309864307560194035810b077e0f0423084cf001a0b8405f801100d2227c44b87fd10be199432f85950486100465b836730725f8412081e91d69090e216861305c200440348243048e60e40f38d668ae718241f944cf9222251c0858a3b077e275c267889f13ee217c0038a470c22019c0328035006e01a4035857310ce29043d789c51a864a1c47a903f08da4f6c2ae8f1e8f5f244417087af1281219e48882e1128216542d28a251afe27143d7c7af246515ce0038911148e1b0c17089410c6e219c8fd44cf9222042c51d8007148e251c36184cf11e90efe488810b077e28ec4a388670ae6285448d80071222291c30882e1128218dc8b988a3113e289442f86650cc210cc2ca8d7f1389219e48882e112821ebe140891a8ae7001c48883bf148e0b844a0894700ce0194019803900d201ac2b989c508820ed41f9891b0c560c1c10e91730f5e4a1a2b9c10b077e24441708065006601a4149891b304e23d223ec10b132d0efe0858997069e251c30886c3265225fc14b86ed08de5ec21a7c0071345086e377931900d6004c0da837900ce003c28884e12b4106d61708011002601ac6db410b8216001c188410b8216251c00381b5257a23c20dac90100721ccc4c6803721dd042e01b800705c2019c007801100d2042c4b08917147e0c1c6ae81e706020a5c0da8a21039a049c7c341b585c224f401a80370072188c6ad857313e628b42ca86eb03c2614c84d847d1e45042e033806902160c0447e800712ca019c032806900d6266403482e10022079c033800f21a6427c16f81271f49042e0348067060222f4034806706020bc48694007821600d401b80072586019408580072b1e0b8403482931192247c47e895f1171001e464821b00ce00d403588d3000e25544b084f7077e254a003c8d3000e365c1a781b50e5200d4034806b31a2176448b8d1b10ce26447b248d391a6086cc1d48d3800e232410d806700ca00cc034806b12aa258427b8953099639cc0be95c8800f23240858035006e001c1648946800f042c01c90f70066398401b9079043606d41708065002201a403588d331a255042ec81e70526119c883909f216643ec1e2800691a7019c03483009193042c033803700d20a7c46488d311b641e4155830121a5) (ReplayFast.packedGroup 6 0x4e53c84dd0606268447f80130bce087449091a113521b8c27640138c3e00ac017801289bb0c0c187894512ee00c4017802d08da1b2424488130f920a5c15b44998de6138496c44878dde1c721efc621294d0f3e362953485cb21e490792fa83b318e4aa44051824a1dac8c9404f81ca0a4a025ca79079e268448585630096013c4d48a7900620004393955b23421bbc4c586cd0e321c6c26184e909c20be4a0d837d00a225f401681d9139224bc1b481e11e4907663748551006200b4360846b090e20243ba81d9052e253a0ecc02d06d23d52027c98b1352171c366859514f200c4000955b2342013c0ec892b13921b04519880f10aa4b020ecc59512d225f2028c0fd2e71013e377955b0e4e138428897fd259a6392026c56b2031012e53c85631216013c172804b0dc622c431c804d135e01444e9924f11521d8c1ab89c880a31b342e198552dca27bc27581d8809b00ac017861d2432274c2e186230ef2241c4958317043a1d2445687ad047a0c2c466404b921629e42b182e500960f7c4ca8a790dc6493c455880d0d8228ca025c90b14f2158c02782e507be1b8c02584c309c227b492788ab103250ac4ee404b87be1b8c4f6924f115a22a442f876310ea1844291804b009a0144017803109321654c49843910064a8c26e91250ad6421a24cc71305f22544361856487bf170c3bf42e593c218e43609193147222aa027c563009e24544f042b588da4e847e5404f94f2242c4b583690c721b8c97d88ad10aa15f42ca88ab10321ff42c182b50d9a158c015802d1336013c1e382e5136a22cc31593a5298a45fc7368f5507be254c898865d217e27ec49742e5903211ac17297c6809f148c028804f09310b96172849a893316cc4028827024a0134028849b093211ac26e499b862e27524b5c2b52a2a277215ac4e10de651dc96c86cd0e3a0bbc15a926b19aa1b043618950856b00bc016895d0d860a5c15a917d0f8124563608a3326063f2a485ca7913e20f3c51e86c11466203444e94691229158e53c83cf0ac62682481c6e903c25c82468c7170679159646886d51215158e017803118c90f3e4cd856312d60f3c4a298a313150f3e4bb83ad005600c43648a33101e1fcc1e7862111fd158eb5285630c32186c4814563805600bc4b5856312c2242a2b1c96b0ac60c0c1878a3b005e00c48c687e50aca251251dc02b005e2584468456392d6563c015802f0062529c4b087f113da1f942b1496bad4a25aa2b1c02f0062165c2b14565805e00c43638564947311b440697a2946711b4bd14a2fa86649bc96a41d985fe1c4a009c0130479001e00381d8945b001c722493f800e24fa4bac00712e9066e003819a8d03001c3404a29800e48c2512c007233d2886003970e9437001c5174a17800e4aa250ac0072c85284e0039190941b001cad24a0b800e564a501c00725c927ee0039352812f001c04b49f7800e40c24f9c00716512206003888093df001c94049e9800e46ca4f1c007235d00a6003802880f3001c03c49df8c82265a4ebce4d21820f1485b49d583c2272a4e8ce61046241e24e5c28d241e61fa496c23f265e24b24e2c1ed2836083438949c389c2150a43dc54f0d8e0a5c43d49c18d5a1a8c354869b2b8126f600383a524f526ee9888197031e3e0a4c4c523131103de32280f6937318f48f149b78c365c524a6c637129926c618a9480899f055c26740ff819e03fa046c0cf011926ae0208d9c908f1ac442349a38c325efa4cec5e1172526661288bb0932f1b9461649918d865fc24c6c6c731ad261e360933092831bb44a0497f8c36489a49ec64912790f1e21683c692f305240d84973829258ca4b6c6c52dc525a631d93aa92cb1864c6e49618c3255524afc6b71879246e35c891a913303d444c436b87060daa1cbc25f072d255e37b8e8a8597020c16542d181060b42166c0830599255601e8fc492a705440a98712929b1854ab047bb8dc61eea4a3c6273181176e36085da928311bc9bf493d876a5f2a2f1c6270bc524ee31892ba92731bac93c493781065c4a49ad5cf236924ce37c94aa92631b1c6dc492d863648e2494c6c9295d248e35e954e923f1af4a46491d8db65c2a48dc6db2e1924660419570922f184cbca4913800e0ea410b92a49223083c19a490f96b20c1453b4905a09e444c0c78ee8920311bc24d94830ffa206a268c4d1115923f636494bc91f33f04772818b209523d67e081911dc923c60c38e9091d706147e048e7b0c624d4a9c48dd80ba005405348db8bde17d421048d38286050438248c99dd247dc7e248c3a446556496548bda4a6110c1da86490aae15540009675069a1084a8e97ea9173001c92992c5042e110c32483b525921074b5680df073a46bc34c86ad0d42145c27392cd0975228e20d84170c1522660b98db4859f020c1674895894e509a0a5c14b10cf049c09684b52a3d095e8eb841b2d51003e3138a0f252e15540e490592b32003c12b91bb2b5916f62de8fce8f5f08cc0ba8c6c8ee3001c8ca46678812030405e846508be023c32596b08aeb001cb3044cfa47e13d21acc34107060d62266c38b0062035c0a0876c891700ac06387608907033c06b8e6e88fb010426684c5221911ee038806f0bad11462be877107fd109631a842f0b3e2a74ab58666880300b40158dfa854b054c15243f78c6a)) (q (ReplayFast.packedGroup 6 0x2e420dac615039a224c2be81b48f871b2c2bfc5050e7d0ba614b8adf10b629e440288ad104a24ec2be8631129222ac3e787c310aa1edc5c886eb2f5222f45d2857f05d21654177930a974b465c53683030aa60a7c365872517165e6408881d31252072c17782df23d61c74a938ef492932014454921b0de62e342378b789277004c5ca485b8026245442d8b94922b1bc436586290b6e4f9a42dcb910de2201445587cf115a1edc41291570d962524a4d83030b2a45b498585ef05de163c0ef885b117a0ba637382e8917b2e6c8d08b12900b0a7c0098adf100a245449d864f117a2e6c5ca8b912652153c3638b8d08de2e4c376881d0eee130c41281e9293524ee48a8adf00262e6c5ca8a7923422c4c140821d148e24ec5c84a478a0a4eda4e5c1c10aed252630d937a917b1bc445e49158dce004c8f7891517f920165c7880515bd22f62db98d2900b2e2491e8b9b23422c4c0098b95085e1ee6a3387b90ffe50a23ddc82f24451ec6010802704491e4e01280270539059eb27965302cd0ade79382df1de9093eb1c80152cd9043e03b807309dd004ec6880130b86563c0878b59049e29dc0888ae90b9a201453c8a4706061b2c3928793179a069415b8be123421bbc83181ed09220c9469597991e091e4e9af8b91013605740c142b7ae4648b2087c0130b2a093c4028a79148e33e4c6886cb056e2b6c530810f16c21dfc371846d301a1e4c2828b51106613e4c2e92c50bd62c345bf8c188eff4d7cc888b4e821f563cc688a61002616544028a7919f21b2c8d086ef2dce418c3238b0d06420c8c960871d0b06215c261852f08521d9c0878b56856f093c36280130b8616544028a790aa2291cc6886eb052e0adc236980d0eea1b5c422949b25962d0c56a985d15bd0ade0098595049e201453c82970dd61b142a8846d0eea1b5c422949b15aa46845794013849e563c4028a790aa20c0cc688c0900262d2c5798b61150222f423686eb0d9204445f08775039a1f0415b4013849e563c4028a790aa2291cc6886e30c72004c3bf87b106062b6c530876508da2d3cc06925316a11dfe3718cf90f762d64236980d16a2494c3bf85048f7718e437185510f630a5c2b891ec8027093c52398d1039647ac009891516b1004e127958f100a29e437186250ef2154452386fb002663443d8930b0de61eec14b85711a5d1eee362865912922c3456d8b55043a266c2d88b5124a62d3a3d8c30305de0cb433c86490f6260445a847b1852e07343848a4e8923078458e424f900a29e45238cf90c4a1b2c12785c326c21de424886e315c62c5c10e81e10f62325c4298b9d13962eba3d8c50507ba472c13f8ba48923093c2e18c091779093e2488c09177a124431287792b1e201453c8a470606634431c8a7116a62b8c5d98b170c3608740f0824f1716494c5ce83af0f75093e10e81cd2e0e45bc1d587a7173a1ec43249053049d30b61d684f908de2b945e08b5514e65c1c58c4c09ab1e370c191906297270a5c5a74b7989f20eb427d815d14d92d2e14b8b6089231244c6889c5852e2d4a248c5952b1e201453c8a47060663443658b4b16f2124438e82ef138a5124586893116392716a248ad489232d2c4028b79138a29e452398d10de612425bfc1e116191246aa9859516a62b8c5d98b17175e1b1c0e682ed03c21b5c248905496f363442ca880514f246845de8b5315c62ecc31c8d8f29352d3613584090c152d2e5a591a10e16563c4028a79148e0c0cc6886cb177a2d4c5718bb30dc618e430d81cd23fe224a5a5d58f0e1616544028a79060663443658b5315c62ecc58b92c10c360734421889296872b845a8949b1745291e18c8a4692ff16544bf4b2982221b2414b855108da1c24b8f877505de0b6c42888090afe4d3c2424a478626418cac7830331a22bcc5b08a81177a044414b86c9117a2f848cc897f039a2e6c2ca82b724a61f04a2b8bac917b1b24088958f060601942e1936103960d3415b87c710225fd245cc8b9117a601a155d06f219e0aac79d4a418532075a51fc571105d28360d781ad141a25d427485410d0128360d781ad141a25d422c95a6947b116c22c87710e2619d419d4a3b84022cd251cc027004611e22bec5972935123e36f91e11092524c2be848f0e010bd60eb82f5316d28ce5b883ad15ba29ac670815d2f121fb24f8c5053081260e35d898293db1ae43f288490ac21c0c0e582ef059527860f3820b041a1c6a4eec353268252124eac3050222026c0c149d380ea504a4e4cfbb078a386a4dac21304320b3a46dc8db0cf926bea708b790d9230c24d4c6390c662d0a4d0c3a3068e0d824cacb6113170c5c58649778c4a191c33b496b85960a640f349538056034492b495181ba588a4a7c61310be5db443248d381a659e2382c0d70e0a1c0446994048f03599c1e28780928b154c36686b2925f4f8c3c9492b91864fa498244ff840613fa48ac6e70f2620cc23684f90bca17a43a498f91151242e37885b7120f1b3438d48ff96b62bb4a4d8bda919b46148b648b396b60c1453d48b19cca08d483e4805ab1e18944024875861e2d6a402c6f10b724164196930a9007189c5a5988d18411dae2f787548bcf132cbe645838c4a19f22b2c3a708cd158e35c87bd0e0d13b629397dd0cbd13761409746805f00ac0178031005a3c746fe83e91e31) (q (ReplayFast.packedGroup 6 0x46849948a5d186e29ba487c047041a01e2425c7e101fe0c3c53047e181fe1f841978163034a5fe2409cf6302d6413a3f0c6cb0de61c74261846d26891dfea618b050e390ace23681110d920acc3e0924309f217a437387088aff044407f830303030694a44815d030220d2244c5510afd0d7e08886c90d964c2c38c82ef09866184494403389120d7c0098aed15ce1dfc57991a126522b54570842f181200ca3bfc29700262bb436486330dce598a244ca4f09122ba41af86f301fe0c0c365935f10a613842ca871d05de2b7c14b92cb109624a2244c35f01fe293c08886c9060611b43bf834d0912202440987c90d920a5c0e981cb2e7a29e42a886eb0ee91dfe23680ff149e18a41af86c906061b2c8bf85770b6e072c53c8551052e1baca0e81d28aff1bac3f0435d8f265c9c1ae89ca86bf03fc1878ada869f0d7cc0e836485eb1bc498540ff925e058c17a919700261dfc07f834f17c22f6c8d08b1d075a29dc487809b02ba344c4a6434f8efe0d3c2bf892f02c60bd4009891114e10d3e3bf857f039a2c7c49740ff8efe24bc1d6857f02c60bd4365916d0c1a465c995801301fe153c36381cd122229ec3198a7108da0d4ca4289dd12c221142619225150a07a411690772aa20d3a488cab523322eda07fc92f01fe465c0098bdb12222eca55ac305039a465c55a91072aa641e255ac6cb22da17bc8cb932b0b2a07a42cb94c314f22ad437891bd0b1d1dfe3bf892f0dce004c576863301fe4dc4571477fa32e2ba449786cb15e61bbc4958ae28aff0bd456d82f500262d6c497857f075a0bd4365919716ae2d645a9846d0d8a0d4c530877f19c207a43f884c32f9d24be365932b14da0bd4365932b169e1c943658013232e45b42f882f5125e2d8c542816326562cbc56f4b63af32518409086f117852cbe1828ab517f604440ae8efa956b0c140e68f151fb256cc0b594b9202d2a160ee955305fa1c4a497c163098624bc55a8b2f09c21b2c995801302ba2a14545846f0dca18cc0284ab585ea03fc365932b156a1b2c8b685ef26562d8c39f492f8d9645b42f7932b0e7e24bc5978b638a5e4d545cd492f85ea03fc365932b18620ba4497846d16c530c63a282f501fe1b2c39f932b002614f4270852f09d604846188fd51fda05e477f4c478d8a460c7f34c31951e2a2c5428633132d2dde0e081da8aff1b2c99585230afd2cbe17a80ff0d964cac55ac2e9169d2a4e31b86350c622cba543c17d02f63c42458cf4921da39940be88b0888f112c2238078932b294452d8a5514a6244631986e726e122c67a490ed20fa22c464245d3aa1a4512215c43308562a521e1cab5150e10b454943518d8a158217ac2f90d9645b42f891970e7e004c39283c312220b3417a94650e260d4410985d3004634ca488c6a505320d4498542f58786589c152815300461bcc0eb82f500ee22ce29e84ee87870be4a9f82c9054a514a07fc6cb22da17c4392891101fe0be4a9f82c9054a1c7218bc31714b908ae72f8f3f02ee40b20a3c3c3109645aa07fc14704fe244418986cb265600348b685ef2e0a465c39f8013174a22cc83c8da51cc2616c7a180ff15d208ac5a1902f02ee265455e8ac115122a7c14b86c90dce18cc4a7846d0eed03fe189985b1e8641e40068e6101fe07344ca902f168714cc882499582ee0c6453540ff8626616c7a1800d1cc236942918995066640bc0bb813b149a296c5298a5101fe1b9c36382972c41265694f831915b922ce365932b232e0c4c009800d122222cc6298ae916ee0c1455e48b3a32e22cc4878ae891671b2c9958ba50e7e0c4c488800d191a22cc29e84e10a5e0cdcb38915491670c4c365932b001a24445d28013232e051c6468c65028e1b2c009873f2656465c8b685ef0bea1834189800d12222e945a1871d05fe0bbc13f9705129218cc62388ad24d629e42df97ad13f62654459893a968709fc37986f10e1a4c2419b8a79074e0e7429986311862107433088710fca47845a193e1085a2e32632d08d1cf61c4c38c823506661bc48288c6514f13236365873f232e4cac0f497df298614f4297908b1cd6420c11a8e6b207a3d44841817b190b0ab4526455d846a15745744c6d83d609f2632cae915da293c2cb817b220d314e53d8aed16b6326c5ca4c47904a217c33088fe986339bc84290fb21b608d41538ada98330c5c58e48b3839a526c83c87e5116621c467e498d80e201dc14941478d960c4c39f833506720bfc0a395b10a7e06c24a4cbef16c22f845798b4b150207a44c6414782c60c4c19a82ff05fa0ce4365916d0bde5c142fb85f10e7e004c39298e5183230c429e8533035e3fc442d814704ea1dc49e4894903d6009c01181c508f21acc3868bfd187b22cc5764c31862630c210dc21b28862f4210dc21b171e10bc5c44c1986261b2c8b685ef2e0a306418c8af298331b2c8b685f10e4a0c4c19a82ff31ca0ce4488932b001a17bcb82873f183230c60d880dd12b2216a60cc53303263e5c7c482311c3130260ae8a4e97fb3f8c801865d20292e96365932b0afd24461899197174a077417e8910974b465c18982f9066a0cdc10781d700460704a8982cc92931bccbff8718828f17dc2f7814692770c5c56a48bd97ae0c5c58d485b862a201618c8b268f872b7c00986cb0f860c0c5ca91e9115a455c41281b5148e) (ReplayFast.packedGroup 6 0x51c5b08a61169e2d545ad86330dce5a942358b57098a2a34904880910725ebc2954147802603fc181830f00660bbc17e855b03ba1b142a78b05028e29ec5f78bc528621b9c23582e2828f1b140a38a8114e607a6319846b125d051e2a78c0d15e62b9414b86e50e11041e1a9810703d22bcc5728aed15b611ac3728297028d07a604d91990eca2d545ad846b03d20a76921931a83d30d4c42287a70fda4b2c1e5899d0cba5c920a3c6c50a9e1e943ba84c3108a07a4965410794c2293c14b8146806f03fc1908033061e0c0c365873b276e17bc3069705006e11a4351810714e22a045308a73149e29dc36481cd052e1b942a787751125041e07f86cb0e760bf418793b703ba18b4582810717162d3c5c88adf0222073478e410789da4edc365873b0c5a00dca6586a308d203fc19085ef2e0a0bf418781dd0c1a2c14196803306060ba414e8bb3020e2b8a14ed36715d2306414e8b5885d32ef45798b6119a22f8214eccd3043e2562083c54f138a2d4c5d7937b0d8e1b943ba403781fe0c84365873b0bde0c3c9db862d0be22c1419782ff00661c9408397df0e1e1c5c359858f01560a74277839b074a16343a38f47006e0ba214ec0ff0d961cec316830f0e4a17c4083870f0d66163c055879305fa4edc0ee8b052fbe535c38b83210bde5c142fb832f065a0bfc17780330606004c27483770e1a09d43a38f4714ba2584359858f01565f7c37d87c3053a00644f985b1145a1dfa2d8c0ab0b611f0e27486b30b1e02acbef86fb002e594c3bf8a2d0b63275c4ca821d05022a8c5b68acd11d216c455e477f81de14d450a8a81125a29ba3a3c0ff0d961cec316830f0e4a17c4083870f0d66163c0558747129229b22c7c01f0efd0dde2f7858f0b1a07144f4837713c202dc4ac47478e4a1b2c39d85f1020e1c3c35980ff064217bc31685f7276e0cb417e82ef061e0c0c009870d04ea258407f83210d961cec2f797051212212a386c1c503d5041e08384ed81fe0c848884107802603fc365873b276e1d1c392830f0c5a13b40838c77015a1f0a083c01301fe0c3c01982fd05fe0c84196832f0d961cec2f797050e8e1c3439285f1276e1acc3c9899f0b7e5eb43b8885b0be21acc2fb85ef12b209d40f280b7053a147c08387f0933f1c342f7854d074e4e44bd68575088e03841bb8959277d1d1e36587190de21d1c4cf4961969e29e45ca8b931722258456f499f8d961c6437880ff276e2c14177830f0606004cc098b5315c6259653c89c517662edc4b0c5971261252607f93b705de0c3c1818a7114c2293c53b829706a6051a3e1c0ff160a1f0cc098a708f8703fc19782ff133d1d1e07f832f276e1b2c39d862d06c60c842fb85ef065a0bf401381eb04ea0d941cf854d2e0a0bbc187801312921d1c3e1494d82463df40c2818b1d35252e708879306f51f0e07f830f0f862d3a3a3c0ff061e00cc0098a7912961b9c3a3494b80262fbc5f0859712951d1e4d487471152486c616494b81fe0c3c181801316c22bcc5f08b27046e2fba49dc525200513b638684ec9223297453d8a4f046e29da425c93b15e50ba607f830f05d2298a41fc0df00f10ade15b8f388fe3404c8898189209d15fe0ae8a7489db0d34aa680011b8d00ce2bf83c100661b2c27687f1177a5c144ab85050bde1cea3f8c7f10afe00cc571809b0c42004c5db884b17620694219852d107e1fccbd5484b8fe215fc0198ae301360c640ae84ed0afe0f0437980ff0d961c94270871d05fe0cbc0b18e231fa2345c10f98e51d32062c7b544ed8fe215fc01986f301fe004c365832306420c9438e84e109da0f045718bb1176e2ef421981a523424ca458b845d05024082276c6f30d9603fc190871d09c2130c98585950afe00cc009884b0c422ec42768bb690972bdc57a861309db18cc21984ec8fe300cc538457f806615fc53847c381fe0c3c5c987c28aff15fc0198b8a8f930ed43278420838f071c112877f803a0a722bfd6a50066004c5d88bb70afe2ef48d09329162e2e7421783af02ba50a499684fc8aff00cc07f96a51762058c0d2831902ba3f5c1928ff8879f03fc1878b52806703fc187877f0afe00cc5a742b3907214aa019c57f01fe004c43a801301fe00cc3bf82b30afe1bcc36587c922f2212c48883530d8a10cc4a5809b07961fc43f2978f079e1654a4f8a78929703fc187857f14c124461a9852308ba347443a484b8afe03fc1878b588aff0acc291877f006615fc53687e1148e29da3f0c1cd163d15fe2bf82b28f930acc291877f148d0ace3bf80ff061e0acc5ab8a4730550ace3bf80330de603fc187830300261b2c392885309c2165438e8321065a255c1598a6112962d6c5b08b4f08da1b9c1d6809b12ca2d64314856f122a0d744a2877114f24fe42a897c10aee25340de8b0d04e602dc5a8869386326032159c2970de61b2c270871d05de03fc18188530b2a00cc498877f0642255c34982b309132f84244891514f10ace07f83030de61b2c270871d05de00cc3bf88530b2a0c844ab82b30d271b2407f830f06061b2c3928a8108da0a5c373893114ee18a42b7891506ba29e44a2855127f21a4c2bb87c930411dfe07f86cb2d4a1f84425830f16ae0444379877f1461212e3f096a514e91f8600987e114f6212c36487e108da24445408633125f0a5c37390d49223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101434e935f14da628c53b981914e116c611b801314fd163e5078a788b1b466c52e8c3514e115f611b98d114fd08de11b8a810dce101414a85db14e108de11b8a6f0d4a466c52e857d149d08de9948a73024a0a6c09782370e52141c7e04485aee629e211bc6a5046e4c645374237890a08dc18e8a5c846f0a64352858d18d20a642c693f70d4a1d542f7865914f2078411f829903de0fec202829b052a1a7411b8a73108e51dc53e84ed215108de0f08369046d163611f851114e602c4376812512020d9c1b496e914f112162428a5d080a0a642c6864d14f207bca1a458d8d4a1d5a2bec61f043a0ebc321857d10ca20c444f93070d0e51a22bec68d0d0a56322b7c1e112bd15ae9f58a7089db173c1ce91c72b6912261cf8466890b1a949c944058d4a0c5418c8a5d23362a021e7c46f2702496a1e5c0e50df90f26289965886ef28f422c845b11021dc4147833a86bf13846a7435d8c26217c3f983c9313a197a17ac15501d615d2171c083303d0956a259234847b10cc1d6866510de486cc4b915c846f02c432191f504aa1f442f5840483db010c5164117826e03cc1548116837f06fc0ea413f827e050c0a28f0883d318042fc842083a703b433a83a708c1071e2b591bc822b124c0798114833f055c27741818d76179a0a3c2f117d5042e0c38c9881ff01ccb9a4037804600741124033838e182a009c03702161bbc9858595273a1b2c38e91a1006603fc187830300261c940a38bb716a62ebc5718b17046e0a045d98553276e242c2e48a7903025c143ac86530a5e2e741be8bb1231610bc1b4829308ca42f20c0ca7923422c5c191952703da3e320a3c03702161bbc07f830f0d961c742618033028e29844a08b54828f00dc08586ef2616165407f830f234200cc1818013028e24440cf846b02221b24377930b0b2a1b2c38e84c30302074c99f88fe830311ac574879f15be5a940c08ae683a711ac08886c90dde4c2c2ca86cb0e3a130c0f48b1d267e074a0f4c46b02221b2411b8485101e1eb4bb38b912d4a06045e6419f978a2b9458c82371781051e36480370d96042c377871d098600cc07f8303121629e40a396a5033e04440f48181177d07a6235848510122054a15419f8aa229cc37482971039051e3148553006e042c377939d006603fc18786cb0e4a0d7435993f914725f02085c2e3028e067c2358b79105e067c171846b021607a408886c9006e1b2c406848509861c74378879d14f1051e0cf82e308d6042c0f481110d9203fc18796a5028e2f5c8578809248649645a585e92b0d051eb5282e30216067c0f481110d92051c01b80ff060618cc11e8ae702220a5c17a8a790de2242c985897f17990bd6372846b0d925ddc59491ec85c7042c0cf86c9028e00cc1bb8bca848310b48e8423db0be51ec85741e98216067c0a3803700662a045278a7308d61b94c2f88ad115220940e98a77121629e42a898f882171b2c085935f01fe0c3c5a780ff061e00cc5aa80ff061e051c6658b608217051c07f8303061e00cc0cf8b6114c2042c5aa8b57036b13143a6985e821718cc3658adb16aa2d3c5ab861508d618b4262985f115a22ac457921d24121eb440687670bd614ac0b5816d2f5e042c11e86c5069a072c2bb8b58833f0f3c571819f177a051c07f8033175e0c3c18186cb138a06d4c2f41d3a93615f42ca82f514f106d64569157104a06d20cfca71028e00dc01980ff06062ebc5718bbd17661b9430a8633121629e40cf8ccb08de2e2cb5283b51762617c90e8a8d24124d442f587a7107221b41b381d3085207a42ca84dd162e195cc7541e98e2647ac26181cb0a5605b411e41d38a4e4d3c32f4147806e00cc07f830f0606004c365943117de29ec5db8875178a2bb437381110d9211ac0a38a790aa21dd43e0880903a6072c0e68bdb0c525dec2bb41478de2242c985897f17b5041e23586ed289d00de07f80370e720cb41908033061e0c0c00986cb0e4a041c5388ae3028e2ef45db8baf0c660574904419f8c662ebc5968b9c828f2ebc5a98bb705de46843779705230e2c5ca0d865314f225940f08281173a15bc1b4894b211d041e07f8b05065e0cb419082ef00660c3c1818013020e46843779705230e506c317865314f2051c364819f14e62974537846b0dd20a5c171419f8d9229e40cf8bc528622c846258ba703c209020cfc11114f2067c5728b1903c20a04790419f82221b2453c846b0dd2067c0f48281052e2b84171c1e12c8d07a653c81e11e41067e2358b15052e24a41af87c50b2a5e420a3ca6115b62d545ad8b0d16a22dfc30a821d05020a3480d8f2110a205dc0cf410781fe00cc1878013028e041c5b08b5519962d6a083c2e303d2051c1e0810701fe0c3c1818b4b09110b8e0f481470782041c177803301fe0c0c1718bc10dce0a5c48a8a790aa21c22171c2e303d31b240a383c1020e00cc5398a7708d60a5c48a8a792eee1eea0a3c0ff00660c3c00981470d920f2c5408a7303d229ea1e5c01301fe0c3c019814705de0c0c2c683cb178a50c45ca89292d4a1f1c2768bd08b1b2f2c5a58b9b12525a943e38bd709db204447e43cb8d920dde31982e988da24ba171c0ff160a0bbc18182970dca11ac08886c912521f046748774828f29845a78b552d4a2d5c2628940820f0bbc01980ff061e0c0c00986c5020e) (ReplayFast.packedGroup 6 0x144c29b8b7f2342030c6294d1b919e25a446c41c38386079a087c10f074a19648c5909d082212fc0cf95bb0026141c4784d1982d605e47f8410fa98212fc8d0810f2c22509c62943f1826604f47cf410f897e043c8d0918b0cb20a4c25f801323420fc463a4d11876a5b2a1f8d18b0a3231242838653076a0ea41f88b7f2fd931262838c58986330645fe8c3102d631222eec6c10bb932be09282ec812f1a6435786ad012d250e4a18cae856f0adc68891e49a2f05c40b98e609a273c040be8e289a230adc0b58d0b82ee38aa43ac5ef3121211e43a884699f33eb47ca82db1f3d33a615490d699b3067c00983a919ab140c62c480f81ca203a669c0c111e123d647a900e99a309848eb4cbfa096440c0b7900e80d703940354cb780426422653cc1917fa061442589150cba3f1a650c16f02d63d0264dcc911fae3e0c0c99036945b28b481a8f8103263f5a64cce511cf619747374c9199223fe40c68f74992306249e34c8d80c6017c27a4c85990a3cba400c417100132264e984f4990b3d9432e8f5899073e0c81482df203d31de0c38ec898b3450c864865d22a5314e45a8c5318b131d663b852f0a6e31d263bc505298231d6a138c1c98d70e942334c698cb215542a990fd1ae53196009850c98c70f0c36394e911e131868218fd31e1e38cc0b883c298b33a7c0c58f7498a7061c0c28e949897037c0354c1d983a412a624cf2f0cba3d9248ac9151fc53076475900e959b41147ac816b2005253660e902291e32b344a688f11ef91b1e363904a986f3d84825816b201d30c65fe8c1902d63d62616c5c100f13076797816b1fc530668d6902285730ae49ee4a45a7fe545a51cc6530e4e0dec44280bb0bea008452299091471303644280bb0bea0084c874c039ffe06147db4a2d945a3fdc0c28faa97f7547432984231eae0ef405545738bee15ca5ecd3d5287d2f0e9ea8b4a96ff0fe401083b928152db6350963e948f05e47f74a3d947a291c72e816d1fd5291e0b78a468e1b469c38682ce93af275c05e4b63807a3ec25a5c5f10c020fba520c2cd14820b225a3c603168d2cbe35b95948fa300f43e84b2d87425d0a57ac07715e92ca614c82ce960701c403684f295ef0ea42eb8af580e613ca566c94d1edd26564d4899515991ac635882ce959b3e5c0c28fe0959742741f946c7a59e3bf40b68e068d0b056418045eb8d8e17ac34297e51ded2ad670f81771df12a166c28c8b2512320c0b58c889507085c41f4a4782f6389a51ed02b1c6605d47e94a398ca654a4c764a318faa34e2516c189031a3dca510cdd703d128565108a151e1d2886bb2817b02f2381a50ad75b1c6527a62d2859f180523fe32c89e89103220447f442b8e4e0534a9043c38cb20f0c215842f150527a6af48aca87370e6c1be49e1834a21aa3dec60f0d721ef4aba49d7803e023c8ac497f92fe59444a249d19f36433c17390949397342c0c48cd887d72f641f58c628e3f04ec38f49c5808200fc01d8eb29383539c10793dd0d6526ee9b083a9077525960ea94f512c91f4602087d091ff23fc77681371e111f063e08ee6935340440c28fc2932b19744ca437b883e0e6c1bd494b87364c822d3c5a70b5a168463045e9929607f41029088821717a4085499fadf608924cec5f71839265680081851f710eee2eb85cf04265f621bdc6530846107c1dd837a8f0700c406b878292c300f44b0487581aa21d24c4c6550441042e648810b1d2e065c7b34847908e21d2440c13b1101211e06c8846901f085c407410983aa009c0de810880530254014497f96ee076c4b2c5590d651e0e1c58b34891708bc57440b389161e0c0594961808200fc7c8494ba0d607fc8704949808e082403c492f9d763f8c0c88f98925b408c75d818b1f31245681181851f3124464dd8ec9206e062c7d642f3840a0bca484c13f189121ae4358bd291ff04f409d81331ef11df63c5877d2cf120fe021883e8bd3042c2f4818f031a3a1a47ec8fd228e0e2489848fd87260e1489d48b59fae3aac0c88f8291273b740c58fba9103050409a8eee81b7010c06d807890eb53647508eb890d7167c62c486598ea119a425d003208a06147dd42778e4e193404a8a208123088c0488276908f032c752480f8bae2cc403c47f18b4a165c581423184622ba23e8c03b1d1d1f0e7e3818b1dd51f060c58fc28f77062c77947ad84da53ca179c39505e51e1e0738466899b1e1c26647a7896604ba3d2c49314011e7e0ab96688f3b0e2c65f47938e4e146a3c0c38b06821e023bfc5f10c020fca15ec083057a1aca3bac657063d1d9684b81f521551d6615482ad20c91d36ba680a70c5658fa3a3c4af13811c3e10481e680a31b940284709899250aa37ec46d13111b1e2f5817b10d51a7637c84bc8d0f026ca53468582e605d46fd45eb9bba31aa2f4cf6b1fa2062c74c410b821606540c481931d11042e6488187030a3a32004c0090216061474945e784d65002004cfd502163aa2002cd2108fe001400487808bb73aec1fe90be8b1b07f410090608afb22d411ed2f713a108de11b8a7f047a634453d423d8afa29d42d88a7d046e29fc20286a52a82628ca478a4f14da29dc306952d1502466c52e86370502087411e457d846e29fc352869d0afa29ec2ed8a8126be29b498c8a6f085a16322edc57d14f616c453e823714fe)) (q (ReplayFast.packedGroup 6 0x49941f8418ba03e3e540c58eb6948f0c6c4024a158cb228544ca8a4696c705b464f4a4782c6291a5a6c04100763b5a57bc1532d8d2b2e0208b62950717ec30284268b931b342e4871a948f403c82581871dc928e69fc966b098128561d289e981d611924d4c8ff0f8526664cc8bd2932b038484e44238c0217e4211497fa1c63f0416e91108efb034c3be492da28a540c8654907a76e0e841db97de91fb195cc2196ca90eb54f42b0486384d246e2025c9e900951fc68f791f919f909d62f785f704e91f468058f5d02d641223ddc23705991dae10781dc8cbb5b1450a45ad82763cda2d0c60f0c2a2ba20eeca4103b9152600f80a688974c5482743f1a62a412a087d04b1cee05b4807404b980e3012006c10f001a1964025887483df5794a89400d809600340a996d30cb2043c9fb8af703de5954ade8ca683df012c00681530cb2043c9fb8af72da607ba171c73f0e821a543b5427b875256d42e7413185f20cf2025c00d021e4d542fc86ef0e4e0a92006d42704f600340258659021e04c417183ed07b60fc40728af505250f0e1d49266877b41446508a471e0509ee098974d05c50036006810f009609ec1de810f02620b8c00687bb2d8a23c213dc04b02620b8c006810f0cb209ec072810f0f7653b4004427b84f65b542a4427ba3be1a849fb83c3269209ea1f8d34704b2453a171c00d0262196402583f105c6043c393844b29d251c4b0891df2cb209ac3509517043d112e08793f70cb22bdc32e43f1821e45421dec3bd088212fa1dec549097d0b8e1f182e28737218c53c437b8d9645b2025c10f23e204c4a7488c9001b012c087832b0eb617f42f7946b2cae04c40ab84cf0a7a0034b7783ee801b0cc4195800c80971964025810f27ee2bdcb2b81ef99a6133a025c3bd021e4d542fe85ef0cb204c48f8837b01c6055c0d8853d09d20fbc02580a725d200842e4960a80970ef40ab813101c606c4087865923e20dec9aa85fd0a7a51ac37783290bde0fbc9fb86fb00960f041cd93492c2207ba1ded4b9026107be3e884e90a46321438d88fd07e2451436681ef06c207c463a437b874a1504a8341ef98465cfc06680d91d7504c6a13837b03de043c9fb9349097e2c0c09880c10176194c65b9358826304c40f784bf0a7a043c4644131821e0dec9a481ef097e16b42d093f70a9211041cd87d130da04c4c3d85230cb22bdcbfb844b0f8210c482783bd040a348459a45ad82ae595c5bf45a18a921104997444b805a00ac706437ba84e0dea1dec5ad0b422b121bdc10f27ee07bc9a487f1077a19641bd82e30786112c483939f1839241e0f7810f0fe24fdc9a483bd11910dee08793f703de4d243f891df0d42194c393837b1606303213dc27b14710ef6329965706f6037405d8021077a643a3f8c1ef0fe219640878875a6922bd458182928fe3043c9fb934903de196425f8b0315ee03043f8887505c6197243ad86d2f8a15223f8c10f03de12fc32c93f715ee595c66947c18f8241323ddccd1268e475a3cfc7f115d116c65a68884885726a482643c3874a32221a3c0d101a6430a157c2af205d0b8e1d2853b19110ade9458cdf1a163c0a0f7c3c305f2043c9aa83c3010607bc37785f908564d5c32c82cd0e360ea415b833d01fe2a0c3dd85b0856f043c8f886ef0786020c38d81ef05924fdc1d482130b2a067c29e81af13e6058c6328d1a83df1bbc08793550bf20f0c041842b27ee47c49ab87270cb224b43cf887505f20b8c1678163053207bc15b85b085c70b8c1a38906925b058c087946b284e0c9400991f126ae34bc286892c8787043c8f8897f28d6334432c9355078621d4565879f119125fe32c810f23e24d541e1887507421e7c631833d02b213bc38b8acb26ae1bbc393897f08aa03bc60c9379132925fe1d0815912fd318e0098310920f582ca7c890690eb17f42f7887507e614ec8c5909c95971bbc393814d0256009408281031a551e7e2fe85ef18c6462c3cf8aca98c714f42a095048f771eecbac902c8f7708ac0bd81790f7637c2630c17b02f23832601c53b08b90f0e0b1810f23e2196463186cb19b233541e184e9240e568a1e1ccd9021e318c36591f10cb2117428186c718c20f0ca138c0299ab3364631810f0e221b2c8f8935719aa509c697c50b0a924cbc4784cd58cb2117466a4cd9821e318c388946b0656043c8f8964919b2334e29e8c5898c7004c63140098012404a55acab502da05ac7004c638a16318c27584e9021e4d542fc91f10dde1964669854908c203846974cd3821e4d5463184eb0bf24d5c8f886ef0e4e52d46694d2f8e4e54844784cd3aa4223d2632d00f1ec205c473b4c63821e4d542f7935723e2462c632916d0a1a318a632cc65125b043c8f8946b284e24b2631d4272982334a496c65908ba0c94631914085b30b6481741bf837e182a3e1c7c320a1043e0b1810e8cbb30643e1892d0cba224a695c9452c151e0e0008b350f060e0c6dd4d218192033c6fb4d1d82ee3942449c8932089346e68d88e298eb006c4f94b7fadde0fe24c4d187131125feb38871505fa1dc4b29801b08f225fcb46410fa84e043c29b8b7f0a2653a46294b7f98ea043c29a852f07f20e842898d1d16fe2c0c05e8d20876f0fe431693b707ea0edc1b04d2189e60534087853718a53476a13810f18ea14d429783f90742) (q (ReplayFast.packedGroup 6 0x189c82c822518c6020c17c871b0b9a170c1328255249a115c0f68975121e09cc4f5922f13cd095637985a70e660894631808305f21c6c2ca862720b229e412a8b1684cb089411dc013177508962d3862709ce1bcc631808305f21c6c112924d08ae0992112c4810476169c3798c6301060be438d85950c4e416439981c9054a139c2728303044a19f4317855f14f22b9c58d98772959157e261872f112e22848ab8767261e567a112c5cd0c4e072422b866912ea4ba4b278019044a182c1e9972d18c908ee2d386f318c6020c17c871b0b861204360862720b24b1439981c909ce0c0c11d897508ae19f42fe862f0abe0c4c202833b2a4a2684a11455fa56e1cba11dc8cf11be238c31f8617047512060098af10b4e1bcc009831101060be438d85c30e6617245ef862708ae19f431785fd249a1bcc38d85950986186c362831f0676508c1a6855f108a21348ab881109021a2452387488b93139c13242b983921b3431182b92c4a1722399c5a70e66318c3c88bbd0de6020c17c871b0b8616541818b9b14222f823c8c30309ce169c379873318c6020c17c871b0b8616e42ca86270f2227e461d8c3312ea4ab422b889f249a21549608b3c8f23169c18184e70de61ccc631808305f21c6c3c886f301060be438d86270b7216544d68af314f225d4a568457113e493442a92c1164d1e462dc8595155223dc52d8ac90f2225d49b48a8f08ae227c313924d10aa4b0452f47918b2a170c5088ac08e67004c5fa45e7a97239da2d3c5a7009a0c0c2618c630bce1ccc0d08bb717a2501c397473385f20cec1898bb722ea1cba2f3c013009a2fb22d3c04d17dd164618d8b20898348d459042b980ca1b3439982b927f512962e196bd12e909964b78974849334f469181851a0507fe5888a18809b013412491890aa6155432c832d06620c8c52187ab0b4e099400080310aa6155432c848d1ab2364c69f87ab1ba207fc0a0865b10d610cc6508c191bd1099632c8a43074a1a8435684f7029a1e445a388ed132a1302124c2650bce0924026865906620c8c009830f0f22592ca618657094a4edc603949f22a2129c0b185912e9a1b1c47f8a2c8b231c943168ea7120d129632b80132c961c9439c84a5094620046888504894b14141da825b0b2109962f38265094a24b402686590026466c3c8492d8a3a09921e1c60f2ad90e5e96e825a84cb454428285e7002624b402687390e4a19643c8825b2a3a09941cb8737061e530c198824907ae26641e1987926c225fc2178a6f0827104c827497fa28e39bc8228f5902ee23fa1e1c04d0cb20ea41e196db168a1be42bb849f138124b6026832306622412469c043189522d6284810e910321ac219804a8f9309948eb479d85ba3ce23c8c98d01fe13da2f3c04d065a0c8c62f84a70a0e25fa209cf6302ee39e2206c507186d098e308925084b30964131860a84f71b2c27b424982c601341988323049209ea1f8cc91209d09ee32c844b132a042a124c40d0cb201341d289e506460cc4a8583b507c2141c392801309ee03fc0a6825b021501360268ca70cb209246b983a507e23b8c2a985550ab2004c18781db1bda482c3cf42498cb20fc402693d50d3217c42aa86ab04f50916969824504923ada026c413009a055c64496dc8b633d2c73381711ff109c613884018802064c0ca8e9488033a7c0cb8f7484e33b247d681911ff101360b1804c84cf0dd43e4404d809a3224b2580ad0cb2104c1f8804d19121e44b2583e907da329c39b830f014e007cb8e404d87e2141420983a907e23224b06865908021e442b3879d2dba056419d80730bae0534b2583c1009a314c1eb844b0b62099c2f380c104e22f62133d22b04ce228a200c79d08263224b6e8659029a1e44b2583f10a0a18ac1f9840118a51e762098c892dba19641d480730bae1e44b2583f121be31ac915862b07ba141c39b830f2e510db61a0838306d91e2668e8f2e84cf099c0e14401876a4b72026c881080241148118f13205238dc7eb8f8311a6080401e877b0f3a1e2481e8039009916c669381851a0d104e0b18659125a0e941f88c892d06592c86f84f702b20534209846707ba527c28393610cb226a445a89e11891104e1d2846708260f8428387250b620cea65bc17117f924b6644964b1a9a058c4964ca78a0e0fc2650c0410eda01643ef87eb068254041b648b58896265445a4c8987e21aae009850680671aac01943f19bc60fc260cc4a31b890fc61f88c1919120ea4b404c89a2a2058c2538c1c98eb038c6a64c499f8e3bac0c89014932b10444ca4c1998b20fc41d284f702ae053432c90df02c6112c20888f0981b0404a594907920e0fe2603d49d0b9e083491543f1980e0fc438884e71bca6392603cc0707e21c5c19d84e7036203740b188f487e30fc40098c48925b329c253892c980f0c9400983f109ce1bcc62487111bca571c510c16318390046191801081430e1405049098276242226ec61509b902360bb808c90c7023c43141ef81c607ba211ca2108452d1e2fc8b46980b053c6a441b78c9206da5bfc63728810ac631482b080d30e940344a15805a621a321c6b929b917b632185ec88a318ec22840a181a6028227fc0d909fd25ee318897a87e30fc4206c4a722a10fc650a86f309ce4c945bf8411081a130423b83f096ff139c99288f887e3) (ReplayFast.packedGroup 6 0x31841574d9f9382334a6ced8e117ca4142630cc611c6e05f47894a878a0e2a1a6cdc16f1e05364661b8c2d021d359ea5c88f89a833d8480781732205349e2929851201133b66768d2702d63502351c69b0d521a8c3569798961f1bccb5184bc925b27046c44669a49a19a2484d51d11f119a633e867f0c8a61aa22fc73708be0f74282445f874e2a6c31287250cd224b422f8b0f023a01bc37c80232e3a1752334c3a70cd21c941e981212f3206fc03986f912113576804816d1ce5328e0728ca29a5734ac0ba817d1df134ae70081731c3d344e689817302ea382a4e8c9d105ba0b6c7c74ca3948a5d42616c121023e01b4b3d45ad985a05042d64c2da04e04f47874b0f925a2a6c9ba4909994617523ebcd2b175512ee79e90d121e61f5a1cac6950d3612ea1c9ce5d1b223faa1c7c393072a44fc1c7911a8b13010401d8b0f1daa3ab476585891db1136e26d9041071a40e226dc391071640ea1c9c391072504fe484813f09b527066b38d5d138122f65cd88bd08662fba26dd025027a0504786439387160e4c8914395871a0e5488f4439872210e494684da96ef139c2728078909b16fc61647598faa34c2153c7591e2e0a9c79941c196ee07044264b3797a6094459b4b0f808200ec75e44db8722136a3ebc7d71d822c3a6cbcfed1e7e05c472f4a4581ca29126c8c1711e79363e79c8fe902e239626c4cd891fe106feaa982130c5606fa6c4cd171e852e063748b8085672a3415945df8dce26921fbc64d0dea0fda0e7c1cf0f9622242ef98b2947f28fc7e5458f86ce0da42c74d8788de51ba6c2c641043a457a268c4d130c5360e1c294029aff141c8814d79964a0c245864d6796be3576182830915e1356e36685c7274921d630788749a9f02ac05696d52e9a6094010801f00e201bc33f86452e4e17526a5c6ed1aa535262368c2a87eb114c31383f49a875ae438946d78ca25eda345c21d0d161b5a699c3af075a2e22697c46f04811ef62d287bc98cf131cab945c1a05e39840b68ff087d739dc881817d1ec10d3e1f58c6683c7078c2e09744868b0d141a7422b85e208aa64ec6c10d6e2ee22dec07913de16f2150c8490d7a183c2d282a1193934ae1848b50836f5fac45381b6891f5e7c16b848e9a4761a453c4d21ae66197a68ec0130545346e2d2949a9a171bc43bcc65107ef184c1fb428d85160a3443c81df0b2a09d43bc4ab588d653ea115cab50455340e05680a701ce545c1ec862701160fba66fd2691a712d8e69c8b631a3d3366b028d3099ab1dc419e4cd39e8640bc0b58ff0979f054cbc248139026404a115cf091c5e05c47e6417982f208aa543cbcf220505e65438e3502f23822059c03b016502d68e480b48bfb17d42fe867699830ea40cf4cb781060b34352871a846308c48564ca79f5a435c650c2df214132668678fa105be426262dce531e6205c47f2486b97a621ac62d4c91948a02b2644cc85196e32621e7c369079d31ae7de910f05ba43725b9c02d281a22625b7c1f70402424a3bfc001069a1dfa5b4c21103a9267e03a806d08c9024e049899e8e5f1cbc7628fa903223fca397c72f1d36064c748493b9276132c2628b7292772da42648b6e8f5f24ec7eb428384020a0a2e9c5d3209d08c66f7906f0462396a339c7af2025102620486730cda5aaa3d7d0cb1cf23d8c88290e5113252a43d74c63a206642c8644c4b88365aaa367cc4b03121b3a625cff5031e3a722b2c0ed0cea1592624cfd71d56065481b4c3b80262662268c5a509a1301e389871d0d9a55421b2cb5717aa0c1c573436386ca0d8c03b962e81cf039c6034c19828204d47ce4c07adaa4ffca7e4bd98a3645425e8c07506012f3e82581791ec12d1e576830516b52d1618a8a5c967b0c645f74a598c22185452c4a8fa84229ea52fc0713199279e3b187d313ce2b8a2c8c59117dd0bce0a282f2945b1b0435f86c316d52886a2986a522f52846c008a5293cf0c1c5a949c186162b6a4d6c30714c126a635b93d68e071b6c8e68702932b18cc904497f89963302496c0752dad12962e584a4921f17d42fe867c844b19242218225258903be22b80ee920f3344997867c91f3404c73c81711ec523b63248582909b18acb8e48398bf217c46b586768ccf0384333479198a6104428e47339f6a3f1c2bd8f948e5f06540cb8f6e80535bf490a810100511a2632598748b930ea41d2867a8b4f0e141c5911689030ea41d2867e84cb189c240404d802601342838de2844b5aac210404d809a1bcc132899306460892132c265009b013411284e709ca0cc419189ef098301140218910809b004c0268bb70606013427284e7044a0cc419184c105120a1c4fd8167107e011408544c197da2fbc397889722ae13022afc6270cf91206a8c867c84ab2a3441c42258de6004c112825504ca492c4c984a7064a140c51042b98c2e3132132c013009a2fb415c8bb684ab089499491a100261bcc12a804d176e099411282b9809a4ca41818aed0c3e31345d34265844a4ca48d080130de601345f682558c8e492c4c986270cfa129c192932f0a0e23e211dd4ad255a2ba2112c7330de6169c1818c6301060be438d85b9044a08ec53c920115c5089611284e50de6169c63182b901060be438d85b90e660c0c12a872f112e455c60f42558026130c5e742258e66169c27386f309ca)))) (q (q (ReplayFast.packedGroup 6 0x3fc09041519cf641440b6901480af03bc019816306560c8c02b81dd197e039405380ad2a3a32b404583e907da0964393875319461a640a88cd884b3058c28e851b04ce367c39291972656173c34c8cd3077a09645a3898d01fe278413d87be80af00cc191832b00ad05468b689c081df00cc0b1829102a203bc0ee83b7066225e46a683930c4e0f4cbf784430efe0f6428d8793230e0c321ecc40b0a0d0f4e28c96af0a390ede0b1815101de0ada0eec32b064617aa077c15101de00cc1488163014e02b431381dd076e0cc41e9872509761cf21e9c331138236a41988291014e02b43138da72c7d0ede14880ad0c4e547405380ef066e0c44392963f0d4232c44c98cad0a3a30ec21195c483bb0a449ff80ef06560c8c65f81dd1a061c9428341dd8d321cf469541518066054418886250e4a0c8c1488a07231e0a2c0ee89930d42095c488430dafd60ed4453822483bb00cc0a883110c4a1c941918291140e463c14581630a36530c61d8db504ae042a0a8c0330522281c02bcc2d03b900ce0a880570066058ca0a82b683bb058c0dfcdb70b810546a30805681df191c324851c80af00cc0b1805703ba03bc0df8151056e03ac192918708f6058c1e941518066015c0ee80ef037e0c3407580dd064a146c28e8163180216c40a8847b06ea099c47e88bc861b00cc0ee83d8837f058c19e80eb037e297c8cb892c837f32245a38d8881df077402b803302c606fc1888625257e146428e93392d5e191c48383250d8e03bc28241bf83ba015c019833d066a0e4c07581bf0ea6157a0eec05700da04820dfc0eb0cfe243c06e806f00e2147428d92bf3132188c65c40578066058c02b8407076e506491f81bf061a119c0ee8325230e175c1e9cc89028f051c6c741dd82c607721c9c9f102c60e4a186c4070c8e06fc1db897900ae00cc0b1830d06220c946e185830b6261cc2088400861b14141f541bf837e0edc4bc923f2832101c02b803302c6363c0ee8325230e175c0a38c890f2227a20eecd8913822d1c8cb81dd0bb215f46448d1323624f2c3cf41bf876e48fca0c84070e4e015c01981630c8e632c313830d0a2e19f419281bf0e850c161828aee837f0fac6c483d3037e15f46c58ada880f015c01983b712f2353422f840702c61414632440780661474203923f2832146c0b1840b064a1a8c3c8c41104e11a8e203862d0e4a1dfc28d851d02c616c435188a310c648ac59e85d71911102e316916d232e1a5434d84bd081615b4bf4445f8066015c28e83b7080e25e431288ed258a104422f8741864a1a8e0b1827088bf14143a0440782c60c4449643b780ae00cc1ec40578066058c503810f02c600cc503833d06220cec351831d0ea2015c2828725140e463c316811f0242009400e80750176250cbcc86d10e6e0d8443283b680af281c19d86a3063a1d4c19e83110e4a00cc0b18dc30b06117cc3984070a0a32c402b8037023d117e19e918f258a530c28c845f021d1a8e503803302c6043c0198a07067a3244282851b231e1a8c28e8311298637d40b1862d076a047c0908025004601d403985d703aa47ac1b0879107e5324628d918f0d461474503833d0622530c31288ed258a102c25e869526792dd60b1810e96db53ac28c43d982c60ada0a8cc89167900ce019987107b200cc1908311185a054439380a7015a18b45ba8b6d0ead2dd6197872702c617e461b83112a3a058c39b83db8296042a019c3d92a3a058c01980e3064a25e4138403387b20c44a8e8c2d02a21c9c0b1833b0ea600cc05680ab00da007409389432c7e1ce461b4033985a058c61b83d906220544316833b0ea20c743a98c2d0e4e32b439b83db0b062dd4b25803323863672019c06d2a3a058c01986b32c56314a5bac0a71922007c2a981db16e90f66616815102c60f642578727067232fc3a9987127fe02b4a8b869919b24cac4e043d98e4e0cf419a9419297259b43a9831d003e079c1ec862d265612ee34c963e87b35064b36801f03aa038c9ff94b91a9a54744e085071b420f6425d44af81c6525a186d6af317d05460b1851d02a2038ca4b89792a3a52e49ff81c1061a0c94138430d8c5a1c941da833526561a643ba860a8383547418889c11d863fc40c88fa482a305440e083210a3614740b183110e4a30b4a8e8c370e6e32b46f9810a838314740a883111bf630b40b181c10a0a30da0e0cc2d0a3614740b18c37062230b4a8e8737195a0fa418881c1094e314a0e0c94d1932080456682c504ce211c31683c10e4a0fec09f81c1005e5fec2e7830c8383070462984af096a12cc0f486b29bf723b496296d4861b30c41c7940282a3146c28e8163067a05448cb8c2d197e32b4476830d17a2527a186c5cf18622d1c6694151867a058c4e08cd302a20c341804d2b8a0e337a62dc1630a0e1cba3a1cd2b18b51646a4f87430bb108c62c88b4704610e4e28489c1072537d61ba869c9be712cc0f4814a917b0c6445e4147828e2d6a6f8d871015937be1888d9e97a308645e885d89bbb04446e6c3050305371e3a0916d2d060e526dec6f30d960dec026871c9b77435c6dcc2e7212d36de6db98571fad36de0b7817b1c5536968148da51fd136d654d95c49b4b05b472c4c99a5a240a24e8c9d119313676ae2917096eb1eac8fe8b748f7f36743df8bea9a3334640b98fd698c3) (ReplayFast.packedGroup 6 0x1a64350871d0a66058c1ec82f92bd50f6668f8c9f02e2338a1dbd16d0a0d079600b805f0235075e0728a45015902e602d803301061cf4283805b02c632fa04ac75f162d016e04a85590aaa154c2fc805b017225e40a4923f28324c9407180e9028e075c2a985550b9e00041a6833102ef2b649058ae88173025402d8325065e02e20b5c5f90be20cc491f941907b103ee03180610a2d03be69f8ceb02d605dc69296c5194902e66828d9305ba36b202dc09500b6021669f87ab034a32ca02dc0950d4202e44c9851d00660c3c04a816300b6335c695405b8066016c0b180950d420c3c2fc86ad0be203bc07d867710724ae404240fb8bf217c422198251169016e04a81e5006603ec02d41e5a4fe4a1493a40fbab7a00041a686af0be215641678b832c7a074202dc0950d4202e44c9805b01de0cb417b831919ed03be04a80b9018317e42f8867906764a1433e40b98066025435785f10bf20c8c33c867d1f7e26d41d380730172335c27b8a9a8173146404a85f10bf20c8c9628163304a05b204ac09500ae17ec3028727064a0cbc6d78d9505ba341c4bc87930a3a037407584b30841015e04a8033064a0cc419783b700ae0374a8e923f283225e46a68a0701f6103405c8515267252d205cc16301ba281c6a68979283248fc05c80ef018207942eb40ef81de31aa0f2d22b2a36023cc1740c1a73e030420b922b0bad02e606e8a071a9a25e4a0c80430066136c38681e50a3a37d405c8a02881b103428d94b504ea493228dc41b2456051a206c67f09b619a4386858703ca188c34e81d70d61015e0198095076e020c02b840c89b753cc59481e6881b1d0404a40578292015a1dbc095065e0cc41928033061e146c8c3840d247e506426780fb08be175c28383b6895b2564344440d812a0c94019830f0819117e3238146882f3224a1285b0881b52dc62d40ef81de363a1edc3fd1b0509ee20b864908225aac33e409580660c3c2838b7502c6025466b951d18a5057e3358670821f104422e410b90960e44c074095821e547413d872702be058c04a83232e9a4bf4522845f003a195407f8127021502560198163021e09ec393951d010602541c9c3db06750256019815f021e09ec3938095061e1d4ca8b850884f7043c019830f04f65b14206427b821e54741c9832102c6063c13d43938676043c04a8033061e057c0b1850919da545c3ba851c821f5fdc08780328577357482340958bfe181c2fb803301060254ba0951d01ce4ffc036839305820aec30384ad2c9a1d4419d44ad8c1217fc303851d095a146a1c9c163012a4ffc03686070066020c1c988672a3a042a1c9c0952a3a17fc30380e727fe17dcbe4816302be592c1f49741108e00cc14f8321129a3264162820113322b341c98d271e26638426d8a15208d057e0b18c36812b00cc04a810f861e141a07dc4110ccd025608785ff0bee181c04a815f01f65fda25dc001069a5c6497c8b4a88f72dbc3b24467a2023d6c0b99008831f31240c781891d3d117e323862701ce5d0433e440ba97202b4ba698710675101e6168c3682db329469f816d1a490b6e20382dd05b6384c7b4816d1eed101e20382df1c8640740b68fdc880f3dec70a816d1ed510067a2982287db4a4c69c43d98a2e19e21e9c0e905250ef616e8dba876f31645f590e322961bfc8a943938f5e40221c7ccd31a32366c789428980ea01dc180427ba06e3d2c0b58ff881130224585425987c61172061c0c331b203020e0c121056d051e33f95110cf904feb258d4c81df32245f586ff1cf640540b88f6481134acc184898a80af12d4ae3403382c600cc02b8333065a06fc0198057064e0cb419980e5011202b4077970926562bec1e540ef82c6141c65f40898066039402b832d0666058c28e80a727fe02b400f8015003a4df465f83ed01121c949958699194628a432b83ca8113058c6cf408586e212f202bc03302c603bc02b8259010a506491f833101d2022409f918724ce0a4c8cd8695125a465c99596b71b12051c60088811a2504fe0448085006603a46a68979066248fca0c825901de058c28e851b125a465c20585d92d6e164449691971b1230045a38d13009610cc435408980660214074941900ae03bc04491872a3a029c9ff8293003e19546364089810a00cc07489790662506407781630a3a029c9ff80ad0526022c32b81c10e4a4cac31686990c15021612c8163056e015c19b825901de00cc97e974d0042022c18887250c5a022404293b719625d0432a8653131a2794a634085806603bc0728057066e0c4412c808905125d3431692fd003e4ac4042801d02c61cdc65683e9005e5c741c9813f267204ba09fd187131a03fc14989492d2a04ac0f889c5091a173c1c7813f02c62b343df827b01ae2f4c2bf82510ee640221c9d2fd010a042a144d437097e4ce4149427b8b9e2b3469387be8113058c28e851b186e5d3418887250c5a4bf404491b707f6007c95883c1010a039439b8cad07d200bcb8e85cf0216129c2598d110b120a4c0f885cf071e04fc56687bf01ae349cb9f425980660964133c0e9140d09666168b7500ae0cdc1888739231e099c392803301de058c12c919b2672195414486a10a3220040854267985a058c087851b0a3a015c19b83110066058c39c8505231e530c39283b5133236d4625810a84b3)) (q (ReplayFast.packedGroup 6 0x1408a81e91e0d00160bb8069022a166c6f181770d421a64034871b042e1a7c52185f1000a07a4000834d0c0215542ab94e706f656bc1f9800716ee642401d96c509990dee28f81770d421a64034871b000a0ea452184eb13dd07fe000834d0aa6155456c81fe80d300141bd81770aa6156408a86af00d20afeb7582d080d304542f8800502ee08540ac81e900020d3430094e700d20afcad78b4b074a0ff4ae442bf82ee539c08a80050e2e5d341e5406982ee00140ac86a10d320afc245896f00d1122e0028177042a00041a686010be256bc38b85f90c061dfc33b829317fe0c9ca8e827c879700042a98da71bda32942ae8d58857f04542f88699000a45b415f853b0a190afe0bb94e7022a17c434c800522da1c5c2fc867717fe0c9c66d83cb057e143432d80050e2e00041a68db103d200c42aa85570a461384c8488290f0613bc09a9427198d0f2e2fc8603043e09f41e543fd9b4e33ac1568d5882ef045419e82f9022a001438b81771b82122a0bbc115067a0ff42bf83e3000a1c5c0bb457f800a161c2bf86af022a0b2c35085f90aa617c42aa86990cfa175c38d4587800a146e38b8d991ae6074428d457f822a0cf46e080050e2e35cc6cc851b83d200041a6855315b22af2245c001069a154c6d08d7b1bbe35546d9848a87fb378c28d80050d421a6438d83fd074a17c42fc86790a761e1c0bbc1d102ed147e34c85f1022a45b428643fd8a3635cc2fc85f10cfa07a41fe451b822a23440024115822a378a277c0010062196c09d8b3487fb00042a98aa3157a0d4c5454115800a01343508699022a054c582851f07f90136270804c87fb13bc1d4871a822b001408a8013254104562bf86a10d321c6c002857f0752161c28d83fd00020d3430085f12d8a0fcc08a801300020d3430085f12d8a0fcc2844115948600140f480010aa613ac08a89ee87fb00142bf83fd0b0f17e42a985f10aaa4624109867d21f9146e0f4857f000a146c2aa85570a3e0134c84803b099b000469f8dd11ab233ac6928d9303fa1334b1b451b8afe00141fec3a90bf217c433e83fd03e627f428d857f160200140f485550aae148c270852f3212359400080311a763634672813d0f0505de000834d0aa605da2bfc51f0aaa155c002804d32121c5c10881e900020d342a98bff16222b6455d451f800a12ee2978de8807700ec6398d6484631abc167823119fd0afe00085530b11084635086ad0d4e154c34c8211057e2592002cde3002600142834451896604b20e8c001069a17c42ac821103a107ce32d8d3501b234b2002d255000a0bfc21481e90d42154c2f885550d321c6476d85950d3e08649c890e908a6286c4718d1511b2233c46586e906d20eac228411591be23541a988ca800b1a64350871d0afe148c00292df0bf2154c2f8855503e635a4b62867d022a4e420f9c6fb0a4634fc00081f31bb50ff61fe8d4503f6351a01dc041007632d2211c00107160e346e443edac2a34da002c0011bb60e340f486fb0002376c6e88ceb000a3292118c001069a2c1a110cc15187225a461441ef80020d3492e920b14a50456769838103d21bec000834d1bb649746e28ceb022a34120f4c1e9097607bc0ab932503de07a411882670be217e433e822105f20fb425d86a10d5e154c2aa86990bb21c6a110c23103de07a46028220846312ec0f7815703d2524435781e9097607bc1f68c7500020d342f8855904420b34168871705f60742110c3ed0bf217c433e81ef097607a4000834d0d42154c2aa85590d32076ca0c8d4d21fa31a406e871b06520884b82823087db07bc25d81e9009a1a8434c832f19821c6a0f7c4bb07da147c211851f07da07bc25d8cad2caa161a28fc3ed0976054c0f783a503d2146e02684ee88475954206437b85f2530a0f7c37b0d421a640f7871b05f217021bdcde9097607a42f88423009a0dec54344238b621a8434c81ef0e3612ec0f481630abe547421186a10bf2146c28f41ef9bd2164425d871703d200041a686010be217ec1f985ff1b7a013428681ef146117fe25d859102a60ea40f484ee8bf712ec0a983a90e2e07a435085f90d5e154c2f885550d3217040f284ef00d6013433e85d98596175e10990fc8b83530c25d45918b2216c60b18a848b2312ec6eb871703d21ab42f885b1094e36f443485910a0e2f0a2d8c4bb03d21464a8e84228b2312ec1d486a10bf217c434c95ff043e01ac33e91c329da02a400e9631128516266948d311916157469e44bb897649522c3d2611a7112ee25d857f85f2518225dc6a10d321c741f684bb00e20174075893f25bd12ee0f486a10d32525c38e43ed8afe0fb425d8cde8aff004c0f485068a370c843ab44db8be21a6466743d98d321a8438e87190d5a34541ec84b687fb35146ba43d99da624fa0f4cde90d32378c350852f0e3a0f6434c8de30d4214bc38e816303d2157c196816303d2157c35086991bc614bc38c853107fa17e42f8867d09b6470c28d455f99b2581468481731999146eb5280ac89b7378c350852f28a60c421fec1e902c62d8c29783fc881b1f543ac8c8b02ea34221feca850d321a8438e83d9a8a651820f7c6a10d325954bab871c83d300041a686a10d3214cc29b853925be1c745a5821902aa0f6407181ef043e278c0f48dcb1baa338c6df8cbd08fe0ff45ce43d98a6e) (q (ReplayFast.packedGroup 6 0x1d1452340b5815a5d3403780b4834f314c6688c9a831f30c4ba682b682ef54c436086b7154905be36d8aae816b087c05580ad04e6007c05a416d975a10b45cd416b82d61b3c7ea81951d5105ae367903282af31fcbb18c44823318cc31f8a94822b0c4c0c740fb941a0dda077d7f3126d03060a18c18812f19440f14087870a11f2042c6ed103901a635e82b080ab1b0415a403f8cba32fa01dc6d11375001636289dc8003378c000805d00be0014042853d03610016000805f00c6001401d84f7000200ec034805d002a029c02a803e810b000468a800501f6012402380450aaa376c6828b110f4a3712034c00501f6012402286a10d5a154c2aa8873191a331450489ff140216646f3405580760004002805b258e103201fcd15000a03ec02480450aa6155446c88ef11be238c2cc8b7c8077001400080fb0092011c02286a10d5a155401d8873007e14ec6628daa807f000401d86ad0d4221cc02f8063000a13cc2a5403b8a62001400080fb0a5e018c41c803b1ae60124023918903fd00ee68a800501f6012402285530aaa281450f8a2b12ce2df2003c73d0b9d00066f4803b010a539c0038005006601a41998055007e00041339616810b00ec034800706660154357826705990006a738001069a154c56c8a6680d3030401d8085000a01a40038cf1007e025c04340c18076001400380550d5e00cc254809780d257f40428055007e32b41e54085807e069c02a85f10d3245b40348055010a05ba034c0690076015401f8cad23120f2a034c00700760154034803f034d01a600286af0aa6156415f803280ab00ec198803b000e001402d803f00aa0cb40348cf1010f46240028001069a154caef8ad9157d01560b1803f00d220dc01d8cad000e001402d86a10d4e0154196828f051610f404389bd029a5bb404b4087800a00042aa95df158a2a94675847f29a501a6003800500b6021c01fc5f10d3200fc8b68068807f00ec002869f2572001c02d83312b8a0a8a01dc069000e17c434c803b02da45b201dc0690076001c00285530aaa1a642e7873d0aa600142aa85cf0bf217c433e8cf102d600142fc85550aa6173c2f8867d1f7e01ccc6881190bf200142aa85530b9e17c433e8fbf00de0304c68918f153600fc4a14085800e288c0bb4069800e141a01fc4112cbd00ee01d8a37000e001401f85f90be201a42e48679286e145a034c00500b601a201dc03f010a055c00385f90be200ec2e480ef264a19ea077c0052832145a01dc0ef000e00142a985550b9e045435785530ab200ec0ed408583a2001c0424115800a1abc16880332a1235f46d18d57299208bc5264085800a17e42f88679010a04520e8c0ef007e00142a985550752591419e40ef81de001c0b6c00500b6045600285f90be219e4af740ef800a00fc1d485170d5e26d4188403f807e001c08a403f8bf217c40778679007d03be003800500b617e42a985f10aaa173c33e8cad0bf217c400285550aa6173c33e8fbf042607ba003c0070a6237a202ac00501de57ba003c4bb000d00fe0028001069a49743d580050aa615545f281f28077074416640078be21a6401d800703d245b2003c03b042217c400384db007e523caed403f99ae00fc2f8869922da0014187812100ea49140b68054800f00ec108850102c6001a034c5530aaa173caf740078be21a648b68a8500d24624187832d0646001c4e5823084231404ba6803f0be21a648b68005061e0c84205403ba35600ea0f4c32f066200fa02ac0050bf217c433b9509049100ee02a803b19ae07a20b7cd3f1b4e05bc69241e98076288ca8e8942834f0014043c5f90be24522034c005000217e42a985f10aaa19f42e795091ae63764673847f154500ee01d8069034e03c4b62800500020d342fc85530be2155433e803f0b9e35cc0438dc1053e07a492e81f3800a154c2aa8be683d300142aa85530bf217c433e85cf1b46376469e8dcf0486339a043c087000a1abc1689871014d01a601d855f000a17e435785530be2156403496eb05a207cc8a480051ad601d40f441f38d5e0b44b0b8a6083d3085c002830080d300142fc85530be2155433e85cf1ae629ea01dc03b00ab1dfc285403b800a17e4301803b160a00fc5a480e52d8e0bdc03a80731072013c191827c807f00142fc85530be2155433e85cf1aed00ee28586af0076462419682cf062100ee1e083ed0846148c0028001069a17e42a985f10aaa19f42e78d7317d6577c1088bff00aa00ec01f8a1d1ac635ba01dc0050aaa154c2fc85f10cfa173c6b981f3000200c402c8807087e3742002c03b000a01a400b951303d21abc2a9837b22f63a04783437b80d2017c00b800503d20cbc17c8dc1117e04741fe406980d200141bd85411abd0dee92a800500d203ac1bd83a50ee10dee002815500d203ac2ba92de80d3378c03480050d421a641bd83b712261c6a1dbc069000a14f41bd81570d4217e42f886990e3619f48e181b086f70014199851a80d31a64350871d1bc601a401d811482ef1dfc28441158d3217c41db4069800a14cc00286a10d321c6449f8ed307b207a4abf8cc514e500ee350869900d200ec38d406980d20ea46f1804d000a055c459406999ea001201dc32f0009001e000855314ce29941a98a62800b04540bb80690d5e12a4002805f002e04740bb94e700d2) (ReplayFast.packedGroup 6 0x523cc5185ef318e05741d68b17043a2ebc7108831176e2ecc31b83d0823f030c08f816d0a0263445408a6d14e2298423686c90576488a0b6c16d07be0574a43846d0a0263440098267172e1aec15d8b4e84cf0574a43846d04ce1b2415d426790621fcc0ae8183875a004cc688adb01363384133818316b10f7e2808b8b02ba0eb427e8833115e20c43f9862500262b8c5dc809b0c421b6c1e694950852493458b416d8a022e6c5de815d0a020f7c088816d15e50f7e00998d11fce20c43f983ad15ba026c3108ce10d0e060c5bd42bb852e51320c1c625232e1b440eb83031a9e389423f8182856f165449841d7a42a5bf4b93416d813637320a8ca6d244629c208fc0c30a0205b41ef81630026054408f8b9682a305442148bb708da4744576415182c6184c1f1811f80260fb439c830f0e6e32b415b82bb03ae048408f8da5004a008c37f97272f0605421f6d6d5037d0f8e1d68429002605745dc8fe710621fcc1e6809b15dd05b6280816d07bf2a045368a7b0c660bdc36d921714e10bde0098a7c82db14040b683df172a004c3198b9705ee2e2a1efc16d0a960f7c1f1882f10662064457801317d62edc1f6863f174e143ca2c8bc487db004cc7f8bea87bf0f7cc31846322c50f7e0098bb908da2bbc1208ba90a1e332c5e3416d97362fbc2a583ed02ba0eb427e882f101a2ef423683df17962bcc287816d23a10fb60098bf287c70eb4911945f09f90f7e9e78d7117c2628c5b041d383a609ea1ecd39f1191075e15b8b05037d06ae5598a9911c22b22046c08d1045030e06180270a62148c28583c1088211541f1904f229a39e40a180cf03561e64953809f2d1e01ec05e8ee8800300040eb415f8002057a02bc00100ad0f2e0008d02876f000420442bd80020af2073c00101cd00a60008028874b0004be443978002548213bc00104ed0e4e000874c81230004048414b8002052a12bc00104ad0dee0008666854b0004152437780025d021afc00131c90c360008a2884df000413742b580025aca12dc00104b5098e00091c484770004a8f422f80022462112c001110903f600080fc83770004305408180021aca005c59f0c62154430983ad106220bc3f9885510be226c43e83cd2f4e4b043318081045206ec2398471001506e630898928187009c29898f4804f030c53f82250186142c2a585130a2229c453789870c22009cc378a7a804f29740dc8367045e1bd432696e90b26009c01181c508f208e48d4422f86be29ca112c0c314fe030c1128a7108da2a049f98a7c844b030c285854b14e211b454082250c4e61bcacc822f0a1e0c5c537980d0dc629e2117c1c902ad0896112850f14f6184490f8a6e844b55f453941578002189c2908157076a5acc32492c5044a559c522856d0ae5055e00086270a420c343248a452589030e0ab854b0186098c289815d047620d43cb882f103220c43fe851117920ad4237822f063a466c8c386d9024a126c1afc36914f10ad66108c1b252a3052131c54b0a26057411d88350f2e20bc40c88310ffa14448d08bab045f05745929429179211bc18a94be8187055c2a585110a260574061822f13ea20cc4508c9d0daa2bbc572929515c508be5ce81e997524a545cf40c382ae152c28994512342058c0618dee82af07a40ae822f02ae152c287823b106622bc936423b93ea521c60a422f847607a40ab850b0a96143c15a822f30de05741318833115e1b9ca2d94951665098e4fa9487182508ee0f481570a16152c1af947702ba098c420849930de0ddca438833114222bc11d945b0fad0dde1bd87d706ed0dee0ae863f242627d21bbcc11111a2caa18dc1e1031507a60f48bf4859f189cacc41e982ae152c28781e9059e317457942cf82ba0b3c60b89f51066228436a8af883d3055ca3b835f02ba07a424c831b290e20cc45091f3287a2dea0f4c15d03d21b04a438833114254c4a1e8b8483d330fc30881e8863707a430b8c3283d3057460b8b7113ea473c9dd41578a1607a40ab42bf910e1c1215ac22f056a2faa0abc54b02ae0afc290831b02ba0ddc6148c5518a2521c36d986f1066612459f437782ba0fec3728e21106622bca4a884130de200c94a8b3a863718cc0ae89951852315417bc6db2f2d0afe15a815d045e2facc3782f718ba2bf415f8ad685ef2ce461382bf8636277a0abc2bf02ae250462b42bf859e0afc41988a10daa2c2457f929515f10b3e35b86c1188507a6000850b0a9614840f4862703924b143249599148a0c3215fc15d290e388461541e983d20bdc15f82cf0c662fb217bd46517ea0b3c319863918e10b3e0ae8319132e2f2215fcc57188a2e1c23782970dda0574364968909f6205c4178d4b2eee31bc9ec8c7883d30afc0f48bef28421b9ca1885dd176d07a6a328b3d03d22fba15fc2b5059e352415f42cf88de0ad415fc15d09f620cc4508bbd295a2bca15ac6110c66057434142b1a8de1cb213ec3ab122e10b43f687f7080509ee19387128493000432485f70c120922133c09b07bd092613d8420848704940f08f8e846326b4527422f8db61adc8b3920c8427000410f974d072508461858aee83ff1adca98889d109218c42cf848f12bd07ce36e81da83df057471089f509fa0eb45fb40c399ae030c62941e9978a29e40ae8639132d078e00080df072d076e318986483a3))))) (q (q (q (ReplayFast.packedGroup 6 0x8740f0863d024a12a43da87cf28fa2d7c07783d886370b8c37a8a79234a1d441938323063a0cac189834f0636465c2e783df12ce147c5ed43df88560f7c3e0431b84fe2fc45928bed0636167c0578252869f0b8c37b831d01fe04b2171c323063a0cac13f831309de11c424291df27ee29e4171919717e22c945f68bab016231ea171c48527ee29e43aa85ef23be0c4c195831d064613bc2388cd704fe0d3c171948f0a8a4bfc096851b098615542a9842513311556191920501ee5d340ee455396462f745f58ba9016250ea212c6eb0aa6109458a93ad174d10963758551084a2d6ca188a3e8aa72ecc5db98ab1739146e08f82410a3515160a6811f133e146e2e98998869f29e45928bab069e313a242c4ef0a36121228fc59f0b2e2f7228dc75319ae1c9c07b81630a2f0c8c1958cbf00020772242c4ef06260cac18e832308e2335c28b8a7f090a077228bc0ff25fd12160728bed164a2fc44c680ff15e2203c4a4874b090911c6925889508e2145cc4d811f246e32fc53f4517817229fa238d24b0c8e610423880b901ed13be195831d09de29e49fb864d09ee13ee0b18c5289ef475c06f80bb0832007cadb44ef86460c7419585790dd613bc5928b23232e2c742cc84f71642173c3e1811323ae4ca498c8b19001a2c6c264980e89ef465c58e864731a261042388ad5161a186c58b81cd05e21d7c2b144ef83c215e48d2831d065609fc189831b015e044c8eb825323be165420c901f0e66136e0c28fde899b0c7419580450086011c5988a790636249a25dcad5052e1bac18385dd162d0e5e9668396818714cc29780c289530cdc19e83132521123e02292d68917100c3fe975e88fb0034a284479823e1512159c46d056511c664a811e86e74d7c2808453317a1b444a3974b0cfe1914b3b83a30042175403780a6856f1b6ca528281a99a4bd20b7c6250e4a4d7c28098bd0da20ddc4a3416d82da29e446381af035a18942de837300d105b631280f7002608e453e8a8114e229b4af686dd249a611c52e4069802603dc0b78a73047229f4538935f14da01a49e78a7680d308e49af8a6d002629f48cb98a30606298414b82f100d103de15b816d0dea466c52e91870626193407b801314fa29ec5398a4f0c2a0a0410e847114de557453a84c916fe206ca154471949e05b415b8a7301ee29ec0098a7d0dea466c52e91870626519c3da881928b229c215bc16d0dea466c52e918706264fdc07b93290a2229ec5378a75085e1ee452741838aa21ba455a887882db03dc0098a7d14f229ec538816d05461d7c9d68a9d14ba221c99c8815285629ca0b6ca79002629f453886bb01ee29ec11c8a4f0c2a167c318935f14da11b41d6818314ba28d49a6816d14e5060e0f0868a801714bc299800a81ef060cc6886250c8e004c11c8a7d14c229e439e829705e21bd48c38a4f0606466c07b832314ee0adc33c4183802611c415196f73136060c53644738c4a466c92693490d2a14c4c1144718a461544c688013047229f45308a7130461b7414b86bd05e21d7c28297750ae2222441787071f9616549298a6e88c718941459881063a4d2492696b5095911562a785a510c110fe284900e842308445f8443da9e625aa211c245216905be0b78ab30dbe2b42210c0830de60be4a29871b09ce25d2118c23114fd103626f84e313dd102635b92f087fb058c5a0901287e705343f184f3308a0ea42fe43ed8a5e047a1f1c16310250f7e19b811306790c7e18f811e87b30f6422543d18902117a028c46b2856014440b85e527090f3e5e28ba7079e29e21cdc11f09c20c7e297942702c6112a15dc11f0a5e14ec27484eb13de1a0438b833b2dce0aecc37831e85771ca428541d3a8aa2eba07dc0fb0892116c22c81d319a9099e2ca8c80844b0dd49fe92e1083e17d4036822484834b841cc96a126025ff2109c6e128f907a66a1833c82db29ec5388a7d14f244cc5374069a446131c034882e823f030c280816d14da030c08f800b02da626c0c1ca7114e6004ca588a7c82db030c08f800b02da1404c4d8b8b171a004c94a8b9682db030c08f800b02da05747f3882f101a20c43f9989b0a026344009818313aa0aea0b6c6250c8e626c0b185010e4a2ebcc68801302ba11bc7108b5315c60e945dc882f0136321c48f400b8a0205b4536816d14e211b453d88c1118a004c53e86bb03d229dcc518a61052e0bc4370821314de488c216800b186a29e49e28a5c842755741e48a3514f20c4cb6c8a5c83d31694461416d8a02099c0f482670a02058c0b6815d013618841d6821308da3f9c41887f3079a10a42a585131bba2d6c1208b50842705745db8213269a28d45d78d2f1739084e5db8621075a084c58b955d043a0a0418a839a84cf099c2808ade84cf14040b1826685772bbc56d8d7115c9099e0b68ae302ba3f9c417846d00262b6c577811105e2247c66494611a1d084e1d68bb7162e2e7431b80b1262e27d20b6c16d15be07a65c58013172e07a494a934d171907a60ae8b13172a2e5c18a821d05024a54bb08b8d26522e220b6c15d02da3f9c41887f3075a084c310809b19c20f34214854b0a26144400998a303d210b45ed4213a91e63240ae801331462ba46238aef098e2b920b6c16d15c6057404d80830e4a4d24187831d066e084c0a58e1d1c460634707416d95c6) (ReplayFast.packedGroup 6 0xfec20e85f50c120ed48b689350a06450c864913722523f0456585a701b20dac01887e90fd64a9c05281f100b204cc09b8f6121c60becb9c40a589ce0134272804301b62ddc6318e7701ba25c405240a38cae19448e340819d6e0b7c74a406789c214442a3404f8066404a01bc9c1046100a611d882c80234ca4289800d0215003e1938323063a0cac18980290026003c00880ff009e00dcaad839b23ae019c2708093025a2f145908aed16b62e9c09283070da5019e0f4854c806f263413f806723ae2794040803715aa2b9c89e8ae0806f02040518b1b176200dc5d040a38c22028c1838b5113ce2c343d9946681474b8c882889505b102065908aed16b6507c5d34067a652019c5768bc516b650c4183861f0dda1b0c23782b080cf1bbc13f8066809f003c18e80ff0052004c3778327065609fc1898b2515e22fb430a821d01022f5405193291792003438e87130d9a16540278bba814700a4009831306560c7400780ff17da2bc430a8b25043a02045ea898d23ae279489e8baa81032c9413f955b23ae2eac040810b012713840064081816214440968bc90bda04946554067801a1c7438986b50d9a1654033859504fe2eec0408b1680cf019c58c8bc9010318dc8fd40678dda0494235804f17aa2d5c5e68611052e153c6a9887b0eee22743e6882505d65bd41a8404fa85a206c40b885f0ec60d5c5928bdf0c6e33ea01bc21d2719004601483270dde020c38d9451001e0c7407f859506460cac13f8313009e0b340088295121629e401b800d164232bc5e2403780264ca401b92c1164a2c8458b86c1014500de42888590ec61da401b8b2516420d5c58b403783c200da027c6ef0e4e098a01bc63d04a612a410e80b115c1003e01486ef099a0c9c191831d06560a44147819b006e003c041945114821c6c0a98974806f27cc08f81e913ed003e266802903364c34195831d06460c9c0078a79234a0a3c14880130e4e013c38985cb0102335c01b9329161e0d240338378806f00dc5868b5716aa2d4c0f08125098a3e4a040c29100521334193871312ea1bbc38e832b02b600a419387130b2a1bbc38e832b063a0c8c266800f14f2191c00987270626048c04092370a2e08e2040c27f2652020414b82ed09762c92040cb0d189e2d42027c01316ee509c01b8b0d16ae2d5456d8b5303c218f410e942d103e12a201bc037009e0c1c5928bdf179207840e681251f09013e14b86eb0aa22b545728ae3136211acc7c87cc806f3e1c01b81cd15aa090c572403789222f040928f8e801f1bbcb73828f0522191c00985b92e8a13dcb4d8a0b04ba2ddca13800f2dfa140c4784029864e0c8c18e832b0e4e013c323802914f24fdc37a84f701025dcc2c985bb018210540af809318a600dc09740c18dea191c2c993f709ee12cc27d40818dea191c9fb84f70e4e09740e2801f0046030405c816918a61d1c11c808081831bd432393f709ee08bc27d40678f62057a014c04f05220c7419580c1313600a458c812500ce0f64a13810a80cf0c7458c857906460cac3a88513045e2c540d38369242a0dfc7da4029818215e48d28551009e191c17184cd063a1c9c13f831303c2429c28991d70052019a060c579234a0b8c191831d01822c8c5778a7d03c20c2c84f40c1818215e48d2804f05c60c9c191831d065605fc0f0863d203e425c17881bf043a12a43da91e125821bfc852942703163e5408984da837f2b9456d812501de3e520bfcb1b15aa2c6430f817f162a1f2c99a859524a62c4a0bfcb2f163103062a8804f0c8e0b8c266831d06561c9c13f83132652558c8eb80b900ce2974014c579234a0c9c19581e1212e4bac75b818b05e202c466b802916a2188c008406796462bbc5d4821d0c3e17b2027c2e3063a09fc02791a514f2019c060410b823e151a060d0a703c22c8c59086b70b3e028e31891fa80cf013c53c91a506560c74193898d01fe499c033932923ae028c44a84b325fe09da051c1a70f8610c40c592150af60b7c1bc8fb480cf0b8c195831d06460c9c02791a50ea2263403380ff14f204b427a8c830182028c0bf81132c225bb420c883f037e212cc07810b090625840f88525130a2cd20bfc29914f1028e8eb829880cf499c53c85110a2608bc8eb837d014605fc006806682ff05fc53c427784ee374a14cc18b03c22c8c59081ff163109de9758a490af6078486c86ff164508be3938511063e48dc0978cbf047208ea0bfcb21174e240c5e240a394f22c8c6778ba903c202c4759406788621f0c37f8dd2809f0cac18e8323064e4fdc32686f509ee013cbf0977304ba008c3d380a2809f0cac18e8323064e0b8c02786f50c9a4fdc27b898d01fe5ae40bf86f50c9a4fdc394859308a2314c033894b05b210c40c58c8311260d9416f85251f79019e90a851100cd05fe12e8023024e028eb7e8c52809f05fc16582990592335c39386f5045e0824bb9864d0b260e74b6d821701060a7c9fb84f7009e5ae413b856705b210c40c58c8305be3a547c58faf1c36272411a817b00fa028a13bc577068609da0bfc2092ee61bd43268593073a5b6c10b93f709ee05fc2b4804f057a31843dd42bd81061bd439382bd01fa335c1a5827784ee314a104c20908790b8e17186f514f21bdc3a886d90d2a0c9c191831d06560c4c18d82910e7a2bc45f88b251792)) (q (ReplayFast.packedGroup 6 0x1074a3985f502d105ee7a9869b293e03ecace866f02d34cf427840fb8d521a6ca4f922b0c9e5e0c4e983b50c56109c0dd826901f500c634d8031083d02dea4f83a92456083437c864f2f5a13849ac84e3293a111c03c841d083e263c2fa80b7126653cc34d857682cf1694ab6415f8dda361a0adc635075610b4201414b8c7e02c424541478ada092209ec3a51c5504ee29983ec826f20c44568ca909f104d60a080d5147501be06e80e9089a19240378071028e0dd446d412f840208143304127a06e31dc7fc41038e4a189418640c5a82252dc37b823a805300a425594268103052466b812705360b32023c8dd018a020475f8045008e0c84488404781023afc0228e95018a3aac6fb80471d6e3b0c0bd82e71d920c9c05e8233116d03166fb80811d7e011c00b80c51d0a4df416182c11d623b0c11a8333065202f4139824511f503160408ebf008e0cbc19983291d8602f4139817d048a22ea040c047008a020205ec0bd204603147cc810302c624bc7f18193216a0ca485581372196037401e8d81247e0c945038d4d2a3a04b48598f2f218a39448618347055200b41798391219a2dcc23d858d04da06f49e1412d88220dea062c103018a430c0758978818b040c4bc80c5064a42d40828fe301ba065475d40c5820a3f8c66b8f2f0292068408190b3025e213c855813d11321e143f38127296e008c24690cb0966129c85f90c500820e1ca0c81b1247e031406e812d16e60dbcb3e847a825f0cd485981051fc63604097814b219504be66b8f2f02e608e2096c3fb0bb6432cb4a84b31149041608094108207040c05e90228207432c29990c8817b068405e81631229038620c84a30be502f686581a1017a038466b894d29661e22070c0e102c63f8a070c15f01c212cc85f84b5091a02f40c381891d7642d49ca810502b6061c75d90c5070e01046c0810d2192040c0d48525025a1c7a081d0c5070e432407a810d026a3604b168103025b42ec07c90c2820b42ac0f8847b040a16340de81eb04da43342c295b68207035c016921081f31044298839f06f5038609780bd82be431409a81a1004a007407880f9020225347f1818703123aec85a813b017a106c2088419218642fc292804101c255fc0968f2f218a360403a806d017609b4135847b2c7624d485d40e1a18a0e441fd80f91e5e03c40128d81091a12d4287962d0476094485d8bd308721b348df40bd82023f8c0c38ebb034203e44a68f2f020a040c078801d004a057c8628d81017a01c403680e1218614941c8812d091a12d4b1690c92176047c1b089451331057e44a90ca8277031406b80bd0822430a09ac13502763e640adccd71e5d055e31b859f1a4261a2091d8c50e7903ee327922b037648a40e140e5835e06b403c40db8cea1532052d223105e203458f82ad12d9006e27086f30036214c34d8d0d0e26029433f845908b61dc2052c0db09c2006c38982150de6214c34d8d0d05fe047c50d80a481b7138400d87130666138400d867f0a72039200dc0130035014630e8a2d0e59006e00d94770621006e00d80190a1613840288a0d0a99014600c850b00a2138400d853901f5014627080490b9617342dc89c30a8e285c39040498892622a00dc01909321654270848f3136014402286f3009212f4234850f0b72006c4d989bf0dc61a4a00dc4e10032626c24c859500a201143798049097a11a42dc801b06264c6c4188833104a22bc91689eb2596286200dc4c109c2123c0228049161e14cc00d4051938e27e44618a268037010c0228329258e1cba00cc0c10036006422981c900a21bcc385806b01b614842a5406b8c4e19241bb92c480a3014422996a5004e01ac00d801908a60b3c0e480e3024614cc28781572e9626741e541578b86471c25289a1029221a2091c06b00a203962478a0c80d70144229806b018207240ab854b01b7006c00c81ad01c6172c2e692e880d7189c22982cf00a2150c2e8893d08a601442a180c10a41014600d80190b9a172c27580db0e22072401484e101820144b3f806b258a148446440518182006c00c85cd0b9613ac06d84e10986114c607852101ca276c4e68051139d03960248c2280cb011462940638dde003c4c9401bad4a01940728a0d0032170c4a396a508a6019407285330036303c0f2967704ca018c9638331144227046cb406383ca012402188d500c6233a072c453004d030637786471326003cc5e40658032170c4a38453059e072426184e10e1614f4152852f249606dc209986f2d4a00642e1859508a60b3c52e80c10576019446c88e3119e23dc34881d881832b4c5588a9713362b1a032c8f311b2238c46f88d5119e1afc0c14027804e1532031c8d71cfa11fc770406194f22ebc4b48b9c80330194506985508a617f400c83f500be018403192f280cb615422985fd00320fd42a684eb09d2019403092f280cb615422980190a9a13a42fe83f50c4e0fbc07289f3041e5b441b0802125f9006600c84530181006622986270cee615427584e90a5e14f41488681051e048c021801b00320794979951906c201940ea8cb70646059c0b5412389d213acc2a86270cee085438a92f32a321a0417c801b00322da4b4640c1b0aa0304b52802681830ccc9ad40a58e260ccc2a640318942127c23a8477093a1aa427286f309ce234c02684e1091a) (q (ReplayFast.packedGroup 6 0x3dc9a480c30e4e015c8cb814d027902d624686550e4e1d6c05a800b1332015c26484bf21fe39c40ba900681df030c1e093b7063a03dc8c380b5080229e42e780ef029b16642cf8bda81df058c73a900d01363022061c05101862ea49a4851317a64c744178819285a2ee2061c0510dda030c5f88125027a11bc1d5896906d218ec2ca849b10361ff41ff83c7085225dc5f540c38e52016e028846f01861b7c02d83c101de2eac0928b79105e206424d8369027b4f1453c40ef80a24cd4061c05100b604945f88ba924b620cc450848d02c629f40ae80ee80b70f0402d80c281df4ceca4c8f750d860c0c0778b5c8187058c53e815d146a10fa02dc051027a058c02d80c2827b4cd402840c3891a29fc5ea812502ba25042898f71098652dc085405b80a2058c1e085230a121324246914b201e133ca1388eb2095014699c8bc701862efc5d78051179229cc9a4803300b6020c8cb873d17825f5c5e240c380a24d345e48baf269a1954393816314e611b40ae975310621fcc1d683c115ca026c6708bc10c5204f2028c051269a2f1c35b83c12676225c9218a3503de29ca028c05126722f1a028c6b72672466c5df86d92866227445088490ece01440d28a7280a326044be823f0a5614b426a84d3086610d493e8bc5051602f2024c0c31636012458c8a5d00a213244a040fb8a26596400790e8818703ec52e816302ba641c061901281f701bc041805100922c6436f98d131464d7c5908b17163a319c58940a5a6de5cea037cb0d014a012458c805100de2c542898b2701f620bc45598631642192458b93f524462c940b78b1281f72c5c40c804916325164028406f80922c6402883af14ba0574ad5882f101a2c5c6b88a5c80930124593806f16361444052d8f514b901be52e80a5164a0124593852300a21bec04a8b2100de2c5a04ac6f724966344019406f80a20124593932910562c52024c0a5164a01bc07d80510df6053458a8049012a014437d80a5164a03ec0a68b1500de012458d86250cb2014436d892512424edc39d8b1d0d6a2c5c23682b3260a030654682bf02f501263129885192e085c9db804903b65772037c0a5164a01bc58d8501162603ec0a68b150c4a325c2ca8b172446230c4198b1d115e0302037c0a5164a03ec52e80510a46053458a87250df6634401988b9248201bc0568a0702c623e207dc0fb029b2c5c72a805081f72c840528b25091a014458a80fb029a29e4bcd86f928ea0dd491581db16262c5c0f6976b046253ccc0c97db163905365908b1700a21aec2cf8231123a160416b980a81f701445908b1b029a167c07d414d96360144590848d2f36165407dc14d162d00c632687270df214541ba803112664b8407d8224814b08bc59380a5112e490c58b8fcb0475029602886b701490306c0b8c1e814b51a456a405196462c5c0288b2700262c9493688a90ec61f4c30f8ad480a3014458a93291632014458a955b16362c5c34b824480a31bbc1218b1b049205840608b1d16262c5c911892b0b5220cc0418b2511422c34052805084932c5cc18824316362c8404986ef0026514c5928b0d0c224eec52e4243962e3f2c41988a104862c841ab824580262c92121cb171f9620bc29183fb20c65b9c0b08b1d04962c4c31385190486416450785b9094609ea121cb1702c22c74362846d14f2189c3239063001e511433e8b0d08ae071211dd329162908c640286fb062608c459b875f10562c54329875d163208ec53c86f5092a20bc41e93ef1c4108ee37d8b37153a636c52e4231962e0c4c23683c9230e255c5498b1514f22c641b4859f110508bea238b16842b29bc7e58a7083db143c25b41eb8d9a1bc49e4890b10a65cf49f282fd021107a6239846283cb0eb4219835c83b30764aaf8a8103b629bc2ef8a7083b7143c01841d994e2138c26f84c303b2626c02e81db03ca2a04370846d03d211243498a6e83d3192c33f924d0b061654306840914fd079652e81db03b2138c26f805d313629c454086db308e525453688a9258a486c7e58a6e83b7138453e41d989c229f453d8a7109c2076435d84c3047229fc53c86dd0b3e4d7c5278a6d0e021854ab9888f14ee215442f803b276e5dfc26e8b2d0a5e29bc52e8657008507662618c2f14f100c61ba8030839f14f41cd41478d6e073a072c00f0cf901ae15a844300d6051c2b94015802a0392081c0150205071600a84208387005420641bf802a0bd20dec015109906de00a8a0c8353005465d41a7802a26f20cdc0151225062e00a868082c300540cd40df802a289203cc0151425019600a89fa80bf00544f9405d802a27ba023c01500f1011600a8770808718c42cf81db2b02197a00bc9ed10e10056963805f00ba00540d88064802b037c0238533002e0054021804502c223d2023c015002e058402341898a6e14f48a84183854a0b320bfc647037505ee12a852682d30fec232414db0c61b6c1404047808601140238fc50322404a06fd2c700cb010c03240b78c3a62bc3e940318df2193c915949f2f5a08341d4803109c602dc22380792532107406f890e806300c4c41814d293e5b74327949f245608340189883029a1c440b481ed150600a20b4c41d0c0a0d7a018d49f075248ac10686f90c9e5eb40b496dd00f216e42508031088a07b4b5b88c882d3128434d864f02f6) (ReplayFast.packedGroup 6 0x3e4b67878b300653c47f840eda1a63d0c01691010aca03b48839829040a1dbca51885d30065f9c244855b0cb216ca07ac0b719ae129c25990f9205e12d403e80f525c657448818ec32d7e061c7f840f59e8644041c3848d220603d4c0183e90203301c08f899881eb58b407880f529663fc205bc4a7205e02dc97193971fe2061c9ca8ec3003a5a1a05bc07d094e02ce881809d823e29d204cc0d7019e032487d8e612ba23b0a03eccd7071e303463040758722043ca7790fa80db3b0c81790d3017a061c16c91051fe201f484f8247020258c4880802b1d860b14100902f0282035497f87a700ea01b487c8387016e0a14059852325c619640b4407d820258c4880902f017a01f404c802b0402035497f87a721f226ac05b877b0a464b8cb47809d078215f44e992b52379016609c849321ee441c1c4802b007a06e485981e306b212c43ee87d90fce0db41b585790af6168c1fd909f038e01620f1c03d220e43dc2498139037242cc26183890056078c3f3882109b260a42d58761019e0ccc81741e3837242cc1c4802b06da0dac2bc857b0b3216741fd909f2946071eb0e80c71d8506e61c4802b01a2080c3b6876129461f7c3f383590b320db20d5c0d70192440c87d96091d85056e86981f7040a427c0e3910682af0104162961f21f1052e14d82ca821f0e1c1c690f9068643da084c77d29e1041e1a0838306a902de02083870269025e1db810f2dda10441f081e280ab29bc0f4815700aa025c91081ed14de07a40ab8055012e2b4435b933b266625ec44f8ab31592217c37c8a5b0a521de452e409795a618d456786db242e2a9a02ac1e914de015404b9221154d025e04b83c103d21434112409794de025c37981ed09c20f0432c81ef1bca08c202ac0970de6055c0f48a6f03da2b4c5548055159202dc7fd8ac0816f2b4c55486cd020e16dc55c80b7044e0d341b3937680ab07a40ab8ad315521b04537809700aa4c8c55c40558aa251dc53582970dd6015204bc15703d229bc31a81ed02962b4c5548ab3191e2ae404b8a5d0162056c13e87fb06a6478456081ab020f242c2db82f903d5025e55486c115660eac0dc881b045e0ffc3fc87ef13462b04366823b020e1bc404b973d121616dc9e482f90211041e0838ab284774f94083c107159108be1d5836706d22b249f286d704ce2b020dcc3ab0fe61ff44d183ff15820d9c1b493e51591052e53781e9075607b4117814b14ba47a453783ab0c6a07b40dc422f845e2ac20dcc8ad11521ff442f876307fe06e49dc83670b2a1b5c548422f87564bec605814b115a2b1c6858a5c844f0eac31a861307fe1fe43fb87ef0ec621b41e687310cca08cc52d415783d20f0428581ed07821964113815703d208bc56786ef154e1c9c53781ed012608c631a8613078219648a198a904c6604c1a697e72d4e1b343fa871910ee55da117d40902ae2a9453781ed2286468452e932f2625055e0f48a6f03da1bec117815710560a8a0abc1ed14de07a4117861302ae1444006914b098e261c558415783da29bc0f4822f26924fdc52e86132812055c563422f954e1adc4bd933b15420fdc44f41e981ee076e0098a7d03b607b41e0865903d208a40f7c1ef02764512114c2390e7d07a653783ab0c6a07b40f4835d106222b45fc8b4109f907a639481e914de08a454f897f158108a6beb978115523374436422788ba450a0edc23903da0f0432c81db08ba03dc28e914483b707b40ed8739027619641e09145180657b408f41db802629bc31a81ed061e4edc53e8a4f14c2076c53b42258cb211740f6914283df1174601806a83db10b453741e99a3a2ada0f2c001081e09620edc6bd02df16940e6887480d714fc08f402f8ab6076c01a8a8102ba01ac017803328d900be2ad81db006a2a040ae806b02c619641e0845303d20794280816f240a0dcc4a38fff2e9651c4986832d0cd60cc4616856d1d3600bc2d685e91fa62d347fe80c907b507a6b8d813b0bc507960ed803508a6009c5408b0b02ba058c0f28efd02763bfa035c1630032004c28381c900d6402a0f2cbbd02223b1c15c8b66804f530caf58026806b2fbc01a8b61177a11b42a78af300262fcc68d8923108900d65b08bbd17de2d045fa860f08da2bcc5859173198600d444e85950b2e0ebc53c8bad293e352c5e541db97362ef40ed87e115e5076e5198b6482f70eb410e862123b10536091813b308104de0f28136825f332c2d2860f0a9e18ccc3196df11ce2fa4456838d028a209442f889b09ae158432f8cfd025e209c21b8227121a37e209ec1d900d101ae035851c81832fac55188e911ca1b6c26589a50d7611b406082b281df1aec35e86b916d5030ea6195eb023d005e2d280172a8502d611497aa80b72ba40098d1d14a2295ca968a5480a30144aad805a80a346845f680511732006402dc05b17a9014602480b517da5b9c0b0851100a102d65d580b117da2f2437681250b1e240202dcbed02c22f7c37789930c8e4684007805b17564ca49628bc9173211bc98e882f1032352ca158b5f0986514202dc0490a460fec5dd80511f9663a4c1f883080af00cc530400ba342002a028cbab17aa2f7c1258bba8017016c1e0800b063a461c0f4400b81de0144005934880a303bc0618051078204f4393831d269203dc02b918702c6465c2e780b4827b)))) (q (q (ReplayFast.packedGroup 6 0x443c37f91148167027c5ae40a382c6350204fc2a70555025e5348b5d14d654cc5334087806e009203ac1630e860f4c10b802500ea344c37f846680f7630c09d96f880cb399c0be8f4a808f058c023832b00ca00d403d407d90b6329a03dc85b2225011e19583330662020401a804680cb0cac03d83310666020401a81ad01d2019408d801d017609c2032c07b00ca0cc409d8d4080f70194198813b035a1e84b6283ea80cb0ccc198808102c600d41958065168a29740d08a810dce525413888af015e52d43ca850f033a04945394065806a0cac023c3c923ae09c2020c05514d900d61988025035a019401a828706660cc4023804100fa01ec145827f320e29ec5278a7f142229b400581a30c664ee40cc8de1113e08b44a7407d889e18ac1ad83ef07f2022cb364041806a0a1c1998331035a011c03d832b0516019413f813b0a7a4d1c03e80530082021c1088c9314961b6c31980bf15e2185418c87f0810f171c389407d86620094195813b268e00d41438333066206b4023807b01060a2c032827f14f629640d1807d274a356c2ca8cfd10de1d8c0bb8a7e80fb142c03dc035050e06b41988333232e011a01ac28b035a0cc4195827f00b2465c90280132972014c03d813b268e30f403e8087006a2b02043c63314fa29c453b974f14d901f60b1812111f101ee0d6807986620164090920529721cfc1f5823880eb0c145ae406d9f463fb40c990ec80b300dc029c3310049011e520811b00465bac0a5404195da0c2c5f6403d86521c7201cc04d28c50096012802d00ea40ba016c0251b5200b476180cd018e032c87d8e612166441429c9103000219b40f2402daa3a009473080d321f636a488284110a7248fc1bd4025805a3b0c0128fa50322058c7f8402da20a025c2918039220236a40168381072204b487d402d812e00e403c90f900b243ec971816301ba00e488080251f4a124c0468f43026600b401e8ff100f60feca8e8e61013e011c03b83a30146441c05d801f00821d843f381e700a60dba020c04100d9011e04f8097007244040468f43004a3e9402380f3026600b401e817100fe584c059833f010d01ee06e8039220200947d2808d1e8660bca5a94e9004201ec7308d1700fa028c059804783e201b40aa8046816700b40fc9684814708fc0128fa5011a3d0c099802d007a0e8c88384ff21660ccc130825f077a43c202cc039220200947d28523011a36a420894e9025a39841cf83a73006016203cc097007200947d280a3205e4b8cb6780788147025c20c85231b5203746b68951305e58a473094b51fe2023c05183990259028e6d490fb2206027c05181bb07ce59aa04fc039004a3e940468f43026643dcc0183c50211025e04b80250166027c16c40b3a206441429980c8812f440c04b8b4314e9025e01c80b28083080c19990b28073025c01c902f0082148c0128fa5011a3d0c099802d007a0b640c2818d013e3fc48788113017a033c59a8039205e00947d281851fe202dc87d910505b20e141c590f901c243da067c1f503f6427c3d69078807300e404b409f811a54741574097804a3e94067902f030a3fc416c80972a3a440c283809f232e14145d292150e6a592cb0597e926b9033e09f80131afd032604f850701061b2c0194097812e357c81740978192025c7f840c99abe02de88296cf004a0b62046c08d004a3e940b18ff1016e03740c88ec2816f440c046879b2209028629f932481330f04282408d811a4414012809901420fb42a696cf05b1028604c95db0106440c04fc8cd0a0d02667f8902f012f00940c28fa4811b40bc0128fa52caa01e60c28ff08083035c02090fa80eb033c0d58e6080a715ec84f4041819e03240208e611d86110410f40419b52035406780c921663984761821f2bee0f541f2825a804b009488240398a7a440a012c89500a6009401c8e61018e034c0688ec321f642cc20887c90a720cac5b6851c804b0094730803980a6025c8814025811a434c8808145014202647f88053029200e487c84b300ea5a54ade802501e23d0ca7790fb008204241e290f702ae01b4b0940418056434c88081453006055cb0f806d2cd63b0c3b683c12d8100e60508ff100fe00ac04690d32202051404c805300820e1c03c89ab24ae1dbc3bd878b10ba027c1e080b719ae3d0cc0180392f4a440c83c829f0a6653941b182070ebe441c2ad909f0af616ba05bc08d21a644040a283870056010403c92570f1602847f894f119ae3d0a03cc0a11fe201fc04c808d21a6014c0a48201040a335c03690b3220e01f403c90fa81430414029409980a6335c7a18ff11a82345c04bc0e312e502360468ec300a60ca48788195020a3fc2046c05301ba25cc881407da1ee600c3c0405380a655fc0299237205e01f4291889525c6440c6d48ff1030e3b0c04b833c80fb225403e80b280db434c0fe80a080a740bc04c807d091a129c25984b5220243e40a18041070e335c7a1802d016e434c07a8e6100da04d48599103011a03b4029877281db0404c0140a182b641e2046cf4322020e1c6d483c1011a600c1ee83e707ae43ec0508ec304b6095a046c143011a135a036d101070e010481781431b52148c971910300da025c0768ec307820f74b4790f730061dec3ed810680db40bc880910325c6434c7a181431b5202f4036820112a6) (q (ReplayFast.packedGroup 6 0xfc0a995bd0f42046c72b958305b500fe010807500f90086148807501022bdcb6280010fa20a449ff974d014e0ee4313803f00ea00040408021002a02e429a81c307de582cab385d1127a148201fc72702fd000e0408075051e000401f815300ba069c1d083a90bfa0214001974c810b02040008075007e595451e40818002005403c80b900ea153422996d516e901f600097f680f3454403ac001002a01d4145829100f2335c1ec407980f20004145801500ea5b14b61807d0646318203ec001120901e6000801500ea01e40048cd70002005403a807902d60c8c1c7407980f20a2c14880bb23ae007c00e808f0206141a03cc001002a01d41458291023e070c03c832300fa0204004961101762f3c2f540818522335cb98967b03b901f603c83230002047c00a80752d8a59540bc40798002047c0e1853b002a01d4145816302d60fc41f991d680eb04ec05c406382c629840098033027657ac9db85370a72000405e8d4122860cbc06c8c652a3a52e4b3682c50c5a0dcc010808b07de59dc62c815d12ba402480a82f31fd101468a880c30a02058c6b3404d94c2013409d80c307c5013653081631b21011608f854c80730f04aa38035034200e401a81a116e900e6b8c8406806b00d40b1809b1812403a01ac3c10bce412a016c311010d008e0e486ef2342418c0b0802306520c940168049006a29dc11c8a4f090e01e45308237030500d601691a1006a012401c88512436458a01ac035005b191c00a98cb005900d6009865900a2468402481610b7200e453c885110ae216431e81e10ec61ffc3b48035008a2e4435f86d515bd0116009865900a246840248023036e418c37783130c8e058400a92c50c4e19f421480eb1a9a514c0228ba3006e4ab2022c0b123a900d601181b720c60ca4323801514da08e431384871abe19f2016c023036e418c19480150cfe1c4c24096492652067a011c0350026196402880231aa20054016833d2342012403186bf0876227c42a80390e2601340e940398b2a16e441d4023802a00b419e8023008a2e4ca28803909862e344a08a6c808b008c00a802d067a2b7c009865900a205845c886bf0a9e46840248075169e01e438984c3009a011203cc5950b72526c53c884510864b0203ad4510072130c022c085171900b601a80130cb20144011816105de0be40168b4f17262b7c4c88b90805b018c21d802d0089018e6a88161176501166a88b5313222b8a01ac015060604c40098036805b225c348829c8047005432386270cfa115cc6585cb008a0cf4377801924964b1400980230a310056031800105220a3c00a80350d5600b2003c013000d01aec4d809480cb1c9c062405f81de26ba02bc53b00d5014e19a8001066d011e3f282a0805b000400a8291051e00d40168bd8806b017c08f80db0e25005617c832d002900b61488013038a00b41968086805b004c000984b066e0a44011c1c50621005600980868007189c1f740018002053c00a9490800300041458075002a0cc4074832b036248fc6a68003006a008c37d978324ce19440168daf221e0e4c3af806514e100d6198919700265b6a011c331004601e4043400381d200546a68001050e01d4198833306561c4c05b8003232e008e029821114f9000e3b58a410165000603a8035002a0cc407483330656000c8cb8013036248fca0c8d4d02920324041899900025e0c05b804716ba33a44e8400180260cc48cb801506660cacc20876b013e2d7405b8adb0c4a1c94335800100ae371c733893b21d608d483d400380ea0ccc19590d7066200940248075006a0cc4199832b00fa0aa45af82a900462d848c38003286a29e2011c2a903421b9c93688a9115e1d8c3ca80232142031c16f81e1296e067453c922b01622d42011c27f03be53cc38791cb20fe008c0d985e1043a50443e995231f5a1e3408b407d84120204063407986620ccc65b819b144101d60748333065601d403c807d012e504400e80bb212e3afc1268048812f0cac199807500f201f46dc8f9e80fb000c8c3885a80f30cc4012807506620ccc03c808100f901e603a8035066601e4156906d040e4ac484b802305ce50447cf407986660cc403c807d9f3e0b9c84b825f032e3afa03ac3330662016401a8053055201e414582dd002a01d499c91a123361a941668b5d16ae2d6c5aa800d25cd01d602c8053006a0aa403a833306620b3403c82dd00fa4ebc70d817d080901f61998331006a014c154805900f20b74199832b19f2097c1384079a96e020499c807586322d8202cc315009100d601a801501d225e201ac32b006a3d2a023d19700260b4c05940359dea0ccc3ce4015802a04ec0d6804700f1005600a8013008e016200ad151065614f405f801500ea48ec0d68047024200d419883330656216c04f80b716b901d600a853d035a011c090803506620ccc195827f010e465c902807b2e9a216c03a809f012d0056023807d002a6404a084015841e005401a853d008e12e41b881d523ae5bf4066407d806a53cc199832b296e032ca5a83c900f9032e06596fd296e033619582708197011c95840c986621cf41e94007a32e001a05fc331004a02fc0748217006a0a4c10b8015035a011c090803506620cac2e2930d10b600dc902974d1161031e6508fac817f00d40748217065648ec14940b7a1ae) (ReplayFast.packedGroup 6 0x29da01ac01300be003c020812f153d0016538852314c20f0453b8a4f14f60734236816d000a130c04e402f94c218940178abd15461f8452a402f8bde010453083c100d2143c1a28a7114ee293c2d28353039a01b4896400f801e001c540400f800e0ff4007802f00262664019c13b0071003e00798d10026148c0b180071682013a007c00f000e2bca007c02f0072001c04d800f08662d040b19003195a38aa007cbef000f001c017803301ed001e017803501060c3cc6898a3291e551c02b85ef027603dc03d98c727ee003c0b18007006e00ee0ae8bfc806f0eb4612815d2ea620c43f98bdb176e33845764035805e004c0228059001e058c07b803902764fdc035805700ba00bc1e0805901ee00e409d806b006a1bdc02b93f702c6003c02280130e4a1cdc192811f09be00a451c803b0776057401b406b801e1894323814d2a1e0c9408f405da32e05742e7803797fa2f6a01ac02f0782016407b803902764fdc06181630082004c01a811f001a2c0c57a8b5b015a1a141154035805e00e41e08041002606b429e8037064a52e48cb80350b9e60a202cc02f0026255c07b803902764d2491d805d00a2047cb9b833a808b01144ab802f0782004c07b803902c604ec061840b269248ec02c805d8002263407f84f3023d01662ad9187027648ec2e78057082d01162ad802f0082004c00780f702c600e409d80c327ee0164022988500ae173c5fd8c89176e52c45e24059805e0f0407b803902764fdc06181630ab6004c035924700ae173c02c811f031e130c0ae8c47176d01662f780130b9e00bc01c813b078201040d6853d006e0c94c14916d072a504400e966f0069011601780f7007204ec9fb8013001e156c0208045023e00dc192814d0b9e4db2022d3f70dc2130c29d800d15ea0f441e74033813200e2017c02f0066011402c80f700e603dc009816300b70574027405981ee0114020801317222d3c8cb830315be2e4c1788b8b12521f143e387b7102235c45c6806b26524ce45ca8b8900920164a334045b14655045c84033805e2f845cd86d126be628c5408163168201040098bd7006606947ea813f177a1d7c802402f80ba2e6c017804500b62fba017d8b5005d01160208bd7005e0c3c5de875f08da1b84022405d80ba01bcc688b950082021456f948f0c1a021c9949339171234cc10d80490c6a087422a408780ba01bc0208085171e2e34264846f268a03da042d48f0bde0104c6380f717164a545c6406f80ba021402086b90a9e2e4c370806f12ae461c1e48b8d14f22e2423794fb076501be5a782f10dc22e4c35c854f06260c74037893914f2557c5c6812508de51fc109408581ee01745a78041002600cc5c993f7269201641788a791272012202ec55b0082004caa0805d01ee021401993f7266e29e2042c0f700e71404c83405d81ee000c32385830c4a19e41d398d100261c94b7b803327ee048c91d85d502c60c9403980e70381016ec68802e808b169435c92f50c861ef444482950396202cbc982d080830bdc02080132a8205740b199070a02013a020c01314fa01140098b9700260eb45dc815d1fce20c43f9804131462bbc6708bdc8083004c5dc803902ba058c09d8b5d01860102022c0130a0a29f401c8b968083044477f403f8c9600fa00ac0850df60054041954722da4cac2f785f50c4a011408f81d902b2551c02b813b0b1610740208a7a808b60ec00ac087008a09fc53086bd232e1bec177805b002a18e4319811915862f44a4f8068802b022c90291970db61bec0448aa3151618641a9805d0b2a00541d68e55243a2a54a4f8aac811748148cb86db0df62af454f8a890c66184c02a956d0b2a0054a4f80a5155502262d283c280b7011413f8a61232e0bbc02d86bd0db6022404586330b42059a045ca8b154629543a795371305022637d8a750db62af454f8a890c661684ab681b500aa1654c478014808b011402dc2392655011604286fb01160ce418980450112465c02d8df10af9022e0228a75017a022453086bd05de1894c20808b195a08f437e8a5281170bbc33e867f0c5e16543814045808a015c1144045810a04f40224089a32e566a043c2390e7902163a2807c810329dc48d8a7a80fb01e41978025000202f41948a4f0466399cb3693af2a3a00749ca827080f30c645404075822a049a036d55321050176a9d93b2809716540a3403782aa00da01fc223012209bc13c403782c6012ca8e804b01c601e40d4805d037e01d4127832f065212bc01f8957010a029ca5c8037003a5d2c095853300d900fe0008329010209cc03a807d007d020602580e300f201741278549060216fcadf407d8112108c6bc407980ea012c03c805d065e12bc000807d065e0094a308080810b5c141444081951e32140b98bfc80fb038c05080df0152007408e8d4080f3012c257800100f26154a5c4079809612bc0db83b080eb012c03a84ae809700fc025803680bb058ca0c805d00eb0cbc025920529710176197808680970cbc000801305120c04c389419041608649028121004a012c02e8c89168d01768cb80a108c21cfc01a86952c81012ec2080a1031500d600081a1187a173c6448d13014200d4025403f865e0092010d0e7004a0aa47b2401591fe57645f5400385160a3c00a800100ea02040018323065a008403c80b90386))) (q (ReplayFast.packedGroup 6 0x1b8401986b714de08e49918a7b0c4e29c410a936505aa11b4417888914ee20340c0402d8066511c5384019803229f4014c6db0ad600ca013ca7b14ea114c313802d001d00869948a72803f020c014400f8042003c9a3918707921c9c1458049095a00bc29c803f2d0e059413a801f2b7d008600786552e0a461c4ab83c9009e014401d8035008200842cf8026806b29e401a91330071014630880511772261c5d4405194f218442cf806125de261c5cf404f97d629e45d38bc5092e2eda024c00f0caa461c1e4807100ee275c4c4402f801e1954b8291870cfa117c33f820d04e9003e4ab83c9001e04a49bc94b51935003e4ab8163001d005610e89d93175003e03a94b704e100160028b9b0dce00bc9f58b8a800b00145c68015172e1b7c0288b8f009e014c5c4805714f21bd49fb878f02760124058800f14d9015e1b4863b12064e1c024831d0519014e0278051171e00545cb80fb0a2655741e48a350892188c4d38a79062601245c88adf015e08744dc404f972a00545cb802f00a22e3c35b8005171a54c40ff889714f2490caae804e80a300545cb8005171a00bc35b8adf0e124e9ca34404fa4b62e2200ac02300a100160178015172e00140278b950a2a05845c48b910c2e016200ac053172a626c00a40538dee00bc30880572632014a02cc9871715015e01786110cb21adc37d8b8f26461cac5c4889f0f46215402480311a4501460028b94809f0014b738b94802b00540284005805e013c5c7861123420124002847d2652014e5c58987171100160178b4f0d8654bc0028b8926522e345c9815e809f013c0174051b20e29b2027cb8b009e1b044ad8b9a809f1844aad80930dde2e24a298b4f189a0c24536404da0263f140c88ee8808f08cc03f8282805b191c0724003800600b2022c00318bd010600182208077000c5e4403980062eaa01ac00317e100ce0018a7e805f000c5cc402780063102010c00318710056001850880270344680400780060054c6385ef0a224fdc994989b0dee1c9c00081ad064a0ca49708241000e63dc0138033072a533cbfe84ed059a4e940098025151e00bc47f80208067000c288932927ee005437b81ad25c2471cc63824131ee54640d7967b282100be001816300762a3a013c7230e262ed4a084015864a14f42a086f70e4e076400380a28027004c4cc8b5316ba1d7c236934514c1004e5ae801316c2626c288934927ee29e40018b5f009215bc5ad401396a6000c5ae947916bd003e0ae804502c63a6a003c003004e544c04180fc800b54c444f885f0ffa1844217958d11161ea2001c01500061d140034003800600bc02c80050082003c0278033002601340318050802711b45bc882f10662034457986300262f6a019c02f000a058c5c5815d0066404a009c11112da2e52001c02f000a003c02086db0026189492680030b0618bc0ae81d10e9222a490d9163290e2e2a017c0730009004e0078041002600bc2208453174e39545db402f8082004c0178b8b172a112472a8b88805f015c01c8004802710a402c804f0b4218cc020803500262ba45719127005e0d4c2208ade806b18cc2148b5316b200bc893844106a62d3a009c04f0852004c35a8633008219640b78bb305e2010436d804f06325e5c040402f8db611b42d2989310e221bc023921b1f962d42009c05700b2004caed918f30464d7c01a81212bd662a42088c528027004c2a0805726be5b54bfb802e8027013c9af97e700ae604cc11801300b2013c5de990700a50166aa38059027663d202cd8b5005d00fe1db932f007e5a1a029ca6514a62a7c55284d11545013e8cb830f276e030c09d85010da218a400281d731be02ac47c4045a6f260da01bc00b009100d6a6180c32bd6151a00bc507002b00140b1983b0026016a002c041001e1b6c0098005002e2974320802f006e00d45308083061e4d7c53a80c1008a29dc18b8a710e92005445540458b4a0c5c15b8a70806f63445308035801e005c52e8641008200dc5384017800a29b4538800f002e00d453d40178082003c00b8a750db66204c2e859514de29c497a94cd17f100d6020803514c218cc01bc6bd05d100d6020800f002e29d400286db002663440608a7130c61d7c23688ab2dbe627c53b402f800a29b200bc00514da08e49af40058472001200ac6290082003c36d875f25365ee4177810d0f75001600286290082003c36d801531a2298435e83ad002e293c3108d8514ba6204145924d0b6a02f42148a790c7249ac45687f3016a226a00bc68d0d1e4e8a00ac005002a29d40078a7b075a18cc09b4015800a18a4020800f0db64edc00a8a7114f618cc90b401580ae559c9268a5d14e2293c53c817b244500160078745000a076c53d98d114c229dc39e83030082003c527926d19e60b82002c00f0082004c002830f31a2005caa3948f002a04ec02b85ef0bea1eec029841d062629ec1b3810d0c66258c04688ad1156215440681f3005e6064bb88abb06ea2aaa017ca9f136e294a00bc6db133200d4309802f153e54b42028016806b1b6c55e8aa310fe0b1c5f18595293e2ab49b188091022455c40a8891294a5f4416e8982800b0f040078041002600144cc80350a0a608c53d403594c200bc54f85a52a8621c442496fe805f18ccc794005808229840078523005e1cec002803515d6) (q (ReplayFast.packedGroup 5 0xc0038cd700020024194832528220074b3686728013001c66b80051212002c8094007a026001c8898003064a00940268003065243940018001017a00240a2800312aa404c100800d005601fc0ba8233008e004c11f8391070e52d49cc9144801b547473c4009800601140c4914c800737ac022810b001a002400f8002801b003466b844a801b000c006951d0d8e0012006c44b008a007c08f400ba2260654774400783263f12002c239001629d400880050736001c0168a810e4e1bbc0b183971839001e019800b14ea0044002839b002a29bc00d806714f631f45404005800a0044019800b14ea073c00a8a6f047206dc53d8c7d1502003c1948486800b00440058a75047206dc53d80051502003c3778007001a00f2002c0150022002c53a81b714f6015400281af035a29bc11c874500fa008c53c926b1156008440c853700321c4c379859505ca29ca010c011001629d401084e9089e150a011c6f1037a1c6a010c01514de004453c926b1156206400c86f3269629ca00cc01514de00440058a7504721c7453884c309c22e045394015802a29cc0058a750022556c54080332afa29c200ac015001629d4008955b04721384379850f08f201f438e4015801629d4008955b150200cc224844114f6358453640118066005453d801114de184401a401194fa00440148a808023005453d800b14ea08e42899329002229cc0329248802b002c32c80210032009c00a8a6c803300cc53e800b14ea2a0400c8a6d0c3a01e44d440218066002c53a8a6f00422a0491080190009008632c803314fa1adc0058a753136009c539933314d900560058a75001e0c7452e8313006603ec289955d0892269c53c8a4f015e154431e81e1075a0052005c02d1502002c53d8021004629f2010c0330042012c0188005001629ec929802e8063008401b9333006500860168a81004200ba005c039001629f4017802d150200cc30880370a4654c444f889d103200c43848a728063217c42a86590ca61e8c28a803114f21b74021400b94fa00bc0168a810cb2148c01983b514da0efc219800b14e625ec0188a78807300e453b803323e6225c2a78037005a2a04017803b0a2a29cc006846f28a25624530403b805e00b48f88a80807300bc0168a81006e194c3938523006654c444e8897101a490c5388151002e0ed431581bb007210a44ce9769069a5474b2d8f570a2a29ca01cc037006654c44508767005e00b45409181004100de01d8032805f00b4540802f14fa00e401b403b8d8229c201cc0330c22185c53d816114ed00de5378033006b261c538402f94de00b45408033005e29b45178036805f) (ReplayFast.packedGroup 0 0x140b198370002005cc1b40018276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36247 : (runProg 6 (evenMask 217) (s36247,get4 s36247 0) p36247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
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
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h27 h29 h45 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36247 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7385 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z4604,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2000,Z5679,Z2000,Z2000⟩,⟨(R u117 Z2747 117),Z6737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3840,(R Z7542 u46 46),(R u1 Z181 1)⟩,⟨Z1186,(R (R (R Z4825 u29 29) u78 78) u93 93),Z1186,Z1186⟩,⟨(R Z2157 u46 46),Z5954,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2911 u128 128),(R Z6898 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4134 u29 29) u86 86) u93 93),(R (R Z7762 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1444 u91 91),(R Z5182 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2388,(R Z6224 u47 47),Z2388,Z2388⟩,⟨(R Z3073 u64 64),Z7066,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4387 u29 29) u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1818,Z5411,Z1818,Z1818⟩,⟨Z2637,(R (R Z6492 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3380,Z7200,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7428,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,Z5750,Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z6769,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z3878,(R (R Z7604 u64 64) u128 128),Z251⟩,⟨Z1290,(R (R Z4863 u78 78) u106 106),Z1290,Z1290⟩,⟨Z2219,(R Z6018 u47 47),Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z6934,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4197 u29 29) u93 93),(R (R Z7807 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1633 96),(R (R Z5231 u29 29) u93 93),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6284 u47 47),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3103 u128 128),Z7095,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4413 u29 29) u93 93),Z758,Z758⟩,⟨(R u68 Z1859 68),(R (R Z5535 u29 29) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,(R Z6554 u46 46),Z2672,Z2672⟩,⟨Z3495,Z7248,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,Z7474,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,Z4726,Z1130,Z1130⟩,⟨Z2058,(R Z5786 u106 106),Z2058,Z2058⟩,⟨(R u53 Z2821 53),Z6806,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z3993 u29 29) u78 78) u93 93),(R Z7674 u46 46),(R Z332 u79 79)⟩,⟨Z1326,(R Z4893 u78 78),Z1326,Z1326⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u57 Z2952 57),(R Z6997 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4250,(R (R Z7837 u46 46) u47 47),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6348 u64 64) u128 128),Z2498,Z2498⟩,⟨(R Z3208 u128 128),Z7135,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4498,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5553 u29 29) u93 93),Z1924,Z1924⟩,⟨Z2701,(R Z6642 u47 47),Z2701,Z2701⟩,⟨Z3563,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R (R Z7511 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1163,(R (R (R Z4785 u29 29) u78 78) u93 93),Z1163,Z1163⟩,⟨Z2079,Z5854,Z2079,Z2079⟩,⟨(R Z2881 u64 64),(R (R Z6847 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4030 u78 78),(R Z7728 u46 46),(R u68 Z367 68)⟩,⟨(R u27 Z1352 27),(R (R (R Z5104 u29 29) u86 86) u93 93),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7028 u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4302,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1762 u106 106),(R (R Z5339 u29 29) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z6414,Z2582,Z2582⟩,⟨Z3325,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u27 Z935 27),(R Z4565 u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1964,(R (R Z5576 u29 29) u93 93),Z1964,Z1964⟩,⟨(R u53 Z2725 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3635,(R Z7340 u47 47),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R (R Z7391 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4612,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z5700,Z2007,Z2007⟩,⟨(R u117 Z2751 117),(R Z6745 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R Z7562 u46 46),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R Z4843 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2161 u46 46),Z5966,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),Z6902,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4146 u86 86),(R Z7772 u46 46),(R u65 Z431 65)⟩,⟨Z1519,(R Z5191 u86 86),Z1519,Z1519⟩,⟨(R (R Z2398 u78 78) u109 109),Z6234,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3078 u64 64),Z7071,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4396 u29 29) u93 93),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1828 4),(R (R Z5521 u29 29) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,⟨Z3415,(R Z7212 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R (R Z7443 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1079,Z4694,Z1079,Z1079⟩,⟨Z2030,(R Z5759 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2784 117),Z6777,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3882,(R (R Z7632 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1300,(R (R Z4867 u78 78) u106 106),Z1300,Z1300⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6943 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4206,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u96 Z1638 96),Z5256,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6294,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3158,Z7112,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4417 u29 29) u93 93),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1864 68),(R (R Z5539 u29 29) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,(R (R Z6568 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3528,(R Z7261 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R (R Z7483 u46 46) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z4731,Z1137,Z1137⟩,⟨Z2064,Z5798,Z2064,Z2064⟩,⟨(R u117 Z2835 117),Z6821,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4002 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1335,(R Z4897 u78 78),Z1335,Z1335⟩,⟨Z2248,Z6105,Z2248,Z2248⟩,⟨(R u57 Z2956 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4259 u29 29) u93 93),(R (R Z7843 u46 46) u47 47),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),Z6362,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7142 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R Z4513 u106 106),Z859,Z859⟩,⟨(R Z1945 u46 46),(R (R Z5557 u29 29) u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2707,Z6654,Z2707,Z2707⟩,⟨Z3570,Z7293,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,Z7517,(R u68 Z166 68)⟩,⟨Z1167,(R Z4795 u78 78),Z1167,Z1167⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨Z2891,Z6861,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z377 68),(R Z4035 u78 78),Z7733,(R u68 Z377 68)⟩,⟨(R u27 Z1363 27),(R (R (R Z5109 u29 29) u86 86) u93 93),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2285,(R (R Z6165 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z3013 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4310,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1782,(R Z5373 u106 106),Z1782,Z1782⟩,⟨Z2599,Z6426,Z2599,Z2599⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩,⟨⟨Z966,(R Z4570 u106 106),Z966,Z966⟩,⟨Z1968,(R (R Z5580 u29 29) u93 93),Z1968,Z1968⟩,⟨(R u53 Z2731 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3644,(R (R Z7352 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7395 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R Z5711 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3863,Z7576,(R u65 Z214 65)⟩,⟨(R u96 Z1228 96),(R (R Z4849 u78 78) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,Z5986,Z2193,Z2193⟩,⟨(R u57 Z2928 57),(R Z6913 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,(R Z4166 u86 86),(R (R (R Z7793 u46 46) u64 64) u128 128),Z459⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),Z5207,(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2433,Z6250,Z2433,Z2433⟩,⟨Z3092,(R Z7079 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4402 u29 29) u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1836 4),(R (R Z5526 u29 29) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R Z7457 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z4705,Z1088,Z1088⟩,⟨Z2040,(R Z5776 u106 106),Z2040,Z2040⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3930,Z7650,(R u15 Z301 15)⟩,⟨Z1310,(R Z4874 u78 78),Z1310,Z1310⟩,⟨Z2232,Z6042,Z2232,Z2232⟩,⟨(R u121 Z2944 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R Z4214 u106 106),(R (R Z7822 u64 64) u128 128),Z546⟩,⟨(R u96 Z1646 96),Z5264,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2482,Z6310,Z2482,Z2482⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7118,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4470,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R (R Z5544 u29 29) u93 93) u106 106),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2691,Z6606,Z2691,Z2691⟩,⟨Z3536,(R Z7274 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3786,(R (R Z7488 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1153,(R (R Z4756 u78 78) u86 86),Z1153,Z1153⟩,⟨Z2068,Z5812,Z2068,Z2068⟩,⟨(R u117 Z2845 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4009 u78 78) u106 106),(R Z7693 u46 46),(R u4 Z346 4)⟩,⟨Z1339,(R Z4902 u78 78),Z1339,Z1339⟩,⟨Z2258,Z6118,Z2258,Z2258⟩,⟨(R u121 Z2977 121),Z7014,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4273 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1726,(R (R Z5329 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6378,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3256,(R (R Z7151 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z887,Z4530,Z887,Z887⟩,⟨(R Z1950 u46 46),(R (R Z5568 u29 29) u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2714,(R (R Z6670 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3577,Z7298,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3828,Z7523,(R u68 Z170 68)⟩,⟨Z1175,(R (R (R (R Z4816 u29 29) u78 78) u93 93) u106 106),Z1175,Z1175⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5864,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2898,Z6876,Z2898,Z2898⟩⟩,⟨⟨Z387,(R Z4042 u78 78),(R (R Z7740 u64 64) u128 128),Z387⟩,⟨(R u27 Z1398 27),(R (R (R Z5113 u29 29) u86 86) u93 93),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2291 u106 106),Z6174,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),Z7048,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,(R (R Z4376 u29 29) u93 93),Z657,Z657⟩,⟨Z1796,(R Z5381 u106 106),Z1796,Z1796⟩,⟨Z2608,(R (R Z6446 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3353,(R Z7185 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z970,(R Z4577 u106 106),Z970,Z970⟩,⟨Z1972,(R (R Z5584 u29 29) u93 93),Z1972,Z1972⟩,⟨(R u117 Z2738 117),Z6713,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3674,(R (R Z7361 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R (R Z7410 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2021,Z5719,Z2021,Z2021⟩,⟨(R u53 Z2759 53),(R Z6761 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3874,Z7588,Z228⟩,⟨(R u121 Z1270 121),(R Z4858 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),Z6002,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2932 121),Z6923,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4182 u86 86),(R Z7800 u47 47),(R Z487 u78 78)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R (R Z5226 u29 29) u93 93),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6266,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3099 u128 128),Z7087,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4408 u29 29) u93 93),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u68 Z1851 68),(R (R Z5530 u29 29) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6538,Z2668,Z2668⟩,⟨Z3470,(R (R Z7237 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,Z7462,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z4714,Z1099,Z1099⟩,⟨Z2052,(R Z5781 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2817 53),Z6796,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,(R Z3982 u78 78),Z7665,Z323⟩,⟨Z1319,(R Z4888 u78 78),Z1319,Z1319⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4234,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5274 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2489,(R Z6334 u46 46),Z2489,Z2489⟩,⟨Z3204,(R (R Z7127 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z819 1),Z4478,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1907 117),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2697,(R (R Z6628 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3542,(R Z7280 u47 47),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R (R Z7500 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1157,(R (R Z4766 u78 78) u86 86),Z1157,Z1157⟩,⟨Z2073,Z5838,Z2073,Z2073⟩,⟨Z2859,(R (R Z6838 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R Z4016 u78 78),(R (R Z7717 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u27 Z1344 27),(R Z5072 u86 86),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2266,Z6134,Z2266,Z2266⟩,⟨Z2999,Z7020,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4291,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1736,(R (R Z5334 u29 29) u93 93),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3260 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z914,Z4551,Z914,Z914⟩,⟨Z1957,(R (R Z5572 u29 29) u93 93),Z1957,Z1957⟩,⟨Z2718,Z6682,Z2718,Z2718⟩,⟨Z3613,Z7310,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3833,(R (R Z7530 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1179,(R (R (R Z4821 u29 29) u78 78) u93 93),Z1179,Z1179⟩,⟨(R (R Z2131 u106 106) u109 109),Z5868,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2907 u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4122 u86 86),(R (R Z7753 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),(R (R Z5156 u86 86) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6206,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),Z7057,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z664,(R (R (R Z4382 u29 29) u93 93) u106 106),Z664,Z664⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨Z2613,Z6469,Z2613,Z2613⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z980 4),(R Z4588 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨(R u117 Z2742 117),Z6732,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3682,(R (R Z7369 u64 64) u128 128),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R Z7387 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z4606,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),Z5693,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2748 117),Z6738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3841,(R (R Z7545 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R Z1203 u32 32),(R Z4838 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2158 u46 46),Z5958,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2914 57),Z6899,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4141 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1500,(R Z5184 u86 86),Z1500,Z1500⟩,⟨(R (R Z2395 u106 106) u109 109),Z6226,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3074 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4388 u29 29) u93 93),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1822 4),Z5412,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩,⟨Z3382,(R (R Z7201 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R (R Z7433 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2027,Z5752,Z2027,Z2027⟩,⟨(R u117 Z2780 117),Z6770,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z253,Z3879,Z7610,Z253⟩,⟨Z1291,(R (R Z4864 u78 78) u106 106),Z1291,Z1291⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z6937,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R Z4198 u29 29) u93 93),Z7810,Z493⟩,⟨(R u96 Z1634 96),(R (R Z5232 u29 29) u93 93),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨(R Z3104 u128 128),Z7097,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4414 u29 29) u93 93),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1860 68),(R (R Z5536 u29 29) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z6562,Z2675,Z2675⟩,⟨Z3496,(R Z7254 u47 47),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z7475 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,Z4728,Z1132,Z1132⟩,⟨Z2059,(R Z5787 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2822 53),Z6809,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z3994 u29 29) u78 78) u93 93),(R (R Z7677 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1328,(R Z4894 u78 78),Z1328,Z1328⟩,⟨Z2242,(R (R Z6098 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),Z5303,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),Z6350,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3209,(R (R Z7136 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z849 65),Z4502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z5554 u29 29) u93 93),Z1928,Z1928⟩,⟨Z2703,Z6646,Z2703,Z2703⟩,⟨Z3566,(R Z7290 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,Z7512,(R u68 Z163 68)⟩,⟨Z1164,(R Z4787 u78 78),Z1164,Z1164⟩,⟨Z2080,Z5855,Z2080,Z2080⟩,⟨Z2882,(R Z6852 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u27 Z1353 27),(R (R (R (R Z5105 u29 29) u86 86) u93 93) u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2275,(R Z6154 u46 46),Z2275,Z2275⟩,⟨(R u57 Z3010 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4303,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R Z1763 u106 106),(R Z5353 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2583,Z6418,Z2583,Z2583⟩,⟨Z3331,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z950,(R Z4566 u106 106),Z950,Z950⟩,⟨Z1965,(R (R Z5577 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u53 Z2726 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,(R (R Z7342 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7392 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4614,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z5701,Z2008,Z2008⟩,⟨(R u117 Z2752 117),Z6746,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),(R Z4845 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2162 u46 46),Z5970,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R (R Z4149 u86 86) u106 106),(R Z7783 u46 46),Z436⟩,⟨Z1520,(R Z5192 u86 86),Z1520,Z1520⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6238,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3086,Z7072,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4397 u29 29) u93 93),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1831 4),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3417,(R (R Z7214 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z7449 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z4696,Z1082,Z1082⟩,⟨Z2032,(R Z5760 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3883,(R (R Z7642 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,(R Z4870 u78 78),Z1302,Z1302⟩,⟨Z2225,Z6033,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4209,(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u96 Z1640 96),(R Z5258 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7114 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4418 u29 29) u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z5540 u29 29) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z6594,Z2681,Z2681⟩,⟨Z3530,Z7263,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z2065,Z5807,Z2065,Z2065⟩,⟨(R u117 Z2836 117),Z6823,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4004 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1336,(R Z4898 u78 78),Z1336,Z1336⟩,⟨Z2254,Z6106,Z2254,Z2254⟩,⟨(R u121 Z2973 121),Z7009,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4260 u29 29) u93 93),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),Z5310,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),Z6366,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7144 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4514 u106 106),Z864,Z864⟩,⟨(R Z1946 u46 46),(R (R Z5558 u29 29) u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2709,(R Z6658 u46 46),Z2709,Z2709⟩,⟨Z3572,Z7295,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R Z7518 u46 46),(R u68 Z167 68)⟩,⟨Z1169,(R Z4798 u78 78),Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z5860,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,(R (R Z6862 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),(R Z4038 u78 78),Z7736,(R u68 Z378 68)⟩,⟨(R u27 Z1364 27),(R (R (R Z5110 u29 29) u86 86) u93 93),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2287,(R (R Z6166 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z653,(R (R Z4373 u29 29) u93 93),Z653,Z653⟩,⟨Z1787,(R Z5376 u106 106),Z1787,Z1787⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩,⟨⟨(R Z967 u91 91),(R Z4572 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,(R (R Z5581 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3651,(R Z7358 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z4658,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,(R Z5714 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2756 53),Z6751,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R (R Z7577 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1231 u86 86),(R Z4852 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6914 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z461,(R Z4174 u86 86),(R (R (R Z7795 u47 47) u64 64) u128 128),Z461⟩,⟨Z1553,(R (R Z5223 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2435,Z6253,Z2435,Z2435⟩,⟨Z3093,(R (R Z7081 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4404 u29 29) u93 93),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1837 4),(R (R Z5527 u29 29) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R (R Z6530 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3458,Z7222,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R Z7458 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨Z2044,(R Z5778 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2808 53),(R Z6789 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R Z3934 u106 106),(R (R Z7651 u64 64) u128 128),Z304⟩,⟨Z1311,(R Z4875 u78 78),Z1311,Z1311⟩,⟨Z2233,Z6062,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6964,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4218,(R Z7824 u47 47),(R u4 Z548 4)⟩,⟨(R u96 Z1649 96),Z5265,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,Z6318,Z2484,Z2484⟩,⟨(R (R Z3183 u46 46) u61 61),Z7119,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z811,Z4472,Z811,Z811⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2692,(R Z6614 u46 46),Z2692,Z2692⟩,⟨Z3538,Z7276,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,Z7491,(R u4 Z153 4)⟩,⟨Z1154,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1154,Z1154⟩,⟨Z2070,Z5813,Z2070,Z2070⟩,⟨(R u117 Z2846 117),Z6829,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4010 u78 78) u106 106),(R (R Z7696 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1340,(R Z4903 u78 78),Z1340,Z1340⟩,⟨Z2259,Z6122,Z2259,Z2259⟩,⟨(R u121 Z2979 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4274 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1729,(R (R (R Z5330 u29 29) u93 93) u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6382,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3257,(R Z7155 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z899,Z4537,Z899,Z899⟩,⟨Z1952,(R (R Z5569 u29 29) u93 93),Z1952,Z1952⟩,⟨Z2715,(R (R Z6672 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3579,(R Z7303 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3829,Z7526,(R u68 Z171 68)⟩,⟨Z1176,(R (R (R Z4817 u29 29) u78 78) u93 93),Z1176,Z1176⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5865,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2901,(R (R Z6877 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),(R Z4044 u78 78),(R Z7744 u46 46),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),(R (R (R Z5114 u29 29) u86 86) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),Z6182,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),(R Z7050 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z658,(R (R Z4378 u29 29) u93 93),Z658,Z658⟩,⟨Z1799,Z5387,Z1799,Z1799⟩,⟨Z2609,(R (R Z6448 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3355,Z7186,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z973 4),(R Z4578 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R (R Z5585 u29 29) u93 93),Z1973,Z1973⟩,⟨(R u117 Z2739 117),Z6716,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3675,(R Z7366 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,Z7411,(R u65 Z27 65)⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z2023,Z5723,Z2023,Z2023⟩,⟨(R u53 Z2760 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z248,Z3875,Z7589,Z248⟩,⟨(R u121 Z1271 121),(R (R Z4859 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),Z6006,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2933 121),(R Z6928 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4186 u86 86),Z7803,(R (R Z488 u78 78) u106 106)⟩,⟨(R u15 Z1573 15),(R (R Z5228 u29 29) u93 93),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6270,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3100 u128 128),Z7090,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4409 u29 29) u93 93),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1853 68),(R (R Z5531 u29 29) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z6542,Z2669,Z2669⟩,⟨Z3471,Z7238,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,Z7463,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z4718,Z1100,Z1100⟩,⟨Z2053,(R Z5782 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2818 53),Z6798,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3984 u78 78),(R (R Z7666 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1320,(R Z4889 u78 78),Z1320,Z1320⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u57 Z2949 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4238,(R (R Z7832 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5275 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2491,(R Z6338 u47 47),Z2491,Z2491⟩,⟨(R Z3205 u128 128),Z7128,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4490,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1909 117),(R (R (R Z5549 u29 29) u93 93) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2698,Z6630,Z2698,Z2698⟩,⟨Z3543,(R (R Z7282 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3797,Z7504,(R u68 Z159 68)⟩,⟨Z1158,(R (R Z4767 u78 78) u86 86),Z1158,Z1158⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨Z2871,Z6839,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z361 68),(R Z4022 u78 78),(R (R Z7722 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u27 Z1346 27),(R (R (R Z5074 u29 29) u86 86) u93 93),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2267,Z6140,Z2267,Z2267⟩,⟨(R u57 Z3000 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,Z4294,Z595,Z595⟩,⟨Z1750,(R (R Z5336 u29 29) u93 93),Z1750,Z1750⟩,⟨Z2560,(R (R Z6400 u64 64) u128 128),Z2560,Z2560⟩,⟨(R Z3261 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z915 u86 86),Z4552,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1959,(R (R Z5573 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u53 Z2721 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R (R Z7319 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z175,Z3835,Z7534,Z175⟩,⟨Z1180,(R (R (R Z4822 u29 29) u78 78) u93 93),Z1180,Z1180⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨Z2908,(R (R Z6883 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4124 u86 86),(R (R Z7758 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1435,(R Z5159 u86 86),Z1435,Z1435⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6210,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨Z666,(R (R (R Z4384 u29 29) u93 93) u106 106),Z666,Z666⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2623,(R Z6478 u46 46),Z2623,Z2623⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z982 4),Z4598,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,(R Z5666 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2743 117),Z6733,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3683,(R (R Z7376 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R Z7389 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4608,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z5695,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2749 117),Z6742,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R (R Z7556 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),(R Z4840 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u46 46),Z5962,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2916 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4142 u86 86),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1517,(R Z5186 u86 86),Z1517,Z1517⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6230 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3075 u64 64),Z7069,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4393 u29 29) u93 93),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1825 4),Z5414,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z6498,Z2646,Z2646⟩,⟨Z3412,Z7202,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,Z7439,(R u65 Z32 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4690,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2028,(R Z5757 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z6774,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z254,Z3880,(R (R Z7626 u64 64) u128 128),Z254⟩,⟨Z1296,(R (R Z4865 u78 78) u106 106),Z1296,Z1296⟩,⟨Z2221,(R (R Z6026 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z6940,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R (R Z4199 u29 29) u93 93),(R (R Z7811 u64 64) u128 128),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u96 Z1635 96),(R (R Z5233 u29 29) u93 93),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2472,(R (R Z6290 u64 64) u128 128),Z2472,Z2472⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7100,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4415 u29 29) u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1862 68),(R (R Z5537 u29 29) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,(R (R Z6565 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3524,(R (R Z7256 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z4729,Z1134,Z1134⟩,⟨Z2060,(R Z5788 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2833 117),Z6812,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R (R (R Z3995 u29 29) u78 78) u93 93),(R (R Z7681 u64 64) u128 128),Z334⟩,⟨Z1329,(R Z4895 u78 78),Z1329,Z1329⟩,⟨Z2243,(R (R Z6100 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 Z2954 57),(R Z7005 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4257 u29 29) u93 93),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z6354,Z2502,Z2502⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),Z4510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5555 u29 29) u93 93),Z1937,Z1937⟩,⟨Z2704,(R (R Z6650 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3568,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,Z7513,(R u68 Z164 68)⟩,⟨Z1165,(R (R Z4789 u78 78) u106 106),Z1165,Z1165⟩,⟨Z2081,Z5856,Z2081,Z2081⟩,⟨(R Z2883 u64 64),(R Z6853 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4033 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u27 Z1355 27),(R (R (R Z5106 u29 29) u86 86) u93 93),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2276,(R Z6158 u47 47),Z2276,Z2276⟩,⟨(R u57 Z3011 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4306,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R Z1764 u106 106),Z5362,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3333,(R (R Z7172 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z956,(R Z4567 u106 106),Z956,Z956⟩,⟨Z1966,(R (R Z5578 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u53 Z2728 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,Z7343,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z7393 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z4618,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z5704,Z2010,Z2010⟩,⟨Z2753,(R (R Z6747 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R (R Z7566 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1218,(R Z4847 u78 78),Z1218,Z1218⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6908,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,(R (R Z4151 u86 86) u106 106),Z7789,Z440⟩,⟨(R (R Z1521 u29 29) u32 32),(R (R Z5194 u29 29) u93 93),(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6242,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3087,Z7077,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4398 u29 29) u93 93),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1833 4),(R (R Z5523 u29 29) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z6522 u47 47),Z2660,Z2660⟩,⟨Z3418,Z7215,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R Z7450 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,Z4698,Z1084,Z1084⟩,⟨Z2033,(R Z5774 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z6781,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3884,Z7643,(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,(R Z4872 u78 78),Z1305,Z1305⟩,⟨Z2226,Z6034,Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z6952,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4210,(R (R Z7817 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1643 96),Z5259,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7116,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4420 u29 29) u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5541 u29 29) u93 93),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2683,(R (R Z6598 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3531,(R (R Z7264 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,(R Z7486 u47 47),(R u4 Z149 4)⟩,⟨Z1146,(R (R Z4752 u78 78) u86 86),Z1146,Z1146⟩,⟨Z2066,Z5808,Z2066,Z2066⟩,⟨(R u117 Z2843 117),(R Z6825 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4005 u78 78),(R (R Z7687 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1337,(R Z4900 u78 78),Z1337,Z1337⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,⟨(R u121 Z2974 121),Z7010,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4266,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6370,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7147,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z882,(R Z4516 u106 106),Z882,Z882⟩,⟨(R Z1948 u46 46),(R (R Z5566 u29 29) u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2710,(R Z6662 u47 47),Z2710,Z2710⟩,⟨Z3574,Z7296,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R (R Z7521 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1172,(R (R (R Z4814 u29 29) u78 78) u93 93),Z1172,Z1172⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5861,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2895,(R (R Z6868 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R Z4039 u78 78),(R Z7738 u47 47),(R u68 Z379 68)⟩,⟨(R u27 Z1367 27),(R (R (R Z5111 u29 29) u86 86) u93 93),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2289 u106 106),(R (R Z6168 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7038,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z654,(R (R Z4374 u29 29) u93 93),Z654,Z654⟩,⟨Z1789,(R Z5378 u106 106),Z1789,Z1789⟩,⟨Z2606,(R Z6440 u47 47),Z2606,Z2606⟩,⟨Z3351,Z7183,Z3351,Z3351⟩⟩,⟨⟨(R Z968 u91 91),(R Z4573 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,(R (R Z5582 u29 29) u93 93),Z1970,Z1970⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6710 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3671,(R Z7359 u47 47),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7397 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z5715 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2757 53),Z6755,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7578,(R u65 Z219 65)⟩,⟨Z1235,(R Z4855 u78 78),Z1235,Z1235⟩,⟨(R Z2210 u47 47),Z5994,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z462,(R Z4177 u86 86),(R (R Z7796 u64 64) u128 128),Z462⟩,⟨(R u27 (R u15 Z1570 15) 27),(R (R Z5224 u29 29) u93 93),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨Z2444,Z6254,Z2444,Z2444⟩,⟨Z3094,Z7085,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4405 u29 29) u93 93),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1838 4),(R (R Z5528 u29 29) u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R (R Z6532 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3465,(R (R Z7226 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,Z7459,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z4707,Z1093,Z1093⟩,⟨Z2045,(R Z5779 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2809 53),(R Z6790 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z310,(R (R Z3978 u78 78) u86 86),(R (R Z7659 u64 64) u128 128),Z310⟩,⟨Z1312,(R Z4885 u78 78),Z1312,Z1312⟩,⟨Z2234,Z6074,Z2234,Z2234⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),Z4220,(R (R Z7826 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5266,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2485,Z6326,Z2485,Z2485⟩,⟨Z3201,Z7123,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z814 1),(R Z4473 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),(R (R (R Z5546 u29 29) u93 93) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3539,(R (R Z7277 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,Z7496,(R u4 Z155 4)⟩,⟨Z1155,(R (R Z4764 u78 78) u86 86),Z1155,Z1155⟩,⟨Z2071,Z5814,Z2071,Z2071⟩,⟨(R u117 Z2847 117),Z6833,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4012 u78 78) u106 106),Z7700,(R u4 Z351 4)⟩,⟨(R u27 Z1342 27),(R (R (R Z5059 u29 29) u86 86) u93 93),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2261,Z6126,Z2261,Z2261⟩,⟨(R u121 Z2981 121),Z7017,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4286,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1734,(R (R Z5331 u29 29) u93 93),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3258 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z911 u86 86),Z4546,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1954,(R (R Z5570 u29 29) u93 93),Z1954,Z1954⟩,⟨Z2716,(R Z6674 u46 46),Z2716,Z2716⟩,⟨Z3585,(R Z7304 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R Z7527 u46 46),(R u68 Z172 68)⟩,⟨Z1177,(R (R (R Z4819 u29 29) u78 78) u93 93),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z6879 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),(R Z4046 u78 78),Z7746,(R u1 Z392 1)⟩,⟨(R u96 Z1431 96),(R (R Z5150 u86 86) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2293,Z6194,Z2293,Z2293⟩,⟨(R u121 Z3036 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z660,(R (R Z4380 u29 29) u93 93),Z660,Z660⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨Z2610,Z6450,Z2610,Z2610⟩,⟨Z3357,(R (R Z7187 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z976 4),(R Z4579 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R (R Z5586 u29 29) u93 93),Z1974,Z1974⟩,⟨(R u117 Z2740 117),Z6725,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3677,(R Z7367 u47 47),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,Z7414,(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4679,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2024,Z5746,Z2024,Z2024⟩,⟨(R u53 Z2761 53),Z6764,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z249,Z3876,(R Z7593 u46 46),Z249⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z4861 u78 78) u106 106),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2216,Z6010,Z2216,Z2216⟩,⟨(R u121 Z2934 121),(R Z6929 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4188 u86 86),(R Z7805 u47 47),(R Z490 u106 106)⟩,⟨(R u96 Z1588 96),(R (R Z5229 u29 29) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6274,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3101 u128 128),(R Z7091 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4410 u29 29) u93 93),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1854 68),(R (R (R Z5532 u29 29) u93 93) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z6546,Z2670,Z2670⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z4721,Z1101,Z1101⟩,⟨Z2055,(R Z5783 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2819 53),Z6800,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3986 u78 78),Z7667,(R Z329 u79 79)⟩,⟨Z1322,(R Z4890 u78 78),Z1322,Z1322⟩,⟨Z2239,(R Z6086 u46 46),Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z6985,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4242,(R Z7834 u47 47),(R u4 Z560 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5276 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,Z6342,Z2493,Z2493⟩,⟨(R Z3206 u128 128),(R Z7133 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,Z6634,Z2699,Z2699⟩,⟨Z3546,(R (R Z7286 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,Z7506,(R u68 Z160 68)⟩,⟨Z1160,(R (R (R Z4770 u29 29) u78 78) u93 93),Z1160,Z1160⟩,⟨Z2077,Z5843,Z2077,Z2077⟩,⟨Z2878,(R Z6844 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R Z4026 u78 78),(R (R Z7726 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u27 Z1347 27),(R Z5087 u86 86),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2268,Z6142,Z2268,Z2268⟩,⟨(R u57 Z3001 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z4297,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R Z1760 u106 106),(R (R Z5337 u29 29) u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3263,(R (R Z7167 u46 46) u47 47),Z3263,Z3263⟩⟩,⟨⟨(R Z916 u86 86),(R Z4553 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1961,(R (R Z5574 u29 29) u93 93),Z1961,Z1961⟩,⟨(R u53 Z2722 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3632,Z7323,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3837,(R Z7536 u47 47),(R u1 Z176 1)⟩,⟨Z1181,(R (R (R Z4823 u29 29) u78 78) u93 93),Z1181,Z1181⟩,⟨Z2145,Z5871,Z2145,Z2145⟩,⟨(R Z2909 u128 128),Z6886,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4126 u86 86),(R Z7759 u46 46),(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R Z5162 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6214,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3060,(R Z7064 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z669,(R (R Z4385 u29 29) u93 93),Z669,Z669⟩,⟨Z1816,Z5408,Z1816,Z1816⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,⟨Z3376,(R Z7198 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z984 4),Z4599,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z5668 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z6734,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3684,(R Z7379 u46 46),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7390,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4609,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z5699,Z2005,Z2005⟩,⟨(R u117 Z2750 117),(R Z6744 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R (R Z7560 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z4842 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2160,Z5965,Z2160,Z2160⟩,⟨(R u57 Z2917 57),Z6901,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4145 u86 86),(R (R Z7768 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1518,(R Z5189 u86 86),Z1518,Z1518⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6232 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3076,Z7070,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4394 u29 29) u93 93),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6506,Z2649,Z2649⟩,⟨Z3413,Z7205,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R Z7440 u46 46),(R u65 Z33 65)⟩,⟨Z1077,Z4692,Z1077,Z1077⟩,⟨Z2029,(R Z5758 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2782 117),(R Z6775 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3881,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1299,(R (R Z4866 u78 78) u106 106),Z1299,Z1299⟩,⟨Z2222,(R (R Z6028 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z6942 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4200 u29 29) u93 93),(R (R Z7812 u46 46) u47 47),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1637 96),(R (R Z5234 u29 29) u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6292 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7106 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4416 u29 29) u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1863 68),(R (R Z5538 u29 29) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,(R (R Z6566 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3527,Z7260,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨Z2061,Z5797,Z2061,Z2061⟩,⟨(R u117 Z2834 117),Z6816,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3996 u29 29) u78 78) u93 93),(R Z7683 u46 46),(R u4 Z335 4)⟩,⟨Z1333,(R Z4896 u78 78),Z1333,Z1333⟩,⟨Z2245,Z6102,Z2245,Z2245⟩,⟨(R u57 Z2955 57),(R Z7006 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4258 u29 29) u93 93),(R (R Z7842 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),Z5306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u128 128),Z6358,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7141 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4512,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,(R (R Z5556 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2706,(R (R Z6652 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3569,(R (R Z7292 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,Z7514,(R u68 Z165 68)⟩,⟨Z1166,(R Z4793 u78 78),Z1166,Z1166⟩,⟨Z2082,Z5858,Z2082,Z2082⟩,⟨(R Z2884 u64 64),(R (R Z6855 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4034 u78 78),(R (R Z7732 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u27 Z1358 27),(R (R (R Z5108 u29 29) u86 86) u93 93),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2278,Z6162,Z2278,Z2278⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7034 u47 47),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4309,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2598,Z6425,Z2598,Z2598⟩,⟨Z3337,Z7173,Z3337,Z3337⟩⟩,⟨⟨(R Z964 u91 91),(R Z4568 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1967,(R (R Z5579 u29 29) u93 93),Z1967,Z1967⟩,⟨(R u53 Z2729 53),(R Z6702 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,(R Z7349 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z4619,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2011,Z5707,Z2011,Z2011⟩,⟨(R u53 Z2754 53),Z6748,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,Z7571,(R u65 Z213 65)⟩,⟨(R u96 Z1226 96),(R Z4848 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨(R u57 Z2927 57),Z6910,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z453,(R Z4154 u86 86),(R (R Z7790 u64 64) u128 128),Z453⟩,⟨(R u96 Z1539 96),(R Z5198 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2432,Z6249,Z2432,Z2432⟩,⟨Z3088,(R Z7078 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4400 u29 29) u93 93),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1834 4),(R (R Z5525 u29 29) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z6524 u47 47),Z2661,Z2661⟩,⟨Z3420,Z7217,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z4704,Z1087,Z1087⟩,⟨Z2038,(R Z5775 u106 106),Z2038,Z2038⟩,⟨Z2806,Z6782,Z2806,Z2806⟩⟩,⟨⟨Z281,Z3885,(R Z7648 u46 46),Z281⟩,⟨Z1308,(R Z4873 u78 78),Z1308,Z1308⟩,⟨Z2228,Z6038,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6953,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4213 u106 106),Z7821,(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,Z6306,Z2481,Z2481⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7117 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4469,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R (R Z5542 u29 29) u93 93) u106 106),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2690,(R (R Z6600 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3534,(R (R Z7271 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3784,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1151,(R (R (R (R Z4754 u29 29) u78 78) u86 86) u93 93),Z1151,Z1151⟩,⟨Z2067,Z5811,Z2067,Z2067⟩,⟨(R u117 Z2844 117),Z6827,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4008 u78 78),Z7688,(R u4 Z345 4)⟩,⟨Z1338,(R Z4901 u78 78),Z1338,Z1338⟩,⟨Z2256,Z6114,Z2256,Z2256⟩,⟨(R u121 Z2976 121),(R Z7013 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4269,(R (R Z7848 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1720,(R (R Z5328 u29 29) u93 93),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6372,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7150,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z885,Z4520,Z885,Z885⟩,⟨(R Z1949 u46 46),(R (R Z5567 u29 29) u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2713,Z6666,Z2713,Z2713⟩,⟨Z3575,Z7297,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,Z7522,(R u68 Z169 68)⟩,⟨Z1174,(R (R (R Z4815 u29 29) u78 78) u93 93),Z1174,Z1174⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5862,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2897,(R (R Z6873 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4040 u78 78),Z7739,Z384⟩,⟨Z1394,(R (R (R Z5112 u29 29) u86 86) u93 93),Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z6170,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3026 121),Z7042,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,(R (R Z4375 u29 29) u93 93),Z655,Z655⟩,⟨Z1790,(R Z5379 u106 106),Z1790,Z1790⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3352,(R Z7184 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z969 u91 91),(R Z4574 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,(R (R Z5583 u29 29) u93 93),Z1971,Z1971⟩,⟨(R u117 Z2737 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3672,Z7360,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7401,(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2018,(R Z5716 u106 106),Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z6759,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3873,(R (R Z7587 u64 64) u128 128),Z225⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4857 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2212 u47 47),Z6000,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z464,(R Z4178 u86 86),(R Z7799 u46 46),Z464⟩,⟨(R u27 Z1571 27),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2448 u109 109),Z6258,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3098,Z7086,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4406 u29 29) u93 93),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1848 68),(R (R Z5529 u29 29) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6534,Z2667,Z2667⟩,⟨Z3467,(R Z7235 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨Z2046,(R Z5780 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2810 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z317,(R (R Z3980 u78 78) u86 86),(R Z7663 u46 46),Z317⟩,⟨Z1313,(R Z4887 u78 78),Z1313,Z1313⟩,⟨Z2236,Z6077,Z2236,Z2236⟩,⟨(R u57 Z2947 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4230,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5270 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2487,Z6330,Z2487,Z2487⟩,⟨Z3203,(R Z7124 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z817 1),(R Z4474 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1903 117),(R (R (R Z5547 u29 29) u93 93) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,(R (R Z6626 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3540,(R Z7279 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3791,Z7499,(R u4 Z157 4)⟩,⟨Z1156,(R (R Z4765 u78 78) u86 86),Z1156,Z1156⟩,⟨Z2072,Z5816,Z2072,Z2072⟩,⟨(R u117 Z2848 117),(R Z6835 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4014 u78 78),(R (R Z7704 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u27 Z1343 27),(R Z5070 u86 86),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2264,Z6130,Z2264,Z2264⟩,⟨(R Z2998 u106 106),(R Z7018 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1735,(R (R Z5333 u29 29) u93 93),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6394,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3259 u128 128),(R Z7160 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4550,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1955,(R (R Z5571 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2717,(R Z6678 u47 47),Z2717,Z2717⟩,⟨Z3601,(R (R Z7306 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3831,Z7529,(R u68 Z173 68)⟩,⟨Z1178,(R (R (R Z4820 u29 29) u78 78) u93 93),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4048 u78 78),(R (R Z7747 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R u96 Z1432 96),(R (R Z5153 u86 86) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2294 u106 106),Z6198,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),Z7053,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z663,(R (R (R Z4381 u29 29) u93 93) u106 106),Z663,Z663⟩,⟨Z1813,Z5404,Z1813,Z1813⟩,⟨Z2611,Z6454,Z2611,Z2611⟩,⟨Z3359,Z7189,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z978 4),(R Z4586 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z5654,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3680,Z7368,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R (R Z7422 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z4680,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2025,Z5749,Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z6768,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z250,Z3877,(R (R Z7596 u64 64) u128 128),Z250⟩,⟨Z1288,(R (R Z4862 u78 78) u106 106),Z1288,Z1288⟩,⟨Z2217,(R Z6014 u46 46),Z2217,Z2217⟩,⟨(R u121 Z2935 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4190,Z7806,(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R Z5230 u29 29) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨(R Z2452 u79 79),(R Z6278 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3102,(R (R Z7094 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4412 u29 29) u93 93),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1857 68),(R (R Z5533 u29 29) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z6550,Z2671,Z2671⟩,⟨Z3491,(R (R Z7247 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7470 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z4722,Z1129,Z1129⟩,⟨Z2056,(R Z5785 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2820 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R Z3988 u78 78),(R (R Z7672 u64 64) u128 128),Z330⟩,⟨Z1325,(R Z4891 u78 78),Z1325,Z1325⟩,⟨Z2240,(R Z6092 u47 47),Z2240,Z2240⟩,⟨(R u57 Z2951 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4248,Z7835,(R u4 Z561 4)⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨Z2495,(R (R Z6346 u64 64) u128 128),Z2495,Z2495⟩,⟨(R Z3207 u128 128),(R Z7134 u47 47),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),(R (R Z5552 u29 29) u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2700,(R Z6638 u46 46),Z2700,Z2700⟩,⟨Z3550,(R (R Z7287 u46 46) u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R Z7508 u46 46),(R u68 Z161 68)⟩,⟨Z1161,(R Z4783 u78 78),Z1161,Z1161⟩,⟨Z2078,Z5849,Z2078,Z2078⟩,⟨(R Z2880 u64 64),(R Z6845 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4028 u78 78),(R (R Z7727 u46 46) u47 47),(R u68 Z366 68)⟩,⟨(R u27 Z1349 27),(R (R (R Z5103 u29 29) u86 86) u93 93),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2273,Z6146,Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R Z7027 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4298,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1761,(R (R Z5338 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2581,Z6410,Z2581,Z2581⟩,⟨Z3317,(R Z7168 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z917,(R Z4554 u106 106),Z917,Z917⟩,⟨Z1963,(R (R Z5575 u29 29) u93 93),Z1963,Z1963⟩,⟨(R u53 Z2724 53),(R Z6694 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R (R Z7331 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3839,(R (R Z7538 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R Z4824 u29 29) u78 78) u93 93),Z1182,Z1182⟩,⟨Z2151,Z5872,Z2151,Z2151⟩,⟨(R Z2910 u128 128),Z6895,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4133 u29 29) u86 86) u93 93),Z7761,(R u65 Z422 65)⟩,⟨(R u96 Z1439 96),(R Z5164 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6222 u47 47),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3072,(R Z7065 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4386 u29 29) u93 93),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1817,Z5409,Z1817,Z1817⟩,⟨Z2635,(R (R Z6490 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3378,(R Z7199 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z986 4),Z4600,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R Z5671 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2745 117),Z6736,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3686,(R Z7384 u46 46),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36247 ok36247)
