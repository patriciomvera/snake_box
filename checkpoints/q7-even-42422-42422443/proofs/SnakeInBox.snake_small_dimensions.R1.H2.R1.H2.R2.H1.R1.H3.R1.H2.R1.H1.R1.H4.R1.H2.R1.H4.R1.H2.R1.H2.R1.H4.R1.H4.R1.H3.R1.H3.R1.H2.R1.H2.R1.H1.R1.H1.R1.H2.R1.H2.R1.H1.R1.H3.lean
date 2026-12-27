import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 139648580960340) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7969822198936891752496) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 7010555458514021908492) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419347121) (lf 972881979022753852) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5570224147) (lf 17046757502) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 7527091336166825705524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544308436063486623812) (lf 1153025968144105492) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1007707)) (node (node (lf 12550660251) (lf 94568603877420) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 8855473083357955145782) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 990893083829141536) (lf 14967070879) (lf 14967070879)) (lf 3162383))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 113261241024556) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 84669039607834) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 990896383437815856) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 10604306437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 138550679928886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858300559) (lf 1153043559793541132) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 140752387293244) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 837769595309211702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 7600977391653600460852) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 792716001816215574) (lf 14161600663) (lf 14161600663)) (lf 1153060609606975708)) (node (node (lf 14832378011) (lf 17046945918) (lf 14832378011) (lf 14832378011)) (node (lf 11658900734477227950124) (lf 9371873833230728282170) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 193519952724000) (lf 8560145022098342395936) (lf 193519952724000) (lf 193519952724000)) (lf 3293463))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 8043600165833586163756) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 120958627897400) (lf 14564335817) (lf 14564335817)) (node (lf 1941677) (lf 1153043562209460272) (lf 1941677) (lf 1941677))) (node (node (lf 113810124955787) (lf 131951999639664) (lf 113810124955787) (lf 113810124955787)) (node (lf 1080961228892078224) (lf 13691191372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 990893082621181966) (lf 1712209) (lf 1712209)) (node (lf 1126035163149123762) (lf 1153040265016705092) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12282159251) (lf 1144026464598868044) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1135006070466052148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564262040) (lf 792718200839471130) (lf 14564262040) (lf 14564262040)) (lf 140204310257855)) (node (node (lf 105014166282395) (lf 981884784928833590) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228358193) (lf 927853681478058060) (lf 4228358193) (lf 4228358193)) (node (lf 57731273252903) (lf 792723698397610020) (lf 57731273252903) (lf 57731273252903)) (lf 3326247))) (node (node (node (lf 598033) (lf 3457393) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 8486430109994477797420) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 6789041407241773760524) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 1153030368606601272) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 12483354682) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 1153006176934510612) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800631) (lf 1153043564893814872) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 1135026961925505114) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 7600977392753112088630) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675162) (lf 7010501426313609642016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260675)) (node (node (lf 122608365592727) (lf 112160789921868) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624713411) (lf 981897976518230094) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 828753594928267302) (lf 62129454243881) (lf 62129454243881)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1135026963469008986) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9298240003512342544486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 1153022671488221232) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 131953475846196) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 1153022669072302092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 1044942872669356092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 918833285130780677) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486509076) (lf 1153040261795479572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056411)) (node (node (lf 12550627467) (lf 1144008873956327468) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 1144014369366933558) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587343) (lf 936836688792485920) (lf 17114587343) (lf 17114587343)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 11543707692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 90166597746724) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 1153029268558086192) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 1294341) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 12482936890) (lf 3288703017) (lf 3288703017)) (node (lf 122609573945487) (lf 1153006176531857422) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7969930293024530235454) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 1144014369970962486) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 918833288083767348) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577519767) (lf 1153022669743390742) (lf 16577519767) (lf 16577519767)) (lf 69826438225983)) (node (node (lf 10805747853) (lf 927840489888661556) (lf 10805747853) (lf 10805747853)) (node (lf 8523341879) (lf 1144016568389894202) (lf 8523341879) (lf 8523341879)) (node (lf 15906709701) (lf 1153030366995988512) (lf 15906709701) (lf 15906709701)) (lf 3244315))) (node (node (node (lf 319495) (lf 3211625) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 8043618180232095678508) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 138001460478012) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936849882932019256) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 139648581034110) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959873587) (lf 119860592590926) (lf 3959873587) (lf 3959873587)) (node (lf 7583965261) (lf 7674701296663068655630) (lf 7583965261) (lf 7583965261)) (node (lf 8121131061) (lf 1153040265150922822) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1080977169327194190) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 9371927873127721943092) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844703002650) (lf 140747823611930) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445881521099733975230)) (node (node (lf 122606352326807) (lf 1135007172259708982) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228259873) (lf 8855419052257054507084) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 855774093315112996) (lf 131407277777095) (lf 131407277777095)) (lf 3522861))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1153003977374351372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992432) (lf 1153035866164822072) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 13825531982) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 139652607492186) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 7010483405318030360596) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 1153049062854688862) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877013) (lf 1144040758250029158) (lf 14563877013) (lf 14563877013)) (node (lf 101717040758936) (lf 9371864823832450269238) (lf 101717040758936) (lf 101717040758936)) (node (lf 139103053766861) (lf 6789194540624220913696) (lf 139103053766861) (lf 139103053766861)) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 113260301549646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 9371981930616901648462) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605859799080) (lf 999890383050080294) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3244349)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1135039058096914544) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1144052852273938552) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133264657432618) (lf 936845484885508144) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1153025967607234572) (lf 52232238784583) (lf 52232238784583)) (node (lf 8892402629997261095088) (lf 120960238354492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 98965106884660) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 7527109350565335220276) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054535) (lf 6789122477532624715798) (lf 14967054535) (lf 14967054535)) (lf 14020088513050675347516)) (node (node (lf 120407194820755) (lf 13691502668) (lf 120407194820755) (lf 120407194820755)) (node (lf 8389107771) (lf 8486421110491804434490) (lf 8389107771) (lf 8389107771)) (node (lf 1144036915530023070) (lf 1044923081459990560) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 138000520937520) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 8191291214212866113584) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 98966650806324) (lf 13758505101) (lf 13758505101)) (node (lf 7583703057) (lf 12483231802) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1153011674090078222) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 990910678028714046) (lf 2007251) (lf 2007251))) (node (node (lf 1252013892092182534) (lf 1080966174210916410) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105015642841239) (lf 8043708256622689763380) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 7969849206241004863510) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 14093884496544365527102)) (node (node (lf 87971266199692) (lf 1080962877219536948) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866527) (lf 9371927876426256826426) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906414757) (lf 990910676015448096) (lf 15906414757) (lf 15906414757)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 7046897705) (lf 9371783753541599313964) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 118753900298300) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 1044936275599523896) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 1035922481355735084) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 138552290541646) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 1153029266276384782) (lf 132505178595533) (lf 132505178595533)) (node (lf 2072821) (lf 990910679236673616) (lf 2072821) (lf 2072821))) (node (node (lf 2214797333) (lf 119855827861588) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 1144013269855305780) (lf 3825639465) (lf 3825639465)) (node (lf 122610379350219) (lf 8191291202118238208026) (lf 122610379350219) (lf 122610379350219)) (lf 17249059068)) (node (node (lf 87421577519247) (lf 102265185271866) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825606689) (lf 9298239989218691383372) (lf 3825606689) (lf 3825606689)) (node (lf 1108016365787996358) (lf 1153035864822644772) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3506485))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 10994520700901422022666) (lf 8855419034664868462636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301387) (lf 720652910220017676) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192074449) (lf 999920075904106552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 15436128358) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 139653412798566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794259) (lf 792714902304587796) (lf 1794259) (lf 1794259)) (lf 66527500640313)) (node (node (lf 7969822190145161576596) (lf 139647037456504) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 32439015923739) (lf 9371873831031705026614) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944780) (lf 7969786161343779700768) (lf 138553297944780) (lf 138553297944780)) (lf 3260681)) (node (node (lf 1318945) (lf 113260301844558) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9372081009808703979598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145161) (lf 1153030367398641702) (lf 16175145161) (lf 16175145161)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 98967589650476) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503843527) (lf 78071969841166) (lf 15503843527) (lf 15503843527)) (node (lf 1941675) (lf 1044931877553012784) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 119858981978166) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1153035863212032012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 999917870841004092) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 1135006071204577332) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855274923874838855732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564253847) (lf 1153009475603660822) (lf 14564253847) (lf 14564253847)) (lf 141304224719069)) (node (node (lf 120409073868939) (lf 15436333158) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 8043708259921224646714) (lf 4094074925) (lf 4094074925)) (node (lf 5973352481) (lf 7674701306558673305632) (lf 5973352481) (lf 5973352481)) (lf 3162391))) (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 9297969755648862617644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 101161714024504) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 8560262124484747264048) (lf 16175177933) (lf 16175177933))) (node (node (lf 1215980696489771014) (lf 113260301967438) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 97318323159184) (lf 13690896460) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781587041621250719886) (lf 792711603769704462) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 140752253861950) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 1080976069815566412) (lf 10671562903) (lf 10671562903)) (node (lf 135801968320663) (lf 9371873829932193398836) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1153040261929697302) (lf 5973385289) (lf 5973385289)) (lf 141304358953151)) (node (node (lf 120956615032972) (lf 837769596852715574) (lf 120956615032972) (lf 120956615032972)) (node (lf 1144019321196298398) (lf 1144016568390189114) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 129757942939812) (lf 140752253616160) (lf 129757942939812) (lf 129757942939812)) (lf 3211559))) (node (node (node (lf 204805) (lf 3285391) (lf 204805) (lf 204805)) (node (lf 15637749927) (lf 918828890037256236) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 17180680252) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 990896383974686776) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 12080701492) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 16107044948) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 140752253468686) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523817079) (lf 1153043564356943952) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972959257) (lf 138547525812308) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 8043618185729653817398) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 140752253567002) (lf 121510733373595) (lf 121510733373595)) (lf 3162371)) (node (node (lf 122606218076303) (lf 102265185566778) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969377509408) (lf 1035941170838667342) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1108016365720617126) (lf 792724797909237798) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 1135001672419835948) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 1153011673955860492) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 1153049060304551992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1106040) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 16912449656) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 1153022669609173012) (lf 14698569875) (lf 14698569875)) (lf 13872496543862660726840)) (node (node (lf 1270046982567772170) (lf 810742501530304556) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178115550791936065562) (lf 8486484158687564480566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604047) (lf 828750296393383968) (lf 8523604047) (lf 8523604047)) (lf 3195149)) (node (node (lf 10805829777) (lf 126454441230420) (lf 10805829777) (lf 10805829777)) (node (lf 13490495683) (lf 1144046255204073556) (lf 13490495683) (lf 13490495683)) (node (lf 893027) (lf 140752253665318) (lf 893027) (lf 893027)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1035947771666677850) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1135026961187274842) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007727) (lf 990893084902883376) (lf 1007727) (lf 1007727))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 113261777895476) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 1153018271025725452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 999903577189630012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570256915) (lf 819754097288069172) (lf 5570256915) (lf 5570256915)) (node (lf 9002839869819446395028) (lf 7600878312461798129716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544182333624451366932) (lf 8191291198819703324692) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1007675)) (node (node (lf 14698143899) (lf 981879287370694700) (lf 14698143899) (lf 14698143899)) (node (lf 1126004372998078634) (lf 1035927977907241014) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612367) (lf 8191183119025716002848) (lf 140202699612367) (lf 140202699612367)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 11543412780) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 828750299010629664) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 8191210149419573297200) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 8926167047) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 139650191573046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609573945543) (lf 1153049057351761932) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 140753058463804) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 1035927978913873974) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 918833285667848244) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1153018271696814102) (lf 16577716423) (lf 16577716423)) (lf 1153060609606910172)) (node (node (lf 10403094669) (lf 819754098831573044) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 1080966172667183162) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1153025968949411872) (lf 843875) (lf 843875)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 8855256905078282829868) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 140749837197368) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 1153049059767681072) (lf 16980484301) (lf 16980484301))) (node (node (lf 711647915559436422) (lf 10604306552) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 8191183109130111352846) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 140752253911108) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 113258758045774) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1144013269855010868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1153018271965249562) (lf 1794139) (lf 1794139)) (lf 140203773386943)) (node (node (lf 122606352326811) (lf 1035927980457377846) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358177) (lf 9371873843126332932172) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798918) (lf 7010555471708161441828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244331))) (node (node (node (lf 335897) (lf 3482023) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 8855364991469339918380) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 1152999579327774732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 7969930289725995352120) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 13691297868) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 131956025983066) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360118928) (lf 6051252713483388846100) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 1153049062452035672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1144034161180262490) (lf 14563877015) (lf 14563877015)) (node (lf 101717040857256) (lf 8043699250522946633782) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956933029609626) (lf 1153011675298037792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479)) (node (node (lf 122608365592719) (lf 981896879556739148) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161584323) (lf 9298140911126400680014) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 8560118003799113007142) (lf 66527500755017) (lf 66527500755017)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1144034162723766362) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1144040757646000230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811051) (lf 855780690384879664) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 12080578612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 855760899175579660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419117745) (lf 140750642249788) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 918833285130780679) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 8855256909476329340980) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967054547) (lf 140752253517844) (lf 14967054547) (lf 14967054547)) (lf 2056379)) (node (node (lf 14698111115) (lf 12080889908) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9372080996614564446262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14966972575) (lf 972865486348320800) (lf 14966972575) (lf 14966972575)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 91266109374502) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 1153030368069730352) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270329483268) (lf 1294469) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 119859250413626) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 6789122473134578204686) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 990906279982137406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 918836587625283642) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621060294) (lf 855766396733718550) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 14093884496544902529118)) (node (node (lf 14832378005) (lf 98966650388532) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705591) (lf 8855419042361449857082) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443580613) (lf 990906277968871456) (lf 16443580613) (lf 16443580613)) (lf 3277083))) (node (node (node (lf 581639) (lf 3228009) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 8855274919476792344620) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 107758783856700) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 972878680487854136) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 11543814188) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 126457662455886) (lf 3959840787) (lf 3959840787)) (node (lf 7583965257) (lf 7969849201842958352398) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 140752253927494) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 113258758340686) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 9298239976024551850036) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844702937114) (lf 7674701303260138422298) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9445881521099197104318)) (node (node (lf 105014166282383) (lf 1144014371514466358) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094107697) (lf 981896877006602316) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288167) (lf 999889283538452516) (lf 135805324288167) (lf 135805324288167)) (lf 3260721))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 94566053740588) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1153006176397639692) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510795824) (lf 990910677626060856) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1089620) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 131956831289446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 8191075026037589147668) (lf 6107603027) (lf 6107603027)) (lf 2023655)) (node (node (lf 12416458905) (lf 1135039056553410672) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 8043708257722201391158) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832853197) (lf 792721499374354464) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 981897979068366926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 945866985711370435) (lf 9298239990318203011150) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16175145191) (lf 1044926379994873894) (lf 16175145191) (lf 16175145191)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 138549069316216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 16845135932) (lf 15503794375) (lf 15503794375)) (node (lf 1958125) (lf 972874282441343024) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 8191237151226128269324) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107209818288) (lf 999913472794427452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 7600896326860307644468) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577716441) (lf 7010483406417541988374) (lf 16577716441) (lf 16577716441)) (lf 1711436586065756220)) (node (node (lf 102815008776331) (lf 13825720398) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 8855355991966666555450) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376071249) (lf 140748226265120) (lf 6376071249) (lf 6376071249)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 7600869300864496861228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 140749300326448) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1153035865627951152) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 100066162434102) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914660876304) (lf 138550948364346) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405532684431) (lf 7305658328797149446158) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 8191327250706466537534) (lf 2007219) (lf 2007219))) (node (node (lf 87421443301523) (lf 102263642062906) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 8855364995867386429492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568620961942) (lf 1153025968278323222) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 115457101795695841518534718)) (node (node (lf 990879889287708812) (lf 98966650683444) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551833759) (lf 8855473085556978401338) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443285669) (lf 8191327234213792120864) (lf 16443285669) (lf 16443285669)) (lf 3260709))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 7600977387255553949740) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 14764761148) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 140749836877880) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 1080958477629521964) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 139651802185806) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 1153030365788028942) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549813) (lf 1153040265822011472) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 131950455947348) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 9372080995515052818484) (lf 3825639449) (lf 3825639449)) (node (lf 122610379350171) (lf 1153035864151556122) (lf 122610379350171) (lf 122610379350171)) (lf 141304291885296)) (node (node (lf 105014032031895) (lf 981886983952089146) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969646010416) (lf 1144026463994839116) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1108016365787996326) (lf 1153040262869221412) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3522869))) (node (node (node (lf 1253509) (lf 3375481) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 981879284820557868) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 7010483400919983849484) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 1044956072177893432) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 16107110512) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 8191147083631627206676) (lf 1728707) (lf 1728707)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 1144052852743716988) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1080963973643927606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 990888685782564896) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 270361) (lf 1135020366399242318) (lf 270361) (lf 270361)) (node (lf 11953832472922519257092) (lf 1035947767908483156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145129) (lf 1153035864956862502) (lf 16175145129) (lf 16175145129)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 100067101294636) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 140754333843470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056431) (lf 140749300006960) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465358) (lf 8191327223218675843084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 140751984590908) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 1144013270325116980) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 837768494790950964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667223) (lf 1153011674626949142) (lf 16577667223) (lf 16577667223)) (lf 141304224653533)) (node (node (lf 8043618172539877081226) (lf 16107421808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107765) (lf 8855364999165921312826) (lf 8389107765) (lf 8389107765)) (node (lf 193520355442768) (lf 7969849211738563002400) (lf 193520355442768) (lf 193520355442768)) (lf 3211543))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 9371756731943835041836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 101163324637240) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 1153040263674527792) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593089371192508422) (lf 10604306516) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131953275011240) (lf 119860458373196) (lf 131953275011240) (lf 131953275011240)) (node (lf 8781650092566125297806) (lf 7010555459613533536270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 1153043563148984382) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 112159246712908) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 981883680853753908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 140752253534230) (lf 8120901717) (lf 8120901717)) (lf 141304358887647)) (node (node (lf 120957017686156) (lf 918834390145531958) (lf 120957017686156) (lf 120957017686156)) (node (lf 139650796044446) (lf 9372080998813587701818) (lf 139650796044446) (lf 139650796044446)) (node (lf 134155989450916) (lf 8560289137286418513952) (lf 134155989450916) (lf 134155989450916)) (lf 3227943))) (node (node (node (lf 335877) (lf 3375473) (lf 335877) (lf 335877)) (node (lf 11879653541) (lf 9371864818334892130348) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 17181925436) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1153025970560024632) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288604689) (lf 12214902838) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 983124) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 1153043559927758862) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 1153049061915164752) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155865) (lf 139647037456468) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 8855274924974350483510) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245066907) (lf 1153043560733065242) (lf 122610245066907) (lf 122610245066907)) (lf 3187075)) (node (node (lf 122608365592731) (lf 1135009371282964538) (lf 122608365592731) (lf 122608365592731)) (node (lf 1597507) (lf 1080977167783460942) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7969786164642314584102) (lf 1908841) (lf 1908841)) (lf 3326265))) (node (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 9372080991117006307372) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 8191102043237306908684) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 882809985133166652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 16912523388) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 17046683768) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 855765297222090772) (lf 48933972369429) (lf 48933972369429)) (lf 13872496542763149099064)) (node (node (lf 1270064574753816586) (lf 819749700785061932) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124557991190806554) (lf 981884782378696758) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 7010591498306157215776) (lf 69825364451407) (lf 69825364451407)) (lf 3244301)) (node (node (lf 88521290481808) (lf 131951999451220) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758931139) (lf 139646433427540) (lf 13758931139) (lf 13758931139)) (node (lf 1007725) (lf 828759092486406192) (lf 1007725) (lf 1007725)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 11476967587) (lf 1080983767940464730) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 1144034160576233562) (lf 56630151012419) (lf 56630151012419)) (node (lf 909387) (lf 8191183127821809025072) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 12080283700) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 828739301277106188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419314385) (lf 1044939574134423612) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 837768490630152199) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 819754093865517108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308436063486623764) (lf 1153035863748902932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2072827)) (node (node (lf 12550627475) (lf 94568604172332) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 9371981917422762115126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245034143) (lf 1153022670414479392) (lf 122610245034143) (lf 122610245034143)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 119858310889516) (lf 12148088997) (lf 12148088997)) (node (lf 7047028807) (lf 87967574491168) (lf 7047028807) (lf 7047028807)) (node (lf 1126030764565676202) (lf 1153025970023153712) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 9887652990688889487364) (lf 8926461959) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 112162668904506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405666967751) (lf 1153002877996924942) (lf 131405666967751) (lf 131405666967751)) (node (lf 811091) (lf 8191246185913173721150) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 1080963975187660854) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091735) (lf 8043699249423435006004) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 828744798835245078) (lf 14966907031) (lf 14966907031)) (lf 1139548161054703836)) (node (node (lf 14832328853) (lf 837768497341087796) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 102262635135034) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 8191237162221244547104) (lf 811075) (lf 811075)) (lf 3162395))) (node (node (node (lf 122887) (lf 3457383) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 7527109346167288709164) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 140749837393976) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 855785088431390776) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600770206283894702214) (lf 138549069406332) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691421747) (lf 139651667968076) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1153022669206519822) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389599349) (lf 1153043563551637572) (lf 8389599349) (lf 8389599349))) (node (node (lf 6715326495144419672198) (lf 981897977524863054) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 981883682867068980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1153022670011826202) (lf 52232909905947) (lf 52232909905947)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 1080963976731164726) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228325425) (lf 112158239785036) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 8560081973902582349860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405))) (node (node (node (lf 598041) (lf 3539313) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 927836089292013612) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 990906279579484216) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 13691314252) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 14630715482) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823360086160) (lf 6789122476433113088020) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783975) (lf 140752388325470) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 126452897874022) (lf 10805780629) (lf 10805780629)) (node (lf 101717040857240) (lf 8855355989767643299894) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224362949183415074970) (lf 7010510433512864399392) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 1080976071359070284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624729795) (lf 1035941172046774350) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 1153022670817132582) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 126454441377894) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 9372081023002843512934) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1007659) (lf 882802288551755824) (lf 1007659) (lf 1007659))) (node (node (lf 2885804043) (lf 3473789) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 138550545711156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 999876089398919180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014928) (lf 140750776483900) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 927840484519739399) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 9297978767246163886132) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564352199) (lf 1153043560330412052) (lf 14564352199) (lf 14564352199)) (lf 2072701)) (node (node (lf 14698373275) (lf 12215107638) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 7600977394952135344186) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 120957016965152) (lf 17114587295) (lf 17114587295)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 10846928731713944436742) (lf 139649520484396) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973352521) (lf 96763667513392) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 7969930285327948841008) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 1294343) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672337) (lf 126456320278586) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439695047) (lf 7010483402019495477262) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023669) (lf 8191291221909447508030) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 102263641767994) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 9371864822732938641460) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878626533526) (lf 140747555176470) (lf 999917878626533526) (lf 999917878626533526)) (lf 14093884496544902529086)) (node (node (lf 14832377997) (lf 981883685417205812) (lf 14832377997) (lf 14832377997)) (node (lf 105015911309471) (lf 981886981401952314) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580581) (lf 8191291205416773091360) (lf 16443580581) (lf 16443580581)) (lf 3178789))) (node (node (node (lf 1171591) (lf 3260777) (lf 1171591) (lf 1171591)) (node (lf 3825606697) (lf 837764096744439852) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 108858295500860) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 120958627577912) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 11543830572) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 131955220676686) (lf 12282405043) (lf 12282405043)) (node (lf 7583965201) (lf 8191210130727875624974) (lf 7583965201) (lf 7583965201)) (node (lf 8389566517) (lf 1153043563685855302) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1135020364855738446) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 9372026952319524274228) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388194831515674) (lf 7969849208440028119066) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9408965512754617893054)) (node (node (lf 122606352326799) (lf 918836589168787514) (lf 122606352326799) (lf 122606352326799)) (node (lf 4094107681) (lf 9371927886321861476428) (lf 4094107681) (lf 4094107681)) (node (lf 128108608413863) (lf 140748494700580) (lf 128108608413863) (lf 128108608413863)) (lf 3391797))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 3959775267) (lf 1135001672419541036) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 6493974566855176880140) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488242360368) (lf 8191327247407931654200) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 1106004) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 15436021862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 1153009475469443092) (lf 6107586627) (lf 6107586627)) (lf 16577781943)) (node (node (lf 14563942553) (lf 1144046255808168048) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 927841586850152502) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 7010555469509138186272) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 1035941174596911182) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 1135020364117508174) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 140748628918310) (lf 15638257865) (lf 15638257865)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3490127) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 139648580960376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893165251) (lf 76972458213388) (lf 13893165251) (lf 13893165251)) (node (lf 2056429) (lf 120958090706992) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 113261912113206) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 1153029266142167052) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464106941382832) (lf 140751447654460) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 1080962875676033076) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 837768492375031860) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054487) (lf 7969714098252183502870) (lf 14967054487) (lf 14967054487)) (lf 1711436586065690684)) (node (node (lf 120407194820747) (lf 1294420) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860085) (lf 918836586618650682) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376071201) (lf 7231979448788838760480) (lf 6376071201) (lf 6376071201)) (lf 3293461))) (node (node (node (lf 106501) (lf 3375457) (lf 106501) (lf 106501)) (node (lf 127005875298467) (lf 810742496564248620) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 140749300523056) (lf 14027399367) (lf 14027399367)) (node (lf 1974509) (lf 990910677089189936) (lf 1974509) (lf 1974509))) (node (node (lf 7527046280383705464964) (lf 102265185689658) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 8191102044336818536462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 1153040264614051902) (lf 2056439) (lf 2056439))) (node (node (lf 100615582834835) (lf 1135009369739460666) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 927840487338524724) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 1153030366324899862) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 141304358953199)) (node (node (lf 120957017735316) (lf 1135006072748081204) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015844192414) (lf 9371981919621785370682) (lf 105015844192414) (lf 105015844192414)) (node (lf 134156258181316) (lf 1153040262600785952) (lf 134156258181316) (lf 134156258181316)) (lf 3309861))) (node (node (node (lf 204807) (lf 3391851) (lf 204807) (lf 204807)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 122052435230780) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 7674701319752812838968) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 1135001672419213319) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 14630469716) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595529) (lf 1153035863346249742) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007221) (lf 999920077514719312) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 8053751815) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 7527109351664846848054) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 8191327230915257237530) (lf 121510733439179) (lf 121510733439179)) (lf 17249059056)) (node (node (lf 122606218076311) (lf 1035930179480633402) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441185969646010400) (lf 9372081008709192351820) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1071984270166769830) (lf 140752253648932) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3359031))) (node (node (node (lf 1384581) (lf 3408249) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 9298140892434703007788) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1153009474932572172) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 140752253812792) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 16107217008) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 1153018271562596372) (lf 1728659) (lf 1728659)) (lf 13872496543863466164280)) (node (node (lf 50031738707987) (lf 1144052852877934716) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 100063611879478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087631) (lf 8191147090228696973344) (lf 6376087631) (lf 6376087631)) (lf 3326217)) (node (node (lf 270353) (lf 1144027565653999694) (lf 270353) (lf 270353)) (node (lf 11953868501719538221060) (lf 1080983764853276756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080992019110232232) (lf 8560262118987189125158) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 102266124582956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 81370504724500) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 7674701315354766327856) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 131953610063926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858300615) (lf 1153040261258608652) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 122060555403324) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 1144013269854748679) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091763) (lf 9297996781644673400884) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 747680005542428694) (lf 14967005383) (lf 14967005383)) (lf 9445872513900345131228)) (node (node (lf 10805797013) (lf 1294456) (lf 10805797013) (lf 10805797013)) (node (lf 8389107757) (lf 927843785873408058) (lf 8389107757) (lf 8389107757)) (node (lf 193520355442720) (lf 990896382364074016) (lf 193520355442720) (lf 193520355442720)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 7527091331768779194412) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 855785090914435128) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 999920075367235632) (lf 2072813) (lf 2072813))) (node (node (lf 1216014781350232070) (lf 119857371734106) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 131953275011216) (lf 126457528238156) (lf 131953275011216) (lf 131953275011216)) (node (lf 8781650092566125265038) (lf 1153018271159943182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 1153049060707205182) (lf 2056371) (lf 2056371))) (node (node (lf 100615985488019) (lf 1135019265344110668) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1080962874132299828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1153043560464629782) (lf 5973385241) (lf 5973385241)) (lf 141304358887615)) (node (node (lf 88521357615255) (lf 927841589400289334) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796011678) (lf 8043708269816829296716) (lf 139650796011678) (lf 139650796011678)) (node (lf 134156257886372) (lf 1153043561135718432) (lf 134156257886372) (lf 134156257886372)) (lf 3260711))) (node (node (node (lf 204817) (lf 3408241) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 927836086876094508) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 140754334236734) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 1153029269094957112) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 12214919222) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 16912449620) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360118984) (lf 1153049057485979662) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121147447) (lf 999920078051590232) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 1080983766396960858) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 9297996782744185028662) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610245001371) (lf 6789140497428692369440) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 105014031999119) (lf 1144016570537721914) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 1144027563506171982) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 8560081975002093977638) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 1384601) (lf 3506553) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 100067638165556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 6789194529629104635916) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856689) (lf 891817184522125372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (node (lf 828761849185206420) (lf 139654889193596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972254741) (lf 999880487445430292) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 10671579283) (lf 837764099294576684) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 9298140897932261146678) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070927) (lf 7674674284960909033504) (lf 14967070927) (lf 14967070927)) (lf 3260685)) (node (node (lf 1335331) (lf 10604183636) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 1144052852273938516) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 7010591507102250238000) (lf 893003) (lf 893003)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 119857371611226) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 9372081016405773746266) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909355) (lf 8560118009296671146032) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 8191183108030599725068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419314353) (lf 140750239547452) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 837768495797583924) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 8043600170231632674868) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544308434414017740820) (lf 8191327227616722354196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089211)) (node (node (lf 14698111123) (lf 1135001674701570092) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 1135007169977974838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202699612319) (lf 855771894291857440) (lf 140202699612319) (lf 140202699612319)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 131952938975276) (lf 12148121765) (lf 12148121765)) (node (lf 5436416069) (lf 1130507970812559392) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 8191237171017337569328) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 94568604295212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 113262180548666) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1153003977508569102) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 1153030369009254462) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1135007170716205110) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 8855355988668131672116) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716375) (lf 7969822184643240591382) (lf 16577716375) (lf 16577716375)) (lf 2089087)) (node (node (lf 14832328845) (lf 918833290633904180) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 1135009369000935482) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1153029267484344352) (lf 811043) (lf 811043)) (lf 3195163))) (node (node (node (lf 188423) (lf 3178857) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 837764094328520748) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 104460248924220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 882806686598266936) (lf 15906480301) (lf 15906480301))) (node (node (lf 927820697673220230) (lf 139648581017726) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 13825114190) (lf 3959857203) (lf 3959857203)) (node (lf 7583965263) (lf 140747018305550) (lf 7583965263) (lf 7583965263)) (node (lf 8121131093) (lf 1153035867104346182) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 999883785980313626) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9445881521099734106302)) (node (node (lf 105014166282391) (lf 100066162311222) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228325409) (lf 8486484170782192386124) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 1153018272636338212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 8560118009301034123428) (lf 9298086849239174463532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1153002877862707212) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 8191291218610912624696) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 13825515598) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 720657308266528788) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2089207) (lf 140753059414120) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 918834387595395126) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 1153012774809681952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 112160790216780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14161600707) (lf 9298194954321929224270) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757367775272) (lf 855775192826740774) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3440973) (lf 286731) (lf 286731)) (node (lf 801734203301724323) (lf 1135033560538775654) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12027736546106338197510) (lf 9372081028500401651824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 614443) (lf 891809487940714544) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 139650057355316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 140746884087820) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 972891874627551292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 98961684070407) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 9371765743541136310324) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352151) (lf 1153006177068728342) (lf 14564352151) (lf 14564352151)) (lf 1711436586065756268)) (node (node (lf 102815008776339) (lf 12483543098) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 8043699252721969889338) (lf 4094124077) (lf 4094124077)) (node (lf 140202699514015) (lf 999887084515196960) (lf 140202699514015) (lf 140202699514015)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 6862999537914772619308) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 96765278126128) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 990906279042613296) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 1294471) (lf 11611021453) (lf 11611021453)) (node (lf 7583703081) (lf 131953878499386) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1153009475066789902) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 1153035866567475262) (lf 2056437) (lf 2056437))) (node (node (lf 10256632912558071889926) (lf 981886982408585274) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 927840484922605620) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621060246) (lf 7674701301061115166742) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 14093884496544902398014)) (node (node (lf 14832279693) (lf 1035926880945750068) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 9298140900131284402234) (lf 140200551866551) (lf 140200551866551)) (node (lf 15637979301) (lf 1153035864554209312) (lf 15637979301) (lf 15637979301)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 9297996777246626889772) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 114355853721660) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 999900278654730296) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 927836086473162759) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 13825409102) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1153025967741452302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852433461) (lf 1153049061244076102) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 1135006070466347060) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350227) (lf 1153025968546758682) (lf 122610379350227) (lf 122610379350227)) (lf 141304359002353)) (node (node (lf 122608365609119) (lf 927843788423544890) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094042145) (lf 9371981929517390020684) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 1153025969217847332) (lf 135805189808295) (lf 135805189808295)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 3959775243) (lf 8486484153190006341676) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 6789122472035066576908) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 1153040264211398712) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 14630838362) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 8191093040436098662420) (lf 6107586579) (lf 6107586579)) (lf 2023607)) (node (node (lf 14564139161) (lf 138547525812344) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 9298086854736732602422) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 7674638256163890004000) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 8191210140077751713934) (lf 1080977170870698062) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 1144027563506466894) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 1153025969352065062) (lf 132506789404841) (lf 132506789404841)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 1144052854421438588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503777987) (lf 140754333827084) (lf 15503777987) (lf 15503777987)) (node (lf 1941707) (lf 999895880608219184) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 12214501430) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 8191291194421656813580) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818463007429755056) (lf 120960775290940) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 98964099989511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 8043618184630142189620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667271) (lf 8191075027137100775446) (lf 16577667271) (lf 16577667271)) (lf 14020088513050675347516)) (node (node (lf 120409073901723) (lf 14631026778) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 9371864826031473524794) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376005665) (lf 7305766425083811184672) (lf 6376005665) (lf 6376005665)) (lf 3326229))) (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (node (lf 819747502366670982) (lf 8043591158634331406380) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270279) (lf 140754334122032) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 8191327243009885143088) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 112160790339660) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 113263388508236) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191291231262545068174) (lf 1153012773601722382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023635) (lf 999920076306759742) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 112159246417996) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322647) (lf 9298086853637220974644) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1153035863883120662) (lf 1777753) (lf 1777753)) (lf 141304358953183)) (node (node (lf 120957017735308) (lf 1144013272002838580) (lf 120957017735308) (lf 120957017735308)) (node (lf 139650796044470) (lf 1135009369001230394) (lf 139650796044470) (lf 139650796044470)) (node (lf 134156258181284) (lf 999920074293493792) (lf 134156258181284) (lf 134156258181284)) (lf 3162407))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 12416524455) (lf 8855355984270085161004) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 127550328954940) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 7969849224932702535736) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 12080685108) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 15435874388) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595473) (lf 1153040261392826382) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 140752254009424) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 9060679764) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 837769591886659638) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 1153040262198132762) (lf 121510733439131) (lf 121510733439131)) (lf 17249042672)) (node (node (lf 105014032031887) (lf 1080966175754420282) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969645944864) (lf 981897974504915022) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1108013067185733798) (lf 6789194543922755797030) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408183))) (node (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 9371927868729675431980) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 7010501415318493364236) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419363505) (lf 1153043562746331192) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 1089656) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 139654083887216) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 828743699323617300) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466033208)) (node (node (lf 50031738707979) (lf 11544018988) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550600218) (lf 1144014369366638646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604059) (lf 1153018272367902752) (lf 8523604059) (lf 8523604059)) (lf 3178765)) (node (node (lf 10805829785) (lf 119857371365460) (lf 10805829785) (lf 10805829785)) (node (lf 11953868503918762827780) (lf 1135039055815114836) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 909421) (lf 1153040263003439142) (lf 909421) (lf 909421)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 112161729380396) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 82470016352278) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7969849220534656024624) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 12214796342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945547) (lf 140752253452300) (lf 122609573945547) (lf 122609573945547)) (node (lf 974947) (lf 17181671484) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 1144013270459334708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 9371783757939645825076) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 1153012774138593302) (lf 14967005335) (lf 14967005335)) (lf 1153060609606975724)) (node (node (lf 10805797005) (lf 16912728188) (lf 10805797005) (lf 10805797005)) (node (lf 68723570810925) (lf 9298086856935755857978) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520355377184) (lf 8191210140623480274976) (lf 193520355377184) (lf 193520355377184)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 819749695819005996) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 972878681226281016) (lf 15638012101) (lf 15638012101)) (node (lf 1941709) (lf 140752253747248) (lf 1941709) (lf 1941709))) (node (node (lf 113810124972175) (lf 126454441500774) (lf 113810124972175) (lf 113810124972175)) (node (lf 131953274978448) (lf 131955086458956) (lf 131953274978448) (lf 131953274978448)) (node (lf 8781650092016033906830) (lf 828740400788733966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1728691) (lf 1153035866970128452) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1144026464464650316) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 98964100251700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601361141784) (lf 1153009475872096282) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 141304358756543)) (node (node (lf 88521357615247) (lf 100066162016310) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358201) (lf 8855365009061525962828) (lf 4228358201) (lf 4228358201)) (node (lf 1892455) (lf 1153049058693939232) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 335889) (lf 3441009) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 8043708252224643252268) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 140751447810128) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 990900782021263416) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 12483338298) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 17046683732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 941365585509941392) (lf 1153003977911222292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 140752254074968) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 119855828107354) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 9371783759039157452854) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675210) (lf 738678303845810208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907)) (node (node (lf 122606218043535) (lf 927853684028194892) (lf 122606218043535) (lf 122606218043535)) (node (lf 13356277955) (lf 8855419053356566134862) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1153018272770555942) (lf 62129454243913) (lf 62129454243913)) (lf 3391803))) (node (node (node (lf 1646745) (lf 3539321) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 792710504258076684) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347153) (lf 936853181466918972) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422740499) (lf 17046741118) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296319140) (lf 6863008549512073887796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327403610133) (lf 140747420958740) (lf 64327403610133) (lf 64327403610133)) (lf 1040507)) (node (node (lf 10671579275) (lf 918828892587393068) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 9371927874227233570870) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587355) (lf 7969822190140798730272) (lf 17114587355) (lf 17114587355)) (lf 3326221)) (node (node (lf 2617548835) (lf 138549069316180) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1035947769116541018) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892971) (lf 7674674293757002055728) (lf 892971) (lf 892971)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p34407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a82ec6510b851dbe438876f00d1205e40b8068a06f01a481b8212a0b70584041479991021e6282cc16b208921a644488690d551dc63b880688f1f220c3c7505780d2029482ac7790ed9414e07b8130a0a3058c0a2504f874e2bf2826c31911321f6643c87d8a09721e4435c86b0d551f3644487cc8f0322043c04b5d874e0ea45ae477991061de2824c1430681411e0b6904581de020a821c0f10105410605782a0a07f1de4441879aa07b011c3cd8130a0770fb4280503980d2085481bc7af0ed91dc63b8811f10b21e4a40bc76f10e2205a81ac26105711ec643887b0a0671c1c818c70b077540be07380829df33be41e9502d82de020a387cefb0d9617f4387502b848e084a814c5650c4a13e427b8277204f09cc019502581e207ec03f84e4a0470604784502185ba0b6c22b47e78fce1fd4418501f8e0e1b9432e8746a03b1c0c1d5883a9e773cec413501b81de07ea7fccff90e8d205641e8814a03303cc04150178fea1f9a80ac4410a59211643188448e5b1bfc39686a306e5404e7a088849f331c0c1d28f98a02303cc27380810581403e385871f0d660e0a806c889106d402e36f86510e554026775900784c20daa802c4d10971400e2288482a00310fc0414fff8e163bc41c48ef305b60b747e14ffd8c6e1d523d2c8810f493e167c280689de31c2c311827904f63bc27fdc44501051da63b487c49f6b19347da4ff98d720e0a42bc64d0e55184642b86109fef19643a24ff58c76116c7ee4ff38dce1d127e0c70b0d7e0b6c16e8fc10acd1d8e3b188869fe313143354fb985aa3e827d5c701089a18bc7d54fb58e0220a47dc8fb49fc706047f14e71879a39c27f7c6471fd53fb613a8feb81660a827dcc8270e561da434c8fb89fd322544134fb58e02152c2a486051f691cc637f873083331c2c13d819907113f9e32a87308e9719643a54893910e22243f7483b8dc21cba414c6fd1126225c3b48763110a20a47f347658eca20ea7f3c54b0a9217f434d870e9fcb0f346de4fe38e160b541d683849fc31c2c1d8874c857b098c15c42bb857a01e415d4fdf8e16065c7d945338dde050c1a2452d8a661adc2964fdd8cb618927edc45d08b200ca7ecc6ff0e1e3f5e7c48fd58dfe1b7c328872c8b8f168c2e34fd38cbe3f4620c8fcf8dd617627e6c6cb167d3f2e3a787469f93096412985b690a71da44298610905f1d944174fc78af6113c32a86ff0d321a6c39584e30a8d3f1644488289f8711847e0c45f0065115e22b845300653efe39584e389c620a27dec09f07d204540194fbb8c8a0a727dcc8850e1d3ede15586689087210c44c4fb58d421caa7d9c4f10b02159a7d8c88d1023218c4084faf8cd23eb6443888910b91d6e3ad878101753eae44b87631052224c3b488850e1e1a6c2a34fa98dfe1cb27d3c6d10c7a16da7d2c6411ec93e863778fa09f4702cc14f4f899f12224a7d0c143067d3e7e35f8534908721e4421436586ca18427cec611105a218c42b4f9b81660a8a7ccc2c906e53e5e3148f958dfa1c3a7c9c43d0a813e4627886ef0b02050c29a472b8dfe1caa7c7c16f06d53e36263866a9f17209c7c4c89511093e1e082812a846f014411b4f8590b21dc2183c3df08350bf617e86b3060d3e0e0288255046d3e0619383689eff042c08486c080b7017c02d808901493df616783829ef71bbc0a24f798d721afc2954f778a16144c3604f75807e059c0414f73840608a47b8c6d506013dbe028827304713db66cb84251b413dae7b286250e12066a7b4c25504a60a727b3c20904f93d9638582750c493d8e0b784451ebd3d8601e829908fe02d27afc05104ae020a2aec55d0c493d7622a86248a3b148c28e86c09eb71a142734f5980a610e40414f579b7e19946d74f558e0e1b943604f53833a0c123d7c8830f5d3d3e1298f4e9ea305ac0fd4f4f80a2080c11d48039102200a38bc769110a1c5a7a6c6fd0fba1f943b48765110a20bc2a4854b0d3617f438b4f4b84ea0a8c0d383889e931c1431e86d10e3d3d1e22180829e8b22143b487dd10ce0dcc30586aa9e8717e42ff86ab06e621ac43c87e09e8322543ee4f3f8dfe0b24370837b1e2e1cb279ecf1f0b353cee44a883489c71d8c44b44dd89ba01ec2714f398986112c2354eef9dde159a79bc41500653cd673d8c8b08ce39fa799c4c30b3d3cc61a483d49e5b1c242b58f2c9e5f0b3c1824f2b8ada060c3828f2a9e5b060c795c5811e5313c42b04f278f3a21c43c24f258dde1b02791c70908aa1592790c6ff0caa113c39586a10a8d3c063848f008fe71c1432184550e4a1ac42b247678ece1fca78fcef710693c7638a85ff06e53c6e38484f10afa116c2af4f198e1213c42be845b0acd3c4e3668631073e1c423efc6ff1e261da44428f0f0fbe1d8c44b872f0e621a642fb87109e1f0dd434e8f0e9e2f225c78ac8890fbd3c4e37f87dd11260dd4351872e9e23130c2cd4f0f86ee17fc3884f0d887e17d2785c6ff104e20a43b48763110a225c38785f70e553c2613a83869e0f176c37a4f0585aa0ef2781c53b0ded3c0622d84f10acd2156308889706cb222442a436386ca01f41b14eff8d8a18bc3884efd8d920d5437b4efb8e0213ac2a34ef98fda3bde44a88929deb18c41ce87149de7159435f83889de31594777c4f709f200ca776c6e90e993bae03b807d0581) (ReplayFast.packedGroup 6 0x443613a8382a21711542b58564902f0b3c36044cf885e094440b84cea2130d541765107912e1d8c7ca51058ade1c92881c2751ef9440610e829c9e1713ac78550ff883212d287ec3e307fd43ee372865d0e8943e632380b3091143d6318839d0e213c2e365870f1e16151c44b90f4a1ef3bdc2a390f58c0a1caa879c82f0a9143be2e885d70c263f248778236a1e33e243884207840e08a2877c2030b6d43b685784c3211f423c44750eb8e2243a68098374a1cf19743728437088a1742872c12d0a61438e6d78da9092632ba870c259046d437e27e8d0ca1bb1b2c85750db8c7a1c8a86ccef3097120fe41f887287fb18fc1fe85b48eeb20bc3ba50b58c7a42d286bc097018543563b18874a1a70434868c1610289433e0b78540a19b09d41c450cb84ca17d2864c81d1055431e362853b0e1e21d437b50c5848a1dba861c2c706e9430611382fe9e973d2c77450bf9f161c4285ec6310e2142ee128824310e11c3e7e287630e1d42e63ae8782a16f04bc3cc8760a16b1b442da50b3812e031238ec6170e3942c679d859ca15f18bc7ca50ad9f161c4a855c0e7019142a63308ff2a14f14ec2cd50a18ade190c391508f8eca166a839c6430ade1c72833c44d0a8d41862278546a0bb140482cc8011055414e0868144a0571b1c29d86f2a05311342a54fd98c5e3f627fcc52d0a5613d40a24fcb89e2157a7cdc2630be912de30e84b69ee737dc2e08ec89e9739dc3788ee09e871d643b04f3f889a3bea790c03520cd3c7638490289e1f1c2c7a54ef58dfa3c72779c04d21411c3e37e870e9ddf1c24777489580823dca2fdc5fb1e85222637e8f0e91071c1c7fc48818e163bca43cc57b1e4121de1d58f3e90e3168c847486f8e0e41ca436c04720a5219e2d1905c90c71c1c830486184c2416242cc0392055214637e8ef4909b191c7cd484b8e0e3f2a41dc6ff10750dde3818376823b00dc08e45c38b46170a10ac0390429085e01c8216842700e410943f380760fca1f8c03b07e10fd601d83f4815300d405440a5806a0292053c035014d02ae01a80aa8263011c098412f808e04ba090c037024102e602280b88177011405d40bd808a02f2117c049045d08c60248230845b01241164233809208ca091c03702450fde01d83f6823f00dc08f440980961022205c04b0815101e0258406881f012c207440d80961032397c6ff0e5d17162d185c49037222440d4773912a1dca41fc895107d1f5644a87d4802f216400b47fd90b21ff23dec8590f791ece42c87b28efb21643be483d90b221323e5c8590f951e1e42c878690132164404475f90e21d7a403c87110951fee43887fa8f7721c43dd479d90e21e723c8c8710f211fd643888068fa71fd43e947c98fea1f22410c83d104118464318610909f218c430481d90f221da3e7c8790f9d200643c881c8fd71fac40048338fd62142406c7eb10191fe6419884e8f7f20cc3df47b590661ed23aec8830eb91f0e44187f88f4f220c3d3475991021d623dbc8810f6d1aae43786aa8eeb21b4355477390ce1aaa138c7c304e101a63ba80688edb1dcc034476b8eda01a23b0c76b00d1005e3b080168ebf1d7c00b475d8eba005a7f3c6ff1fcd0dce381837286f71c0c1bd43758e060dd21bcc70306f11c5637e87149dff1bf477f47338dfe1cca2a5c7010a95151e38085468a931c042a4454d8e021532846c0532119221e31d8886a0a3013c82850658e0e4192752c4d11d49403631c900c9fdb191c7f64f098e163c22811c70b20451d2e383874a9fef1c1c7fb4ff38e0e3fca7bdc04f1ef5429612982369f0f00fc7c3430780a60c1a7ddc2751f753ece3848fb29e531c247944f7d8e163df27b0c0ed1ec108e602882388477014411d441b80a6106a3a4c7070e911d1e38387468e8b1c1c3a2474d8e0e1d32776c7071dd9158e38485628ac31c242b0438b8e160e2a2b3c7090acd157e384855e8acb1c242b247f38ad21fca390c7050e41031e02680c68193013406440c3809a030a062c04d018902d601e80b4825700fc0954145809e0512114c04104510ffe02183fe87071c2c1c143858e160e121c3c70b070d0e2638583889e271bf478947258e0a1c92391c7050e451c7e382871e8e3b1c1438e50878dfa421a851c287050631e23acc759002d428606180990137026c312509f80d204743c7876ca13b2bd41558a2aa13709ec13c86c1213313cc27a8032a12f364c74a85991d3542566ec8dfb06223482849cd931ca60f4470d5091837606d404880b4a11f19442e2508d893a0f9420d508b9b820f246af508985aa0eb429950878e021bfc603508580a614b224dc44b0986126a443c2b7110d420e73b83d11b7942063288aeea0ff15e42bb8be28143117406080a0a0fb05bc1b04ea58cb6114425d4ccd999a3ab42498ea4a0f7013c0288344a01b196c2688692910f196c26b86928e2f1bf438b47dda01a221a3b4c7690fb91c4637e87108f8f218c3e350799b9a33fc1738e52a0ef113c77d50758f4a05e2389c6fd0e2541ce1d790649027218c40947178e2e1f72838c50d0d8141be16382ea9e5f00fc0208f2ea0db09ac1c78f98a0d70b141a48316a0d3187c349486b90f213a44355055a0aa01a2833c06920aa02aa832c6590e8d418e32b85d2a0c316347fb505f9e821fb2413c827112a20d42cd475b808a)) (q (ReplayFast.packedGroup 6 0x47846ca816f02c601dc03e841d08de11e427291db1eda145c1ef830723aa195c2e9820923c60824036807300fa1acc2db823705b20b3401982770451478e19f8236a3c301dc03e841d0856107c2138da11b2e36648ef91db09c9477e20c84d10be9477620e91e123be47746cc51df883a108421391df1b2d478620e8da11eda10ac8efc41507fe36528eec4e723b71a146d151d9810e02ea8dec0bb237a1e0a8ebc0fd02f604c43ce87a8a3ab107461384e509be18e431286710cae106c7b651c58f3646f63bc80a6a373023c07080c48e5b3bdc7a0872c8d3f1a7c35391b39f523c5c1b951ab88b616142b34f37a13246d4295813f1e6d3ebe7d78f94a31f3f6c8c751a7858a0d24175519d81de3d4287fc14b239203f4818c7850f3a04c2800c1ff042d3e060219000941b2c741c78a3893ab0e641c68a4e8d6b023c05a43b9a062134432d863923561a441328451077212d425d8f81233a43fc35a848901c23d640b58aed15ae14ec76e8ed10b2e36c235ac65b09a211441dc84bb0c72189425a91ab0d22099435a8a0d13a9283e280881b10e928361938739076d275632d84d10c7211441dc84b5097646ac34882650c4a02648e18053233a46d42978205041a1ac44ea91bd2371275632d84d10c7211441dc84b5097646ac34882650c4a43fc35a82690bb63e048ce89d5076e0eec1af80bf1eb127561d183470e9e47141d98a0d141e27541c886c523661c4a35ac05308a246748d3837d06c61ad436a8739213543fe32d84d108a20ee487f51d39d323a3c2cb8d8aa3a317dc7d451cf8dee47363b98872a367222c442881d1e821bd48d7c6a306e546ae32d84d108a20ee425d84b50c721a1c13080e5206246bc8d991aaa35f196c26884510976039425a8639064e46ba818c7050e0e1d421dcc63909a2196c81886910772078c81943b989a2196c22884b90cb618e41dc503188a218e4268865b20620ee425c51cb81fa04ba8e4c08b017540c60f1873f09a218e4228865b2061471e1b191c586d2059c1824f8189a2114432d8f81097212d40f1873f0c7240cc3489031a06209940f1873f009a4674312809901860ef41dd8077064e0c741c0836b0daa454a819c0e520663bca8e0c76d0ff217a28dcc56f0ea13e06228863909a2196c7c086910bb6099421c83b9097646e4383874f0e7218948e18099237a1b54029840108a246741a3852f236a13a48e082050db616f41f691c50d8a1bd443d8875108a1d8c2e185f71f29471656e86db0d8e1bd443a881b0a7614028e1c32502c20da28e0c099237a11448ce86b10d7e4264102899d017e3dd418251bfa37e29e41c88a4ca37f0e741c78bb6a37b0d8c1b583b300ee030a8dcc3a30802134432d86391f021a442ed886708a209941dc84bb00a646741a386b5064e0c743a887050da21894360909b09d20eec05f8f5906be46e457d85a30db61bd443d8875108a170c3018869156a0b1c54751bb9ae638d42cc8e2ea37346dc5a886cf17f546de36386c9168546d684c852ea34f0264310831d064e014c8ce83ad018601dc1b586d52135219e36f8fd51086219a35ac451077212ec029919d06c60da436a807702c2059c20a86b50d72468e35f852e8d6b468c35a86b70c4a026477983b703ae09e408b8032a34714bc35d862521360eda1dcc4510e7e1d4438286d10c4a468c2c5851d06fa0ee28d1c705063a14727c0c4d10c7211448ce865b0d0e09848d3807701ca0da47c084bb063a1cfc3a886d10e0a468a8d3c6870c72134432d91a723671c1c39f8739235d46c603f8368a35f09840298451233a104404181610a5e1ac435f91a2a35b207444c51ab876e3d9415c51a983fe084a8d3c7510c7246963689104a347014c2db851d0c4a1b0410284bb013242628d0c0e50571467e1ce8391073628ba8cec043007a121a8cdc6310e29465e13a919722dd466638582d51e49465e3598388a32b038c06451938cbe08d42ec51918f1e1e6a8c7c65f0c49463636982cf0e3e18641c44f3191263cc28c5c24b1f0946263628712a30f1b2c85e5185870a0e1c35c861f0e8d460e3be8792a3030b1c1c68374a2ff01dc15f446d889a11b2412cf85104945f636c872e904b209429f517ba1360e0a8bcc62f0e2945de35086050a8d45d61628318a2e7227444787310e5e17dc34c8f94a2e31ba41d78746a2df191438f516d85aa1b028aac6d922a945ae32f86eb083217428b4c6cb0e2544ae369871e910744ac441871ea2cf1b6c825516585ae08e28b1c6d50d81458606a80aa8a9313ac2a4515f844e0c128aec3bd2281456e167909b1ef93cc61cd8f30a2b30d3437b51579fb61892860c6d5218145567ca8f890e5d454e84d8388a2a311448a7c65f21fd453636a85b4a29718242a35133859244ca8a4c15d0289451e11385b6a28b1bac2e95143834a0e228a0c2cf070944fe13d8386a27b1b34389513b903a1bda89cc791023944de040807d0a8144d636290aea2670b1458c51318c460a82897c2c906e93d367a68374a25b1f4c35548838c261864441512b8d5a1acc3a3861f070544a60b6854100f607ea893c16b06d1449603b84e6a2470b3c180512182be051288fc2270c8216f288ec0770a81446e36590af1f163cfa88cc18d1ffd445e22a90f8a22b063488551138c8a1c92888c38f04d60dda887c81d0fc1) (q (ReplayFast.packedGroup 6 0x1caa919c6cd072a1c42918c211053948be0c090cca45b170477351478c82451a8adc70b22b548ae3658f94a4530b9c10952278222043c3605225880e1e2e406878aa447034c053877b0fea124c203521b838a030a90cc4fd242f03dc090448d8c2618742434485891a185c242520785b609e41c44ffb84ca3fea8efc5c1045d47560b0825706520d9a8d8c5c1045e103440687c0a2ff1e640974fcf8a8201f47e785f4a22f00d406c8760a1071724259841aa073035401a804701ee1dc280ac16b01c63e027fdc023003a05bc7fd46718886139c33d86710c493fae17b812a9f5f1b542de44bd901a1e8a25bc4b709793e8e32e874c9ee7166477045df809207fc2ef822f0f6e1eb410a4f57a40e1eb2774c3f11b7f1fac3bf4d67810246c26b1c0f309cd328e7b98ee294cf11f42734a6180fa45fa52ec12f002608b2467c4cd023d17862b59116899b1fac3cb43d99c7e06ac67a43d78cc642a43738749099a0f5c81280f1038e139421a901487af13341eb82ab054e3fcc30e861f0c261b9c3a490a90bc23b641ec8a210aea25dc51281c11f650f661ec82a08bc30f5c15582a71fe6187c30990a9098e13245108feb156d13361eb8ff30c3e184c85484cd14ba29841e785e104ca233c76c86651dd1177e01c85df2071298615582a71b5e3d5c26384c904be28847d18ab694bb13341eb90fb0cc629746d78dbd1eae164c6da84450be9297626683d7079e3a84467c5971d2917861e88e690b2e420a266c3d705560ac437387492152198c26e84650eb6178446784e501ce03b46578c75010e133405448cf9b7a110c21a84411b7e14ac6da852d09e2470c6c286f115ca15d4567475b810201e427245e187ae0f441e781f32152198c26e82ab05620abc37387490bc2139421a84410a5a470c84185951cdd178687d866301da1d6c2f08087191d1d6e07680e700f611943318c63015633643bd84770ff633442fa8cdd08563c8400583f28bc303b403d8465008a02e43c287830ef202ac64f8477192a00ec3b7842b0bea328a1ebc6e70e9242a433183d709ba485c2328e41243238ec22084e50196039c0768cbd1906021c05384cd8eee1e0405c43d78dce1d24331921b0bc20f5c06584cd057e36bc03e81fb039633540668c9907b306b476b43d78dce1d2490d85e114ba198c15d827f07463fcc32488cf099218ac6d7866b01de219415f876700fa08f412d825507b20f5c0fd8dd11be60b8c0e081cb03fe084c6a98cd50f5a022c3ad4a5d8cc6131c76c8daf0aea03bc15f807d04c207ec73481c10396071c6a98cd51a6e022c0a691d6919f198c2f082bb24363fcc30e861f0c26233c87c90a9156d233e33182bb119e03bc0d682bf04b60a8a467c663057609fc6d784cb119e0afc11e826104b609546c28d631ace07fc0248a5d02a633b40d782a294bb00e413f9038919f03ac0728c7523be32ba2f0d0fb2152486c7f986490c3e184c37387491c8238cc6bb84c7099a132426585931c7638fc0d68c831c7e06ac0d082a119ea17840a481531a4638240e38325076a414408783888bc338fc2f081ab0342386c67a8d43073203e404491d50239178653088cf14a63c842b785e114ce297436586291f5d486e90d92219c8248762cb8e32a43707d40f98663057609fc90d82bf04c248742cb8e69079a3a5290fc4250edd487673b83cd1d41486e07580e524363b646508cdb098e13248efc08723be02ea90dc5970b2a326466a8ed71da6021c052877b0eee1e743c080bb0aea125c76385191a6e21b48eb8d05034a354a90cc5370b2a35dc81280f1038e139421a852ca42f03cc272921581020afa909c62924231b341cd8710a41f1bbc0a18f9f0a65483630b8623053911fe32284738da61c921a1c47308fe189219dc3430d720cea905c155241303dc09752078f6e08ba35ac0e10d69481608986c0a407039c900c4a7018d47fe07b811ea3fb047400680a4a3f71e5410951f9865a0c843604d9786661b026cac77b014914366ca8d9b0a1a10742a04d959b3a10a46ca841d0846365c1ef842d1b3247de23b83fea3e703e408f51dfa3ba02a26d0c099018d14362868d9b085236542168d99083a01dc2188da123be47cc23b8d9ca3bf14346cd84291b2a108c6cb83df085a36642188da100fa107418391df07fd47d620d85eb09c947ce2f584e6a3e31e6c8f7c78f023d138620d85eb09c147b607b91eb823e1e348f4c79910d9479e10b823123cb1edc3d647958f6a1e528f1c7b70461478618881ff046146f604391bca3bb1de43c151d5a306029a8e2c07709bd3db608e8d61a32204c2286c077083a14348ee84df1b3210842138d971b2a0f7c1ff450d82c6344c0b48ce901ee05bc6bd807d00ca018423291e11b2a47542868d9908f631cc6b08f6d094e32b404391c510d93586268848f00ca019c20e91df0bea365c2df85af1ac20b9c08e878d0f26200c3d9840f23b7005410b450da3aa11448f08d9502d233a40b78d7b02c6344c036807300fa10746138421085e365c6d0850d0a2e14441ef84190b5618fc2fa86c10b5e196c7528d610c4a0264173820d0066044c16982d903d208ec6b28311134547568f08d9502c6344c0b48ce901ee05bc6bd806500ce10748ea8d99084210bc6cb8da1060e17342d78d651ac20c440ff82e7025e085c3da87a0a3ab) (ReplayFast.packedGroup 6 0x4dae9b58e12a6db30c416c84f50d8208f417c830926c2348403180f51f1e384c09785b31c1a4dae3cd878f00c603d49b58cf109fa047a9b5c23d02ce0daa9b3c41304514d86618936126ce37ec194832d1bb2091411f8e1926be37029b3d3611862090c12482511bb2370470c833926bd4d8611e93671bf605849b08360a6d3008400d843b20854d9e11e802d04864d9611b8dd8a27344e43c2536198624d8436a9226a6c716646b55361820a043c11e86ad060205841968368a6bf16b4913535d847637629adc4fd26b30ffc7065357859a458a9aac3df08660ffa9a9c47b09bd4d460d58e14a69f036423380a6a69b0224053534b8dce162498c53498842101a904c265010547c60a491f1241146f60668467092a46f29a3c43d01054d160e181faa687021c06680baa68318d4347433782de0da2198c331066e1b0299fc48f094e383c193c3dd080d0c76193831d0d814cf612f8f5891931ba43a448c79192231c041533b84ca0daa99cc0cf0f0a472424792c4a66f090c11f8dfb05ee370290fc04b243d4cd600d80210105006600c801f01050be617c82f10d814cce03b933180f61502420c44101e2137a2e3c8691082171a997c48107fd3d6e2218f5aa65b04ac17982fb0d814cae32f85d2a65305448f94093812602543125327892a02ea95dc25325754c9624980ba8ee300dc3b85323806e05542168770a6430f742e08408a63f075c86b40a9810e119c054531d807a03a404144a1894212ac312531b8882139a98cc6610e994c5e36287108e5b0e9c135872ca153162485444b39e9215c2257c4af0966189298ac4fd0f1a047a989c0f905ce0472988c049084a17043b687bf04614c3e01c814f008e10c48c5530d821a4142985c02901854c2611f9000a60f099412e85b6a3db12c48594775829247b207fc0fd01fe1dd42a6530585f60daa7a3c0f31e8d4c0e01d84291f094c0621d91f6a5ff022c05c4f699ed208e297ec0cf21fd4a262759288a5f74bec4ee83a513954bee1d383a913714be6038806d0a814bde12e91c2a5eb0b940a9811ca5e7052490452f182de4bbe2208540a5db213c41652eb85d246a2974c0e1011e030a973c041007a0a8a972c0d525c7022405252e182d2150281bc1ff206d048e091876aa3fb1dbc3b5877b0f1e47f2091c78f02454b7e04780c6a5bb05bc96dc4370a814b663cf8130a5af01e403b836aa5ab01fc040836aa5a7052c09852d18ffa1e7a05fc0bf09754b3e39f8754a59b12a48dc52cb8ef20292964c2b504ca1a3a963c43b01da11ec2734a6781da299a962c0ed09bd4af63a78ff6a28f03cc2724f018da21c9260dc18b030e00ca48bc6610b1e3bb2487c64d0db23ea2451c6d5228d015e0238057194d0b7e10582de882719042da40578826012c669851919ae4af4652805719a21b542d5891719b9015e95e8ca51836012c669851919ae149466d8413009232dc27e88a300ae243c02785950b2632bc66a815f01e2020c7af8253198a0b9c658405789fa336c005800700aa015c17086d302421e4c3fe83f108ca16542c98cd9195e33542b880f109be068478052bd8826411636a8f869837012c669851919ae149466d84350b26335248bc413009232dc8ea8cc50de2255448b84fd05ce33442d98cb08827012c6698519082522962e7823a88274af4657815f19ae012465b804b19a6013c60d92c5259217342e78cdd244e051420981c7199e4b1c8938cc5078a1bc465e88a520894b260258cd318364b2408792c0a593057c0248cb70096334c60d81452582071c1058ccf04764b1e12a8257197a0f1466252c5809232dc0258cd318360ccc96052c38cb60afa95ed2bd19ad4b0629085290d814afe12b823aa57b012c66985950a4a336a6cbcf7b1b2e05127c3c15d1f0d4aee1018228a573095413185d6a56f0b6c13c8382a56b176487085d0a56716f412f85b4a5633f7c0a252af8992131c55b52ad8c7e0fec2de52ab81d603cc24352a9831a15ac7ff52a78d0619e431241ef809e01340f752a5832e4a867e092a0a5474a7c1c452a1832e4a7c1c54fc18d7e3f0294fc62304f209ec777513b875220ec1a6913b11314a761d78eeca5371b847d45235a46a21ca94cc4550abd4a5e3a79254a52b058c2a052938dd6456a948c1db0b214a3e3c387aaa51b18dc895469790e61bda34ac6970c261a52945cf8b0a994a264139060a50f3cec85352859f2a435437952838dd245b2940ce230786385a93fc02d046d177e12585dea4fb15fc3a6527ba4ba199a93cd0d50ded49de446884f0ccd3f062b384611f8149d620c86eb0a5549ce32082a08933112c24c50df9d8a437c770516d8e1645b2938c899103a1bca937c4551f6549b60cb91aaa4d71d3c38f526987523ea2933c25b057149962c581430a59498e7d4860706e549863e7881d20960bb427d86f6a4bf1bd492ec81d10bd496e155828aa0df0d54837525985aa0e0a7dbc62d1f6d0dc6305837110d1495e2f586570d19495632c8ff2a4a746b47d4512da34e0b148965251858a1dca927c3ed08d14936830882f111e1c52925c8390b3549261a683a520da417e82f83d2a48f1c1c37482cd0d8149161358372a4871bb43605241840608da91fc26506d148c61539230a47b05b491dc0f103f548e61698127060148de15282a1043a09dc01952359dee)))) (q (q (ReplayFast.packedGroup 6 0x4c8c70850838902385280ac4fd1c1a385421f932e9ac333c49688c7f202a35848418e1302aa4a5417d80f5083a110c9ba8770a52b31fc80a80f519e235848418e1302aa047c3c68799252a4cd409b81311a414a5607a8155023e1e4c96882fb01964c0c2d58e0ca1074b4417d80f50042006c22285ab1c1a420c6908149023e1e343cc93790106032c3b884271c2213849c05083888a4b4417d80f50042006c0b180830196420c3b8841f244714647075083821a3504044801b088a00840b1808300ca05446b584e12106038c7088cb90a32383c1ee92229ac333c46188d610292055469093831c25358663f901519e203d4010801b023e4a5406580d501b235ac70884430106057c6b08d20a52b31fc80a80f519e24b4417d802f0ee2107494a846526c610a49ac536399e231fc80a929508ca4b4407a82fb0ee2107408f878d0f3200bc7099359083a30c420f84271c1e384428b84e1244e35ac9b68d20a52b03d408f87930efa029c0448d41021a348407a8d61023d405696881351b8233c401b82fb01ea008401792951c26055427e8e0d1c2a10fc1ff846508ee384406c842d1f0a1dac3c98779023a029c17380871bf632e480a9362a5a3011c9688d20a52b04d46e0929519e14e0e28d9226a52b11149c192951a414e0e0a480f52706047417082e726e637ea9c1c44501ea1e343cc916327034b4c6b5516382da150217cc44510450a9627e935b0902383214dc29b0c320a9209accf105f2348409a8d6b22c6057c2d78e0d09fa4dfe7099219888a15028b1ccf105f2348490c92d1026a35ac0af916305f603d4010801b0ee2032c04184431c224dbe06c935fa6f631fa90ccc3102aa486470952d1805a05049af520180961dc209ad36f19e20be4690815122c60bec07a80270042006c016920125a23844221808302c604cc09a8e1309fa4d7c3b880cf26fb030c65c535f8096012470793651bb14806678916324023844968d2d1266f166470952d185f2348461892198a364d7a900c0cb00ee01ec0a882fb01ea039c65c80450ee247d627e85411c25458e17c8d21266e383c2d78e0d0852229628c8e1285f333c407a8027114a383c21c85af1c1a0be421484271c2638442708d6b25a248040a484291c26006c07a84271c2210e42708d6b25a23d649bc879f0f0e1e6c28b8061004e00b4618921918fe3d848fa848f093a12948e486251a820a4c08a811322c608a28fac439005e47d290cc08724314b462138e110292039c0768cb918fe021c90c879b25a5486603087790f1e029c1f7811e89c305b4078933485f3229470785af1c1a10e46788149008e00dc17d8021005a138428b921900ee032c3b0876f0f321dec17c936d1ad64c7407880e318fe384465c80a904fe08a41698f7085f3009c010801b005a30c4968830921320be41b352198292011c01b82fb003600bc7ac93790f3e48647c2537982da35ac9b6c0f525a548660b68d6b087203740678e111972129c8fa44e1914a383c2d78e0d19e20524023812d05f603d4013801b1c2613f490c84e126da3d640b8877126f24dee0d68e14a6f331fc06c80cd1c2248069008cb8a6db13f40a4804705f603d4065877089c300b41148149008e0bec07a84e10ee1420e03b931d01e231fc2338e1089c310e400d802f1862032c7ac816b1ad6035406e80cf18fe384465c8293094e420c1a184e0a43316b467888a51c1e16bc70684fd0292011c01b82fb004e006c17082d3044e486418087930ffa3e141fb80cb08ca3d6405a816b18fe03546b548a599e24cdc4528e1326da4dba9bac0d91c214db60a480f507ba13f41fa936b0fed358607a8d60a6d71e6409848a5a66e229467884450b5e38349b59361861204b4010801b005a032c9b08082a6d70f741848149008e04b401b82fb005a1d84401936b26da08ec1b49094a6db16fc205536b861204b49b0c16f046e425299bc41f26dd22966788149006e229470985af1c1a0f74222804705f603d4010801b025e1e6c3cf87c310123e1420380cb091e020c0b68d6b01aa037463f8e1107e6119496252d1888a011c17d80f502de4cd406590b6a48712f420548a5a4864dba17dc2fb1bf6090c6ec823d005a229411c4f279e4e04ba921c4fd07ba482c96883f4914b0bec6fd82491b82094470c85af1c1a090c6ec85cd1c1e0f742df93611a42019c03180f5081620343d18130904705b498e45cf805a08dc11c82d9248514fe29f91ef10450bee9b593611a4208f42e78e0f26da0b8416988a505f633c49ba83050b5e383499b83dd00ce018c90c84fd0f261ff41fa5337866e384a17dc8a526da0b4c9b5823d005a30c408582fb266e1b046ec85cb04754dde2728e10a6db4dac1b153658b9a08ea452d36b047a00b470c824526c9173e9b5823d005a30c49b68e1326ea2294678912706c635ac17082d3060a4ddc70c82451bb208ec2e784f50d814dde9b08d2100c603d42d78e0d24321e343cc92d2914b4dac11e802d1862059c7bf8367266e22946ec5375a6d61b541b1536da6d608f419b536b804e008400d802d18624db46e0823f0496376470c832b21324d5c9b5937382de4cea9b5cc3126da370411f8dd906560b64013802d003600841258e1921321b042d58e0d26ae03d49b08d210612018c9b5812ea6e313f41fa536d8dde4db29b7c5af1c19) (ReplayFast.packedGroup 6 0x10b47068e130b56145c3604137a6a204ca09ac309244504ce17d80f50042006c67881351c320be42708e1308620c2c09b813302be13fc70880f126d2020c706843509fa480470744ff861604cc0af84e11c2633c427f84fd1c1a171c02580451c1e32e421980e32669171e678830b021a350409984e11c2613fc09b81351c3210c417c803705f600bc3b587790b8e01ec074935b18fe480e232934c8b8f33c4013830b021a350409984e11c2613fc27e8e0d1c2a0be409a8e1908620bec09b80370ec21e040af80210036020c0d6843318fe383c0449325243632e227fc30b0266057c09b81351c321384709843105f233c417d80f50042006c3b8811f0096011400287931c1e32e43be80e3010610cc706934f26bd04ce2708e131ad604cc27f42a586520da2099c30b021a06c4678830b026e04d470c84e11c2610c417c82fb01ea009c010801b01da4ce470684fd0ee2012c0228e0f197210d425380830266031209bc30b09c2384c678802f026e13f47068e150b8e35ac06e80d51c2231fc21d82a48b8f057c9b481ad0b8d358606e80cf01aa384465c909518fd04de065830b026a38642708e1308620be467880f50042006c09b808302c213ea09bcd6100fe04dc70780cb061604d470c84e11c2610c417c8cf101ea009c016843b1c1a0f7498a88030816101c911848f027a031465c91eb819e07ec6b5509583be4b326b0ce1101ba03649af8d6a826f032c1858027026e04fc99a8435082238440628d60985f13f47068e1508664d5415284770b8f4dd463f430b89c2384c17c8cf101ea34841858e0d09fa47aa185cd21026a38642708e1305f233c407a830b1ad647ac21885c7008e00dc17d80f50876384406e87611f0a1e643c9812f023a0d2417092d51bf5171e70a802f26b611dc27fc5991c210c2e185935e89f737ec378853e8617425470784331a42011c09a8e1909c2384c21882f919e200dc17d80f5005e0c2c6fd816b266a032c071876b0ee232e43bc92028617383c2198431006e0bec07a802f185e30b4378853f09fe13ec9ad830b1c220c4e23b8e148617011c06c91170eda1e643fc812f0bce17a418583110626192c2e350959a42011c09a8e1909c2384c21882f919e20bec07a802f212a482c3cd87990f1e047c70a81ad18fe445c708843b08ee4d6a84accf1026a386417c84e11c2634840238431006e0bec016830924464b6c63f909519724ce4708849301a610349acc80d00d14ce6017931d88764b4623d83fea12b00b409a8e190612488c69084e11c2610c417c8cf101ea4c746ec909525a20c54705836103960b848dc811d091e1e34401840ca63b0c2493f52db805a0c2411b92daa3d347a43b052db8612348402381351c321384709843105f233c401b82fb01ea4254968936906c2384417080d9213d488e2df85c126b9480e9ad808723b311940534d6181a632e2270d1d91c2213846b58d611c1e14442cb8e16a3b335847078027240613846b08e0f086e0be409a8e190042006c8ec80831ad632e4067804519e210dc9118d411ad6033c0228cf1006e0bec01781b1036a11f499793391c1a10ac3b7522382de37ec0b18d210226045401b82fb01ea30c428b92d30d821e6c3cf878f1f0a047421582e71c1a16cc6e051d980ee4b6a7b0c66309b9358617c81351c3233c401b82fb1ac238442208f611a4204340b18d41266a032c073921f19721e148e4849724453d860138cf109c235ac6b08e1108820be407a8021003600b461891d9019603549b080cf010631fc0978cb902de1e6c6fd878f023a0b841738dc11ec208a414984a125bd476667881351c32109402582f9006e0bec8ec4d61826a3864212804b09c235ac17c8cf1006e0bec07a80dd0ec21e6498e8d611a414c762708d6b0b2e488e28a8e16a3b31d843cc80f51ac304bc184804b05f604d470c842505f233c401b8f850f2603d408e82e1069241f46fd44e185f204d470c8cf105f6008400d816d09c238442178d611a42011c9118e0f26b24c740418c7f0196038c88b8cb90f02124c8ec5359887a38349b7803705f6487c3bd8e15035a068463f8d4101124d3a911cd611a42011c09a8e1909c23844217816d05f20bec010801b086e4c740418c7f0196038c88b8cb90f02021c28893271c2d3586911810d1a8204d470c84e11c2205b417c8cf1006e0bec010801b005e3584706843d263a020c63f80cb0112487c991c77b014e400623283fe9ac3012c0868d41085e00dc17d937b18fe022406c9055269d0be66788147029205540a98d211c260be46fd44e18882138217ccc310a36489c36a814106cd05f63bd87fb07e504d667880211ac204d40a881551ad60be47094135826a3704678817d1c2611142a082fb01ea00b40b1816f1a4237ec173811d0f261ecc8009323061208da991c0f522ff04748bf878ca00340046ec417d9ac233c407a802f202a047c3c987fd02fa11948418e0d08520fda968c15f02d642520beccf125a23584017901501ea0bec0be8e112646037494ad37b1ad505f609a8d6119e24b440179015252a009c05a80f5023e1e4c17d8443266a4d6470693030c8216f49b6936302f94db635986b102be067c08b417d9ad606d4067817d21ae32e29b1c6b30d62009c0d681a71ad6045c067813326f94d6601783fea52b0bec07a80cb01da)) (q (ReplayFast.packedGroup 6 0x3c0280ad10d0c8a1acc3924fcb9efa1b4c617c6190e492296278857f0abd1d6e32b85d08b5716047e5452982f61e943c642fb81ee47c217cc1c1039e158a092c42707ba12442034121829247fa084c161064a051200dc3ff26aa0f8425a4003a3ea0424690810519e200dc001808105f603d400d8e0f05f2049470c825904be09942d58dd91b8237ec709804905ce14a409087931f0a149470b85931c36384470a868514ce1d6c63f84a7019a32e2294c003024a386412c8dd90092006c70785ab1c260be48fa81091a4204146788037021a350404082fb005e30bc80a935b0ed631fc23283138ef24d32092c3131c1a420c709801b1c1e04246908003010200bc2928e170b26049470844fb8c6a16da189c313021234848418e13020a33c427e801b1c1e0be48fa800301ea097427d4313821234848418e13020a33c427e80031b820c4c12b8dfb05fa1bc41738b3e8627042469090831c26041467884fd0036383c17c91f501ea14fc00d8e0f02123484294813f2106384c0828cf109fa0fb42ed85b90c2618d42e989fb0bba27e217cc1091a420be470c843111490be60848d210222043c17c8e1123ea0414678800301ea096412f82651bb237046fd82e70b56384c18981210f261ecc9844d6188f602d22d5c1090a32348200dc1091a4230c400d8423083e10947098e0d1c3216ac9c1401b821234840828cf10006006c6ec82571bf6094c6e082e723ea04346a082fb26261e343c988030f66358470b91f723b6101a8fbc00300f2009c2478497197247dc0624d61821234840828cf123ea000c00d8dd904a6370412b8dfb021a350498981091a420414678803705f6012c8fa87931f0a35846b581c92409006e0018079004e006c65c80c323ef042409f8d2080370424690810d1a82022c00d920b019e35ac0e48e17092e47dc05e80152449482e0848d21021a3504045804b23ea0414678803705f61dbc8f5c7850171006e8f5848f021234840868d41009647d40828cf1006e000c17d92051ad6033c3b7877b0f0a006a902c00323f701f403c81faa3d70424690804b23ea04146788037000601f403c82fb23ee0054203880323d61d828fbc04b23ea0424690810519e200dc0868d4100060bec8fb840d080e17041ee8e191c1a097c1328dc11bf60b9c8fd8f850f264c4a8fdd1f5021234840828cf1000601e417d80f5004e034c0668e1118fe11ec05a811d04fe47ea8fbc1091a4204346a0808b009647d40828cf1006e000c04082fb01ea00bc40288030eba1d841ee80d3019a383470892d118fd47d60848d21020a33c40868d41000601e4013806500ba05540a98e131bf6095c28c82651bb2383c70c85c1027e145470b80c31972022c24b80bb0f1610328f4c1152409044e04391e8821304246b5811326a233c2089d0831c26053c08980f50626047c3c6879923e90c4e0018081005e13f49ad83131c1947d68418e13029e03d409851e9819a029a87fc0810a81044e7088113029e384c841d1370005044e0898cf102124d446b545ef8526189209bc4912691044e01b804700060bec09b87b302263e142178e1904b2097c1328dd91b8237ec0ff813385ce085a089c0d918fe4a54084c04705f6052c0848d41022a044c0838cf1006e04cc70880dd05f247a209bc79f10d904ce0848d41020e33c40a580f525a61e6c3c7811f0266000c03e808123e9049618983fe821303d4969879f1012042465c81251c2204dc03085ef267e04ce0998e0c8bdf000c03c8027018d13fe0ff822c826f04947088047029603d4969879f021232e4001808105f600bc0998e0d00763e1420f842b1c1e3864253841b0bde1d6a099ce150006020401791f6824b011c0a580f525a61e7c3cd87790006020417d802f01ba38540928e0d265e31fc90183fe824b00ec2138f848213033c87f848f01ea4b4c3cf87870f361de40a58047000601e404082fb026a385c00d8e0f0a22384c2cc93031c22383470a847709bd006e04580790102171c70884df08ca029c63f847d1c29000e17d80f5005e04cc0828d21008e04dc6b5814b000638440848cb9019e0494709801b01da31fc01a84ff1c1e4b4c3cf8f85083e38349808e1489ff04dc6b58133020e35040928e13021232e40828d210a22385c09ac08b019e052c87f857523ad049609b8d6b021232e406780031c2204cc0828d210296011c17d80f5005e385498081251c1904260018e110266039c0848c7f035e3852084c1330006384400d8e13021238340828d21026e35ac0a5804705f603d406a8125a6064b6200dc021003605a422080828213000c70881330876049499a4003826e35ac09981051a42042c08482fb01ea0be42708c7f241600ec706800301c24cdc010801b02d24d1a001d20b000613fc70c81330212042c17c81371ad603740828d210296041c6a080f5005a32e48418e0f0b8e124c3c287f50f3a102409a812ea107482c01d8e0d005e10cc1ff920b0076383407a82fb0266041469081371ad6042408582f909c2420c63f520b8266042408582f9026e35ac06e81051a42052c02382fb01ea0c2a900c4370105171e045932489ff04cc084810b05f204dc6b580dd020a34840a5804705f603d4185803b007238342d78dc085f310bc2108e1905f2383a270c03501ba052c023830ba6d61d8217ccc31084e) (q (ReplayFast.packedGroup 6 0x457c8609307087e0a6c0578f74a77b0b640194fb7a77a3eda2ebc6ed0bad0dde2a6860f06ed4ec636393b0a85b193ca16506f871a41baa18c1730ac550be321920a9b230f2c1e88d90a85b13143334f0d859a447c451941921824c1c3768f0ca0bf0e3c82f92449dd73bac9fa5429a8524fe29d1c38d274550ae15d8dfa82371f8408d8f98a763168c36d93c2a4c30b449d8512d8cba1b942e945df820e04aa1b8c3a5071a49841e982b1058e1b1c2ef411b874a0e3493083d3056250ac36e82c70e061b1c30583710d5644b43eb88750fa6046aa15c38d058e1b1c1d29261225e0f4c3f082b10bbf1f3c3ec881d20de046e176811b0bbd50a6381882b1062412c80b94278c160dea930c6dd071a0b1c1aa87030fe21fbc8358f150c163e62835c6c724c1177e36e938d0bbe41aaa12c43d07fd508e95693f6a76309cc9d8542187c650529fbc641223e4fdca0a541f8556488a01ec041007a0a6aa0ec7ef07a5506e11585d2a8273ebca0985b6a833447c4519357282f0f8ca095415a23e228ca09c43f07fd5046017819aa81f47a40cd515f8daa457aa06c3cf078236727aec6391eb9502e0b0933aa81301f403b82b8a80f03ac05a540583460a8aa01c10d021150061f084629fe3193c7f853c180f201dc1b44b87a7822d3c1a48b86a7830d349e053ffa53e3f041c453fd8c460e229fdc38b0c3e188c3a686b70acd4fe6275844d0a9935ee7228dfd079e35ea9fbc3e10c494fd61308368a7e730e4108912c985f30bc1c453f1844200ca927d24f0b694fbe9dd93c907fd4fb61f083fea7d70ef41c245bb8b6e16ec21983df0c7e0ffa9f4c7cd0fdd4f6e9ed8a2ca7b34f645a8834917114f9e1e18d80a7cb05a409553e380a6105c01953e184ae08e29efc61d0acd4f762608484a1b3187c31190d8a7b70aac57b4e019c020f141e38d709c0338041e48d7ea7b30d541a68b0ea7af13ac2a653d5a6aa16d49e9c43927954f4695d85cb0b6d4f3e2fa85b6a79b0ffc9e5d2b30bea16d29e4d3bb010210fc11485b6a78f06041c35259a4b2187c776483f9c260f0c6b845c58db6192c2ee85c5107e1bd29e2c62d051949767db925d27194f0e38084eb10d14f061aa8b0ca77f16dc78685bca77b497437953bb8b7a4acc11453b987524a6a9dbcdcf05123242880c27322012dde1d383a516ed4a8e0cb92a2a76b1b8477b8f411f52181c7cc4fc38d7e0b4c7e1856698371b6436287ef0fda1d8c77b91d10e2113e627b8c1b0ac2158c27c8461006513de27b845f0abd122e22a80b30c8e122a9c6c6dd27194ece8e382fea763087410753af877a0edc9d6c18127570b3c86653a98c7609d414e53a78c6e212c356871ea74b45c430f9390a7470d241d28e44a7430e4438888851e820e9c3708f990c0e43c29c3c8850c0e4e1a9cfc27524b1497e92f8668a73b060c2b3500f8c8a09d4807538f8f922242878d0f11f5149161638393248913be1a586dd0de903fe27780fe9f9f11147e74f378b163cda8a9c70b22a545ee385917a90ab1bfc42a51078c52441a9adc629271d14fe0aa853ea6230914988532d82ce4cb289dc6d9227549362ba924ca36310948d8509b8e16426a6dfc4271b7d47d6218935aa07318a48fa472d871e1cb2270c0fd09c118360a5903886e318341b8469f8c021a7a44ac25311294e5632e9394a537193494d5043809e410a989c1532625171e06985c6a64b034c992532781a64c9a990c42b26414e6e0a781308153034c05452eb847e4baa982c16726094b2631d92c8a733054408f51df848a477a914c2492451469631f91a49f471b947d1536d89524db2252c43909494e5e132907ca6cb09649b251a9847e46a28f6c1d923d93fae0b38feaa4af18d492b51938dda464a85dc6df217521c636f887090db052443648638dce218a425c659109521be374886e9b4303946d04057808a015a96fc0e125bd245e1d98916a23f1b5488f508d886a4232852c20321490c1e2198306a72b1b9495a53938bd61d5242ac5a310aa3f529c8c3af24b1441e883929aa6070b4c981502188ae40840c28388a71f43c494d538d869a1bd2837c6c920dd4e2e3a78f48a04f02cc22a8f1d091618940c3818b07f6409a9c4c1f903ee020a9c3cf4106e50ff62f883fca55b1b54113884d255a09dc139803305a6049c182538588aa15ac2b15383a6aa17429c0c57b0a9546ce2fb85ff23654df637685d89f4716347d1502d84c240b29bdc25b04514de643487d7062d4dd621680df0ec136fe06c846707ee36fc05550d783a2435a9b7c6eb0bad4db60ef90aaa6d7011c0a7876ea29b45341145369810201ec15c536383fe085204dc0e5018e368404d53618b1614b20bec06700be05f4055535f81ce12a4859c1d921654d7630b84baa6b709449a8c15b0edd4d1e31d8690a67f187c31184bea66f00941ff53358c26187c14e532f81ce031a6b0c0ed1ac13d1e1318f46813b027c04e86248b9303c427344a58b92129420d531588f64d52981c2d100654b6e1ef9300a5a3039c26f52cd8cb6114431c8624a52b18bc2268468a087057c82152498dce419240bc70b102d488e1c79248a41715bc239520581ca3bca8ffc44b08d147de29d86f70d4214028fac2ab21ea3eb67d6866a9e4f472407e8f26a3e3198432e8acaa3b70eb48a050838b46192c4294f018c7a) (ReplayFast.packedGroup 6 0x14ec3ab86450c561c1c363844d17220dc43688f0d101e0d1c1aa8f9f13150dc6363853b0eae2e448ac8f9b103e0d5453e411b871a0dc408d466989d650a21d0c3a10cd22a941d0866917022aba5d5c4c30aea209a5c0c3a10cd22aac264853b074219a441385751702263c48b8aa697030e84334881f069a2a42413c8271e7d27161a6881e8cd31d5c33486e927220ebc30c89c4961705b490c49c585aa41ec368917b0e6b010c02085bc8cd31d5c36387350a761b4431e89c516ca2f2436e834d09d61bdc43a881b0a0227941f683b1030216f495992b70cd208a24e2cabb1e0218f43688b0b147a0aac4e2834706aa2c041678301034a45041d889ba938b28f44dd83b1030245041b189c516012c2e275853b0d8e1b741a686f7207621d4415881b0a020fb42da85db1616481c33493ba961705cc0c0854d12fe181492e49c5873250aa42fd3f128251cd63ab86d10c7a3c0439a8ae30eae1b4431e8f010e6a207c1a38355069a2c1c89181a522820ec44e0481f89921d5c31e86d10a7640eca438bb327824c1c1b4807f02de217a39ac53b103e271427586c720762e04415887527f2206c0b98501240e19a439a481f8a761134363862b09922e44407834706aa0d3453e862b09d60b3c89182ff02320694108850528ba450440f880104d20ec43e3948724b625ea407c6c720761bec407924e938b0d345858c3b13892e0636386f70dba1b6c4e28bab17013a3e1d8934a98770ec4a354bab87623e8a5c8c4c90c561134275887b10ea21f44088fc510361d9423593f90a0a1684051817302322e3e0f881b096b7205c16784f322a6504c0c4822121311cf6373852a8e6b0fb49dd4669859e0e2413d86c70a0a140408c83ed22464acc9e09127016a06c21d0c7570e0e19141d087350a761cf4374866917262e3c5c888390da2506481d8355162119a639e86e90eae0e8439a86450e0e1b44a0c8669068e0d547cf89a48cd314ec5aa84c9098619a25aacbb325ae4b54a3f885f89ce3a3a39ec75707421cd429d86450d8e1cf45c78b550e0213ac36e834d0dee21d440d850107da1b447cd85bd06c64fcc588473d8eae0e8439a853b0d8e3e6c1b19481187630e45d984c917562d6c89984eb0dba473a39ac7570c8a09d4a3e93910e3217e439e853b10be1cd481d83630fe220ac5d98fcf1e120e8c39f8f3b07a93f3e0b981a11af2165c2a489e290bf0d1c1aa834d10be2c0279dc5971c9d1cf62fc875728fa1c6413a93910d8e14ec79d89c50dba0d3437b88751f8a281427593f920ce05cc2b98f090dce1cf49e64f3b8a7617e413a939109921cd41b18bb306aa0d344d14c239e763cfa5d9ce4b1c922c6698d84412239217e9d581a522451cd613a870722061cf49fb45f98762408a1d0c7570c8a1c3438387350bf21ba4368941907422e3c588853b06aa40ec41589cd122e2e343f4c57520ed0e8613f853b07422eac58c84eb06aa40ec415885f20cd0e8629d86c70992521c400903b06aa0d641e68b170742168427587e9106e14143c88fc5023a03e49fc4b91939a245c5c684c70aea166a42fc5750cd32e6c48b89d68bf31cd43ab86450d8e1b445d98b93171e2d5429d84eb0dba0d3437b903b10ea217c40d850107da447c2da83631622176c16293b127862e442fc8601187e439c3349163079e308a5d9c6d10c8a1b1c29d948917562d6c27586dd069a1bdc81d88751056206c83385010aea0fb45cd911f0b7a4acc2da866106c644cc10f93b1278608dc5d98c3f08323f3aa44c53b0da21914a43903b1f365202a43c4c90c56203c41c885f0b420f3c335866f0c0a493e2ed924ea0771b1c400881d0df61bdc2ed86a1207616d27cdc47f223e228c113941526aa10fc01893951f36432ca42c29b290706bc17e51598dba4562a40c355069a2bfa7cfc3b30dd23e8c7d081430b1a4f547cf547fa5aa433a39ac7570c8a1c1c13a939125ce51f438c873527563c24866920706c61cfc39c873d07620b7431293cd138a27044dd89a3116613241aa8fdb09ba51fc4de53cda19a0b7478483b1240e4eac32282750e0e18949c892e7279a52044c853cd80e20094a2a93cca9030d8c7ed84dd13360d344cb8993099251fe2ba8e668e6b1d5ca3e8719034e06140c081890eae09d49c88645054229840a282a304b60afc03d854100d64b9ca3f873b0e6a1cf495b91b4a8ff09d43838625043e00cc1f083e5272a4f2aa3ecf010ead430616690c0a8f7050427a8116a2cf168c8b35479a8b61402824c6ef209151de1de8f7ca8eb1bbc84d547380a642649608116a8e306041de546f82c2401aa36c8a30d0e50caa35c181228151a69aa85b4a8cf1b047e1c2d11f85519608c81b2a8c74c0c36046a78c161a9c1b9546188b6158a701d4371c05517e31f8486a8bb0b3c1c4545b8bb60fb42da545987760cfa3e5d01321e90ace15987cb0f3d515e1a482eca8ab014402985d88f7b08b43de879e96170d541a68b0aa8a718bc226846aa86f50dc710545184060d02a27c20304714f761f693dca89b19042dc544b875e4432a24c3c507a23672a23c0f90239141e01b803b0a0d51162ed943ea887177436d86f4a88318fc2dc543f954e45ac556543d87464d2a92cc3af24b150ee26291fea87304642825437878e35ca897c3a5225d50d627886c0a8671b5488f88a3044e))))) (q (q (q (ReplayFast.packedGroup 6 0x195ca3455038c8a44aaa80c4310edd53fe1a68318a7431b7436293a0a9fb15dc8334f5783fe3d5c10b54fb8af23c42a7cc4190a6953de2bc84c70b3553d632a857b0e651c762b085630d621c729d0c2c907564e82a79c6170c3a1a3aa78c65515a153be08393e48bab195c2ea54eda2d62662939c27524e545d61a59174a9d709d415c54e98c6a217e36a885ea1e346cc87845b58dd616d2a70c02129c1539e31d868ea9871c5c1b954bb8cae530aa42c2272909409ea5d9026a6b719349ad541b8cba1b94a0d53e3a7c61762a72c1390a81538e1c3861f21f15386036812aa9bf09847ba51058c864412a6ecfc509d6153430493c2a9b710541f554d9809e01340f253d18d5a4f42a34c6350bd651a29fdc5410a6116d62da935521dd15a622a856927f61ac42af54d1a6b24d222b2c3ab0592157c2b2857302e653443975469a8d21752a6bc1632431535631b86d12705534e09c9218891346e49af8488a98718d4a6154cf8886137a883c64d220d461e0c194cea09740748a588990c02412a809c26b072e461c8098372a9a33c5c1bd54cf8dd6106493a930d0a694a860cb85812541170e2ee85c2a99b1b6442b514b8e021cac44c914b112d0bbe16382eea8b7207440086c70a12516c37953fb8c864feaa65d16b047153263a7886ea98f13c48cc54c5a09620ac2a350598a0a41642a354c38bd61a3aa60c61f05414a662b59298a97f18d42da51d1a3a23e52931cef71e82498a0c5c18b08c2159aa5ec63b054152ee30f8feea97314bc96e8534a9131b54a448302a96f3e1c0d8448b8ad6122a8c3c397230d52d63749494a96706d40dd809103354f3e11493c9279d031607180c4a963063486654a98dde13c40a185810a5d4ef616b93bca49f060ca51517fa49e45fc0c194a88fbf0e9c3ef54af9d363a8c3788e52a5cf188c22f846125ce00caa56c56d08fd52ae36885b6a9531874a5054a78dce15fc95e54a58dce1b02927c3b5249d1f1639687c4a94716047944e579c02395a42fc73510bd52563a494950e994ff60cb93fd1fbd5286278857f0acd527e0c682cf28ba4fac3118fdea93b160427887090a5e074ca33549b808200fc18248a58e4a185c452549986aa417aa4bc583263149f6373927ca92b19643ab5493a8fe394aa48c319025a14ba95ac4190dd6197c95a48558ca221529c1c6572705523e3228fbb0d0e16daa46c6eb22a53ff63908ffd0e493efe7df8f3ea91717ac8b55489844a088411c53838bd64e0c2da5487905e3cfaa40cd0b1dbe13f4761522f8c8615bc39286b3245d51f6a3890cca85315ec83b53fb8ad21c928a5d04b1f8a452a9fbc65b09a21a428e6c4eb069a1b6437f86c727864de443a822b239a4e32355c6ff0d554e868d993a0a7e71bb4831506b89c641820f6c3a70db21bfc1aa82c7071a07b4835869f8fc21a7a355c1ed0d56412c80b869f9132498a0f6c60b0d3d07a60f681e9012e031a9f8ce9b1d1613f467f4fe59fca3a828edc18123b53f967f28e76a79b1ac429a537f8a5e14b4279841a9ed30a8c1018f68a50f4b7c0f3525d88aa15ac45252518b0e3eda927c6e70afe1d2290ac07b242947c62c68748a39f41ac44551cd8bb6418a778c18d1de145fe2bf8ff2a2670ecc3748746a23b1ba41d99064a21f161c1d8819727f543e6373858d1fc1439e2c390c983064e12507c6c7141e4562858c4d108a2121a81ec4d108a243e27e7c2751eca213410e90209f6f0ecc7764fa3876616347764f9b869a0e947cd91589f3f079439f81e69f3721fc3b383d49e7703dc0a4917e9e1b44bc8879158977f42c42a4411b8eae469408d4bb39d2e51fc726432f865e45625b2d21922d52c9e2638575250e1fa255ec38f146d271686487e8903f05b40fd43a184ea4e42197c8730dba494208dc7570d8e0e84197811b179214ec27589e50da218f44e28b65122e2efc3f4882b100240ec282834706aa046440f8b26938b14ec27586c7074a0b241a686692076182c3f0882706f519a638182c90dba47348ac411b87422aec29d87570da218f408d86e9157a19a443a89c5176519a6275853b0d8e3f1440d87cd0a020fb42de82110fd241bc3344bb38d8e1bec1a383551f3e269a55ec63d0da21c1c7868abd0dd214ec15d89c5143e0e3c155937f1c312af6166812906be0c024e2c5db0bba16d49aa8abd0ba319742e8411b938a2a4ca0f84eb069a046c54049c58eae3e6c549941f143d19a65908917134d0cbe19783a115c614ec5d586691336245c5664669953a14ec36383a505921b741a68669104f05d40bb84eb0d8e0e9416486dd22b221d4439881b27861f5428385050b4a169c18b831900920dc63ae814920790cbe1b8832e8bdb13a4a1c432f87420cbc26482bb144a0e3c15585ed132e245c26e8e108bdb507c54c432f8d8e14ec26488270aea15cc3ab8707138a507c5c891f10bda1ba477686d10c7a0ecc39a88af1332264c20c91930bb20cbc19a86c10a5a13d4999931b21b2463a2f6d1f1152a2a6c37386d10c7a45ac20c85ed272a176401890a507fe16f24e2c53b0992209c2ba89771442245c4e28a1a9723192c2ee86db1f6d2e063688b558c7a16f240fc2cd0601203e2c6874c86e30e843ab87070c8a14ec2648371101e1b447868a87071a0d545aa480f86e21d5c7cd881f06aa0d3458343718992) (ReplayFast.packedGroup 6 0x29dc5d8916f0d663e6a2b4c3991ca5122618483631fe20b14363834d1ed61b74a8688751f8a12245cb893f128222045e693c327621fa46218bcf203a2f0a244d50d10fa1d9443a853b058a1b1c1a68f6b0dba0c242b786430e4a1acc7358e4d18820e649e190270fe615a422a8f1b0b5615cc28884890b36397c55e8cc0a04f2ec47cd8a76a03b522c3aa4ff19ed62c7c596891b123e220432190a10ade2d243aa84eb2a1a14ec507887507da3f143f48b3908a213442414ef18b263922440c8810ada3bc27e8c2dd22ad3e6ea3e910c9ef310a421692949edb03dc3b84f6b8206061c56f4f5d8bb613ba61ec39118791f2e3e5906c9eaf3e9c95d85d29e1b1b148ac8875187b3c543b18f990bfe1c42604c23f1ead2fd621583f297d71c247ae4be78dce47c25f1c639216126b63a793a6910315b40c683890d6626b44404bd782a21dc259dc6eb29a92c8e22084de95df191439145d18dca174255ec49313e929ee26884b48b7742942dd437b8a761b1c434837a914b18f439a46d38da615b4452403d807a1c242b59026942f223440884c323fd26b630b872490d7213c39044f78c96177427b4827906e166a3eac55f10551c8632784c70ccd1b0e32586668cd3022c8eb45a18e0e1b9c36085351ef215860b192270289157e31e86d10a761b1c400881d063513e61f685db216913de93d902a86f71dcc43a8819063751e4815418b829213e20c3c34d074a0b2436e950d10e61f5418c812d10ea3c5427b831b0612157c37386590e0e15fc2789299031614d429784370a8201cc03b816d02d2061c84880b5036205cc2ac837b04d218d431241878afe13c40c5865924fa0db40c383b5018e060c0f3455f8abe0e442b08ae70abe0c6c27b874f0c6e0e3438f86ad0da64af42b088630afe26b227bc31b074a0d3408186dd059254342b0855f10e60e341c8838f0faa0c6418b812d045613dc5a9897312ea301c53d92610c7613c450b858103063ecc7e192e7024e045a0c3c63b0cb6116c278857d1e32062c0b98183030e0dec1348f6a89f303dc7b644f789ee0c6c31b855f071a040c2b68473249e26da27bc56102062ba218dc309063619a427b87570a7654342b0855f10fa1d9427c836d22fd13e61c8875717c6300426383d70ae6166a27bc6690636040c361853b2a1a157c43d887d07220e3c4278765181e2fc453d84c70b3615cc27b856b0b422f541e7862b1fe113de1c68b5312ea25cc27b84f904e6087442694148d8719a408185610abe0e4460346699e92040c2b0855f2a260e341c7811b0eaa19a42b68ffd0e4619143698a3a86370c6c3ab90a90abe0e4418d810315f915961c890e90e250c6e1d2834d02061b7416483092a1a21d478a906d0ac2157c1c6831b0aca15b4854866994ee540c5a4456586120b2436e834d074a543443a8561063615b42b1c11b0ea9157e2b082c90dba0e941a6950d10e61f5418c88751e2a14ec3638f9b1e1a0dcc0a5826f23ad0c6e2af8f1b0635157e78a86c70e061d5408d845b0b06157c2b184e902e6509c4344561aa1a21d429d834d0d8e1b74164882729b90c6e39187210c8a1b4c1b18e53071a2af2081c5610d8e0c6c081901d0ae60eac36e8fa90c023f54164886b0a7615941a6950d0cd221cc27487d5063204b457086ab8dd653e22b2c1030ac221ac18d83ab0dba541a2b0c56106360eac0818fd5203a243c2b2857729162fca2b2c57717e9158618d8103203a0eac36e8fa90caa15dc5eb431b8aca1b1c18d8103203a15cc1d586dd1f52180430382c92a1a14ec43a86691e2a13a41bd81730ada15822b2c6ab08b60c6c2b6831b020640742b983ab0dba3ea430387271ffa1b0c2b246ab8636040c1d586dd1f52195479589e886374e84355831b0d8e0eac36e81031f52195432486011faa243c164834d16762bbc1d582c90e06300460484eb1fa24de2577c2c90756040c7ea86dd1f52180418d86ab15de2c8c5734b3b97c62f9c5f58b238dd64732355d3a106361b1c081901d0ae60eac36e8fa90c02181c164950d0a7621d43348f1509d20dec0b9856708b653c22b2d4310ac90c6e9d08adc8207226440e950d112e3c548368a232a1e191444c87d907561c9c36e82c9020644ac9058755069a0c640968899103a228c88f94150bb61a1c9aa802507c61be4a1985370d7214c2081d50f0c8a225c7e281030d861a6c36386c9220a1c94591856d29fa2cea081c30906c6225c1d587270dba0b241b69515069a30f444c881d271a1f641d582c90dba0d3418b8245063245640a784310636227c3b388971e2a1f3c542838d23020f4c1ea86ab05da040c06d8770aa3354345425515aa2a226440e938d0bb60d34a8786450f9e0b24a5582112a2e543459d5517871a0baaa8ad50f2a2715b4780550faa1e4e861c893a0aa2309cc11b4c3da7860edc61e550f91322074a868adc9e071b1c781550d8a761b1c8ac550b8cb612e2783cf0722d5542634d90668cd71324315866a97a3131c5e84f338af23cca24cc4c30931474643a88730ec63bdc8e851578cb6455a18dc049008e0c6aa83cfa90caa2b22435c6dd0d8e21aa825c6d30e4121de2c5927489df1b24277486b85921c0c2bb84eb209515961d582c90e060dec43b85650fc218044355505903a1a7aa7ac5791fcd3f461158fd0a0d753d42bd906aa8d3)) (q (ReplayFast.packedGroup 6 0x3e5aac9cceb1a061664683559189d641aa77ccef90e61473e2bb91af29f93db60238f6c873f3c4c1cf834b058a473aac7c6350b7142de02390b6ab1b56247c49134a9f753ec78f8f10ab171a8442b5277899249daac4c5791e21561e31a85bcab0b18a438a558388ce044a6aecd5d05d235e2ac0c6db0bba40aa5a8c63116a155fe04380cd2ac62502abed0d50df5473629d91ccaaf71bbc36a82cd2869229636888a4a9371b54166949aaaf3014402786bf0d6e0d12abbc36f02f1490e2b983d685f713f417d4061a48621b202fc1ff00c2017c3df87b50ff208c4984834b0bcd1ef63de812eaaeb460c9a6557388423e12ab8c4251f094c7e072931e86270c4c3b5556f81f21dc2ab6c2651f0104f6013813d018555ae3458756aad309947ba55678efa02927b6c1491ed91e263df8788a6a3108c9a855658e7e1642ab1d1dd0149558602780530a61557e07e8130aabb1a2c6b1555b82d24bbaaacc77925c5486e047921aaaaf022406b80a4aaab021c052554b81f2552aaa9c0cd128155460e281faaa9f0124122876aaa9b03bca9d509f81ee427aaa5c1510239552614491a8a9870ea45484b5184d6530a43ec87d16a12e2e5c58bfca1ff05bc87f8368aa8f076c1c4554583963d425ddc38d1775550e1cd8391163d550612c8238aa77057ca9d553f84fe0ae2a9ec2c7072a0baaa9dc1c703f554e63aa912aaa6f197c20c937caa6b186430f868ea2b71b54a4d915aaa6703bc81a502f888240baa98c631262d4d766dc8ed70b2e3b928edcdb91dbe166476b50899c7e422475c441b806208d420d5089879236e27dcc61326b901ce0399089075a3ee412b91db06d554be15588f4aa5b10fc00d46978db215dc363853b21ee1a5aa95c3910e293c969de8f24aa53335424b8ec6aa4f3b64766849319b5545637384f12a29548e3308451097d209e2ba84c32a46209aa92d00b1559548e7e2876320ce1a6c8575521998224b2802c65b00a6013422890049e231954788551f8cba1b94a2a551d8cb6185c24f868caa3710dc22084b4a67b010499e5515809e014c29a49479292251c01950b9a17202ea9efc6ef05ae1b02887c197221e1ae435f93deaa1f0f3c1e48e86aa0f0c441185149820a4522900c053240153e60c68f08a9e3074c986518789e2461a577c75515dd53762c683b10e931b9c3a4546586c6396a438c0a328c9210e7ea884310e11a7e3e7869ea95717aca5554638daa1c242309462a8cf1b5438484f10afe1b9ca3354d78dbe1cca38ec56d0e390b7e37584190cbe1aac36085d90286489c16f471788ba030425f43798e2e0de2a69c6290e2146be417889d1062405c8d7436784ca0d9aa5ac6d5214a08dc12b82fe87170b6c13c838aa9230bfca3ec257238d0c0636a8305060209748935381889e4e02a1ac709286951e61c78372a867198c3aa53878d521a8434d8391074e43c68d990f1270e1c4201fc6d5008200fc181529389a602fa877c18128b93aa636a82cf29364a4a2e9c5971d5116ee2f590ef0b76174a3afc7910ebe015408e54318b1a1d5c87d4a7b88a229ea4e2c9c52a19509e0c38aaaa81f274c0c389c094ef012453b53dfa7be1d32786c3911e1921ae435888ca53f0e0494f53c3840a09f29d8c255057d2e2e5dd8187171549d68b5927529ae1aaa5ccc899103a40aa5b5cb6b02062e629d3cbaf02062df28bfc57917312dbe5cf810316dd43de7f490f689c71fa4271917ea743105425a5379875220ea43bc58b10ed46be1d391aea5cf0ea47ea8aaca3271aac20c914f232605047ed51af8e621cbc30391aea58713f467d5299a17e41da942c07f03f549ee3268730a4171d5c85445838b06482a934d2510b0e4f7a905c45b0acd21de8b5887729a61aaa33ec67d0c49482620a8534a0eb41d43c651ffaa1a0ea48e851f1830e2ab28e6c6db0c52177494251aba812406a8bfc6550af61caa8b9c661096944567d591730e5e20bc35094fca08318ec82050e9813a503a858c0ef0581025e0868097033540de2498d36a04f110c904501d86aa1b2437a4ff1830646aa7e8c3b3296923261d988c89e231b643954f0b8b024a6272fc6dd069a222c44287d9103a3fa48ac90610a6e1aa4a484cc18aee3c2a434c2c50d9e21a2622c5771f7d31060c18f1897ab15dc398870f112d2f3e0b68083086e110425b4bc38dc249a25dac411096d2d3634886950c6e1d4255ec209046d29de11f903692e71e743dd8a5c9283021c05c40c981ca481496180c8927f07fc988491f9c7633d427e8e289237369c6da84fd19d921f61978b428e6b0f2472d45ab8a2e12da244c4eb0a010cbe363830906c60d347b584890ea231147298c430a7654342d5832f10fa0e6c27484eb0eca2eec4b98975180e44540c68bd51e324ffc5f885731e2116ae2448b531ed62c7c385891f12360c241b1834d2a1a1d4443a8e531f8a1d8c1ce9135245628ec596862904ea4aa45a692cd16921fa459c4489951e0c241b184890b561d54a8688750a760b147b58f010ada1cd45d88bab27622e84a458bb48e6b0c241b184890b561d5436e82c52a1a21d431b86d10e6a14ec38286c7127e13ac5d593b129ba283c0b983ed240e42d49dd939304ea43344b48fd117d124fe78087f38ada2ba22d5d50d10ea0b14363834d1ed61b741848e751ca6310c1cc93c30ada) (q (ReplayFast.packedGroup 6 0x1cce370883b105e15dc37f84eb0a8e1814304873310d2225a576c435094e4b4241dc83b0aee22748be888f15d920ee41d8f0086eb1aa41ba483b907615dc44e917d15b52bb639787310d3217dc7ca8af8907715dc44e917d111e2f5457c889d0aee1cbc36b883b15da15bca6a4aed8aee45f4576483b913a15dc93d8fb715d63f9c41d8a9d159a08d42c5899a97ab2f542fb922a95db2bb47dbc65129ad1f16135864d05561f149e24be5889a4a2c85749ed8ae615d4a9e89ed0cba3edc4c98bd98ae608d24f6c5732a7a15d44f68917133127b62a189ed1f6e232432c8be502362f6218dc53b0635464e129944ea29f4d0c0439562817f135c05f4093812602d2050c277015a05fc050467184c60954831445d8886139a11ac6ed0cbe5154a9b841922d608d4a02852b0d76426422e914f097e039c04c8ef30c7e19c2295d16b2a6e096411a84190dda197ca2a91930a561aac0a081631fb6007425f540582865012a9ec5770ae62bc43768ad30cbe51544d095370832050c11a94058e2e426429a4ad38aea15dc5694f4fa75609d4167915f0c82089ca0245cb8b963d3a177c6cd05dd54c612e83609f530e441d38fa9112e3c543b18ef58e261a7477a4fb19f621c42835c3a920d50bbe01c8037072a0bbaa97c03b006e14ec281446d806a00ec317846caa2f0e6c1c88b10aa2b03f40bc505581ae090482a9556a05f4bac17487b30f264b6200ec01d205d519e00e9466a8c70074a315389803a4e22900c01d24013c9600e8f24a233007488c529f803a4a7a8c9c01d23252f3e00e8bce910300744405157803a455a9f1c01d27c54a9600e92a4a7ff00749ff53bd803a4ef2950c01d2541523600e948ca93b0074a4e5475803a51d2a39c01d28e52d6e00e8b5a9f9f00747e75423803a508a7e1c01d1f854a8e00e92a2a08700748215021803a4082956c01d25594c0e00e9302a05b007481652a9803a4aa27a3c01d1e8d3f0600e8fc0a31f00748c74f37803a3cda8a9c01d22a546d600e91b4a2f700748bd5099803a426284dc01d2135424600e90909f7b00747de5047803a411a430c01d10c13c7600e8f1c9fff00747ff4fdb803a3f6a22bc01d08ad3bbe00e8eee9ebf00747af4f63803a3d8a7acc01d1eb100ce00e8032810700740415237803a18ec91b54ff991e0a146e644638cb20ef204fc09f08c5529638394a48d7b007435e82dd05b609d48ab54e383020ec4a715019803a110480c54db829a04ba3afc0370ebd16ee32b85baa423012c9084bff82d62ffa9a8c04b26a1456e167915a94ef00e453b51158aee445294cc6dd29fd436636592988c43188486c54d18d9a54f2a4dc0e32a89461e2be9186a5271144949541b8da2506a7a9c6d51ea54b660a492d8a91f03e497a4327883e0c9aa3dc39d2a6113fe11f84fea8db1d3ca4d5449819e4bfa887c3b1221d510e27994da85b30b64a3d51238daa448a40bc6d5102d48e636a9238a48f1b5492342ff8daa0bfa182c6d5060951062bf95148d5f1abc35886ad265913de36d84f6807b18fc01e543b8c6a51b286cc61921b147de36391f681ff1c0407f5437858e545a9c1c6352705506ea47916ea4b718b492d54138daa504aa01d449286d4ed61d493b4a36309148d853fb8c5650ea9ebc01d088a098c82352d981ee0472919c51f1b2d434619490d0a4230374ab951ff88ce21aa8c5c14901ee004496c51659b260f1c72951338ec63c5416392330bfe0dca85fc6eb28a9416e0368053009e01c435686b127f5409e35686b10a613f3608188b49f5f05640ab86f686071b541814f5da3923cbe2ba817a97ff4b5c0fd48ff8daa0c941b148fb82c2147c8fc81450a4e489a47bc2872aad23d62bc8575141523c600e9026862700d418940118f0e202405d8011080d0fd61ee841f07e923ae2d686c091cf095c0b382f306c1238e01a80d90ed9237e0b48f928a7b012c29e94d091b71bbc29585310286164246bc33b22ca0cfa465c6d90dbe2ffa455c6c50d9a3f32452c4412ab921ae06a934c89df20743ec86dd069613bc18b85db28351cd639a8da3078a361239ac3d10e69189e0e994028a9b00e48c545098daa0b4c18245038a121a6c28140758fca405c41788910a9a010e2fe871480830074027905a807f1b2c85f93d6803b23dca20886b00ea237c1c8801d0082010c7d7911f0c4e18d4a979597007e4c5a435c07511be565400e88a50082010c1d288db11563ebc30986350eae44ca01fc01d110a22447a0876706e60f4c1618347007d01d6797801d80ea238c00e85db23fd0076475801d11ae229447d88f511ce18a4435921280eb007447388eb11ea193c46b88a511f61b3426280752072232a03ac8eb11ea131432788a511f618bc46b88f1111a213c03a866691e318bc90840758082010c2ed944c80e7188c243401d80e623fc47b88d70d92563c452801d00ea0d5447d921311162074a2188f11156245c11b88db1eba44b2ac7c8f511d7235ca2088f70082010cac783550bb60e6c36688eb0a7655f48b4559b9c36320c1448dc6aa5f54bc465559987662f9aacbc26b1195565603988fea93718dc32c868e9f3b113c7ce87e880e701cca20c8a511f547fe0208043288101ce47591ff11b601cc47b949b11be07b446b407380e622aa8ffc6e10d9647fc47b4f2f8daa3cba42bc8571f12) (ReplayFast.packedGroup 6 0x3c8a4f5d3bd067d23d647a89eb13e92c7eacf8b1e800b035400240bf8cb602fa8f0c0ef24cd3d9e11f91e0812f074404b409981323d9a90bc149242d37161268dc4a8cf18dca555363847e4d8a53dc65b14f5510ea209466a21f161c887445988b2510aa39c02d28e50b7e2c582de8627035418951cd8d8e4732a4ec6d529394f8e37593e29f9f191c7e750218c464082a88d5111d5d587e0b49218901f1b9c407561d887a458ab0dc16d25dd576e87e93550a69006e21e801aa79b1ab49e647358e6a576ab0cd071096d585e2c584b695a72b4c2bc857715914a2e045928aaaeb0364aba55298c46083c7ed5527874e2a926d6ce931cce0f346d64b9f973e0e3459b54ffa9fe54a4a93561581d2207ab09c21f0b79584606980df1979583e2129486ac1b11dc0dd560b82a2052c66f5609a6060c12b03c0cf01aa318ab01d6031c8558163258998ac07377c2e08e2aaa23199475e40b1816207e40db429faa22429414f5601862a0c4472d4deb848637aaaffc3cd1ce9579684995e4abfb198c3ab55fb88b611442b85395855626023dec14d0f79024604880b480e718640394f558aa615c2105c5d9272a082c7aa55f9878a35aa89fd2b7031e44faaf8c2731ddd57069818f7098e30e4458a4c6d98e231b41e58c6e8f7b0c443de54c1887a4fb2701ce0328060f2472c53cb81b23c82898c6412795395613195949b330f446424b5596aa5702672cce51b31381e14882970c4936466c88e51079e381a37dc6172261184e30994c08df30d245b646998df21a6437d4de19fb612e26aec2ab143117be6928e45062a378214cc2990bdd339e0a1836299cb57c472a83c31c910a06140957e99c735746718ce505c6339aafbc5971d3955be0a8956e9967012c0248045196557d612e836aabdb00a4af645f5a16a11142fa55f38c7a4eea11dc257063e08eaaf8c3c7079a39fa6cccd991afa0efc6c4541180565042af6c02d0335086614c829304323f6c3124b55abda39241e78dfe8beb17d412f8b54ab8335bcae08d7cabdf02740194dc5849209446e255ed879a0f447084d919b220f3470c55eb831200ca584c5c1161157a63d782169abf014412a80829abb357417282e71abd5546071815f2aa1555e2cb85991c6d3dceaab8f72824700dc0915327810e4c9aae2c0dd2b8931f663e83cd18fd565602695948033006405a55e780a2020aaf2cd771db7386c1e68e089d9f3b3c76d84251d8d3b3e21784211d9d578e12d826105f9277e26484c713bd578671e85971c5d577e1d2898cabbb01340708082ab8b033c66a466f88765712336c66f0bee19b2aedce091aee0f1c71255d985562892ae2c0ed2b89575e1558a28abab0aac50f55d385562882849c2a721260f3c1e58d84aba317d4a8f8082ab9f014c2198082ab930144ae455cd855625daae5c2872aa95726981803304060c12ae3c2ab1199571600c8d60ab873214abf8cbeaae3012cab84c6181a2035c63055c187963622adfc0ed09cd2dae2bb857916d62f82adec2e503152b4e5698ae8ab772aac1d58a989dd3109c1ee8ee8ab731cfc3a855b78926171c3c58326ab6b0a1cabf54079b0635d41e58d8e9bc71b5417a86c09bbb0a54a034dd79bba375c12782411bc5375e6ee8dd7048a381a6eec24304a209346ee55b39bca09047044343868602d2266c4cd07e956c69cd84bd081944fe89f8032a7a71b4431e93d3216951d616a94748d2f13ac34b55af89d643ca8c7c65f0e160e0c8c786b928a90d3e1a78319029e1bdaabec6c507360d54abe9316ab371084248918aaa1332f42498e2aa9ff549c24a849119a5496e124824d1b8d428eacd90a329fd20e626185750b3620e441b881d1f8a542437b476984d60e3c836876924b556b6300914aab5710ec27346678556288a27cc62b109e204423484f90ccd56a60b580f111e1569e1cd9168803b013400e55a5852608161028228ab47124c2e3878b081147f601b91fca6a703b421d9352ab43039c026816f11e11dfe406877ea9ef03dc969431b8d8e0c6a78fd4f71e3e562211dc20b0475567e16382c9161d298e2618a62ab3b16646a955978b323412acac0e50105563e6c28e6f0b3239a2666c727091e15e42c88cccaae7013c028833aaac720d42ce555d80a209640414f739ee63b62aabc5970b2a3b4aaa2c25109c127ae2bc857713d554f60a9815b1a0d2d7e21591c0963f2d7c1628b1e8bfb17f434d8546aa6f1b6480e552b89e25292a7dc6d51ff9518e163838d06e5372e22f94628fbb167c3ee8714831f0b740c78384977f14ec5df4c239846429a67eccfd05ce372a9dac62b099219ba8d9cfc9046d44961d486e107220b246cad3b523662214a95475f80fe4492361c62b09921b0a005c08902f10026130825d0535001e31b86590e9e1a32002c00b0012001c002875f1b29535e7ca82ff05a208daa62c0cd25c5521e01a80d71f0947b607191eca89f03649a654058db215dc39553c58af253ea899c389240e0b748ab4395872a44ca8c3c56d22253ebe2788f190afa14ac8c344cf81ba1bdc3798faf099d1806302860129893ba69a784671dd14a2e07e817a957f0aac55f50f3907615dc8795177907615dca434fb78aee20ec3978731105e45da7cac2cd05fd25ce01b815101b61d823dec24112e61e1405c800d001e1ef25eac25b05fd)))) (q (q (ReplayFast.packedGroup 6 0x4f6458386f92b222c122f7d3d90aee15e45838f190df10c3e18785ef1a560c446f353cd967e5a1c9e654f3ac0e59c463a4be18af215dc5f05069a0d238ca937d669193941a67158cbd1c5256dc6a14df98c3241a25f7cc050aea2fba6f5d26f1f663c64b0c94cf29e51ef669d8df91cea38fc3de8cd89a3b09446f5430f8bde0c3c1868d1cad031e749cd447588ea500259ac6d90dc22cd29f0c6bf0a61482601b876ea3a71b6c5c248d78dde235a744c43108523a226aed1d31aba5a0283ed13725ba3e4483e51b5abae2bca8d1c03321324822838c52d00a646d259fc6ad0d6214ba582d685160a2cfa7d0ca7d06aa2a7a59ac6df1705145e28b90708df32cd458186f89ae3164c6b84d1182b2344271cd3e1174137d63778fa0895f031c13e84ae9bb7376c71c82411be9376e122824f1bb541361fd848c97870ea4370904d17853e860a191a31f414a1e0a19286ad1f124c8c554c3874e530ab46c27321315a2e56e8aa1030e2aca6c4caaf15b2061c54e4d5d8b2a164c6c44a899aba2a22b44c43509c92c161a68b04ad0f44dc9004bdf84ea191430986fb0c492cd65818b3497932f242618bdead0b0d241aa8b749de33bc472545c9886a172276ac5751da93c467889428a53f0edc75d41ef8b0a116c32d81ef27624a7c312556380de01b41b5957297e743dcab14b7997e6061c5bc568389ba3a4ab40ce930b32363a5e8c4c317a159fe31e86d126aa16f242bc6d90d8a215a5a2c1c916894ec602680532c993e2e1a2833f25aa3d7a5a2c1c509752c1e7c58b07069a2d129c3c3a915312f960b98be4a547440c15d8e249f170d547c5512d832e3f049514f8b968a0d245bd4f11905e22747884beda762098c896488994c23d1a181c2cd06050dd636286f280eb4e1c1d3807511123e2c1ba4b6f96de2fb2b3ec21f09f54f865f78bdd030e2dc2277c3e5013d0dde16284ee86eb0dd41bb52a5a7c20d120f7c19703de4a92b3dc47113b9120eb3b848299fb33f47275407a2ca3a1a65accb5280d59e690084b68f7b03443de56778c2e1874346551daa3a542aa88d5111c4932d665a8e4f07a2385ab3ad57313d559ce121824d1bbd59c6b0380cd195d59beac2916913f559b61aa8349138d59aeaef898eac470484b11878caccf27ec4fe89d11302507c4df565384ba0cea728c24d049e3942a06c25d0451388603f807709c935ce34595aa93b7276c1c8839b13492796a068e21078635ca4efc9df13c957e6b29899ca307002414d8d5185ee0daa681d5f92ccd325e7188d511d26325c68191831ccd5676ace8d3eacd331d42cc8c98abf33dccafc56679ee636d2902c38f25c53a662f985f10105355621d93ec86fb02240458c62822f481c1be827b022e00ca64dcc9b1aa938de34186792409341e69f85951ab5326e71b8c9b1a0e3a647369183a91e460c47b56658c2e1874348566381e23d42391c6370e454d0632d93409caf10fcaae4e05859a3dc2700ce571c02366c1e88e1e996b0f3c1e68e04808b01240228cb488bb03cc344845ca68f184c9a356618c32187c34855f99b7a164c6d74ce385c2338ca87cddd052a00a49bd4d699ad2361cafc8d789b33543c70d83c31c4931f663e83cf1b3114a607c85292a95584e75083cf1c814a2e945928f239157c6384845b2be23f72703c0eb1c0e024aa6dc30f29b532ae7e18f708c831904b094c6f995603346374d11829e056c6884d2782ae052c6934e359c7a38d42ca8d72a9a7115422d84dc9a2b053468a545b887610d41f5524ba8b6492a758ceb11d5616646ce51558d8a455291ac6d9246a1bd2a30c1971ffd4f1629d93c494a30e645284edd8d96534a768ca6d071e2e9a4edc9db071a26d26dbc18328c136c674b8d8d0b323a426d5cdab1dba16542cb8ed09b5736c46db85931b55597e26d84d90105471603f91c4acaf19d4b2b4b5f84962d7ab2ec27300653b7676a85991db9596e6dc8edf0b2a3b92b2cc3c31d7135a6b2c83c1077e35a2b2ccd7b079635b27fac7091fe9595e33f965581da024ab27c0e71645277633a964e939728544ee89cb030e28027eec63b1fb9594e4ca898d030e263a75bc5971d6d586630b861d0d25500e5bf8f6b176102fe2c58fdb017d16ae2d596189c07500c7018d80ab5b15dcad655058db20e9c16395051df956b627595acaca305bc803564f8cfe18921a1c0ed068557beaf69411021a57baaf0d5e11ae50de6318826b06f1593632d84bea74f300c9d38c06ac971114220869496070d341aa8b0297172e2c6085649809a014c25b505989d64162916c65921f13b2e765922d1bf1591e0a183b69f133e247db5645856a0adc04156439d76368cb20c5971d5d58fe502857513dd58f60c19442ac770e9c4c745fd8e2a17f4389506b8dc241aab1cc3a91faa2b82b1bc4710d25010e9c383a70aee3edc8d788970a8e1d8c02153f78c724fda82ec4eb20ba1fa27e3cfc70e2622147f48ef710f158d687b8834ac6716743b2883aac630ea4399562f912e3eda4f2c9e5098627ba8eec11323ba554ab16cf190ae13ed63148fb49f5b18a47d69584ac57108403055a38842568a87dc58d21f558a67d98f1908c2031ab13c0e7263558961ee841f0815588e3c09552ac43200c20552898aea4a22acfc0fd25a545ce2289172a95726f42bc89caa77b058c9774f2389e2) (ReplayFast.packedGroup 6 0x496c0de81c91a86390407c808b03f2386c1b781790f521eac3c88787291e3824992848f092a125c7198e2b2b525a243a59535070e45d2992c08b0179496eaa88cbd2a82389402b93cb19ea00dc0af8c3720a605148fd81fb2476350c01680f5019603a4719808b190655dc72085150a4a149c71d8e2b2a12489c0aa842d264a452c36a878504fe0d84114876f24b63822abbc08b092a47243c187a72aee386aaa0c1431c4a4f2c67a815f03f6032c0748c83010e4fb46a180f91c360dbc0bc87ab0f0e02e29f6c1a11c7d4f2e0d58e3ea70f4e1c57452f78a1e4cb2955c4432ab94aa61289570a09b511ca4782e91c124bdc6e3502181aa033c64186b519793f760d38d429f93067467a4e798a3639e27c1c16f24313c2612582451b8e377c19190a49d9f38ec2888e2a865b30dc0ac81570296054471d8e091a4633d48a48105065a0c843578e798a1e1b02736c1a71c7d11ee3138d98812711ec21d93ed186e03b423d843b01263f7413982991b8e386c24794e704fe52ec7a485f32a82377c9b187ad0f0239b47c095dd009e32f4691902f19ea06a40d18d771a86033c8e44e6d986e03b423d843b0126386c31d8f65053201b4736816502d64e2417e89da9cdb30dc14c8dc71c3609fc7368cf5205e348c0b095e49cdb059caf240938c6a024a731c63b2d3121f61728243024521362c8965a891b565c68444638b3239b21fec5970b2a398a183c30704ea087c42643fb994231d42ca8c9c860f0c1c16ec2dd030a4332183c0b304ea40847d2884d1fda096c323848d1e1243341d186b305aa0fec32c86790cee118c1fe938906c606c418392e127b2563a246c0b304ea40847d2884d1fda096c323848c8ce721f4587448d830a06241fd80330cf24132183d021016609d47d2884d1fda096c954864708ca09fc3858f9b1f061acc16e83fb259a19e432b83fd0cee19cc2469645060e051c1b18b351d9e564473c8e611cd232246f2824500964f2a1fdd02114c20afc09580ef255606c41fd95ea957b197c7e986251f922af2b63c6370e9e44aa99bc071266d5a8607596a0ad8b0dbca8a5205a40a002aa6bccb70622329a9c7c25529ad17466b18443086a17422f1c4030bc6219a9c2ca8703da2b522dbcf7f1fd616da33ec67d10d942f631890bd271e0a2a842c04f21094a7632c929c91070ec4441437f8e1609d4312837f1e1e429427785d89e0b43347828f089e474e142b58f229dbb0e4476e50d9872241dc86c88310bfe405c7cc50638bd6418c95d84faac8f07acb2381e6ad87046c52c4dcb89e2372c7d956c18b1e0f5ab5fc7551e910f8e1f19424ad7b13ac5f9c57717e55aee36c8b9922f95ae632b85eb1ead42b61c890ad0a8d2f261d38bcc977b2f2426484c71779535e85294d6ad6f4f0465a56b5868e494ab2ec2bb1c61214e3278852a81f1b241aa9252a2eb530c8ba447984ee5972237c47908de1892008c0d3092600424fbd40f13ed5ace1d1910d12ed5ac679d8d0caa371114b3b951aad5f09d486681a7297931c61cd8c7096fb2df46018187175d5ab636a93b2ad5718ec7b255d98c6a3a6434653a19fb64e84019542787522a5a95ac9d11ed626fa8bacaa3074a2ad235ec6bd1f3541ae0d2945c97cb2a64a138ae496cf1b748ba4b298daa0b3c40b915309d22f9255fd5d915c5287e55f8a1e96032d9c8358bc0952b2a5495a8a9a93cf2c040c38b28939b27344dd818713cd4e0e36886ed27055aa656f8ab5030e2a8a788d4eb254d15ee2bd8f10a81f503c50356a7954e2b3c54a8187158d55ce36a82212b0d54761ee840aa3e347c45c2550590e6133a5fdc6c50d962feaa01c6190c3e1a32973d403180945e61d48a1a88bf00ac018845f1ddd2f168c4916922f22f12892d12525cd064e95b81929b7736cc3788dbaa3a7059c17b900690ab18cc42a50cb9ace432a8c7c3a713a5170e32585c293d755cc4f54bed80f22fb28a7d51d096d01d61c88074817f01ac05f41ef8e1607ba444c689111135ce0798d72a29703348a747df87221f7a021c3910085239e1c695048f8b0e3c3e246bd8c761af223ac6d923a5025604a8474863f0c7c4734d5588de355229ec4210a792d6e36a8b5a869f1b741a75055806a41521cfc6fd073d1806300914aa2674adc8c74b5f80722d7a301c70b2265180630186008beb1b442fa4d9183e23642ad8c4232b6158b6b108760a33f03cc220902c96a30e5c5a84a0dac5a2c8a4ead19f13aa2832b52c25f05fd5a8e038806b09cd5a8614a9266ad3f14ec554526b8c6e49aa63ed1c52cc131b663e8c6caa4f549c5624d158cb23452b39d5cd1335485e293851f102d46465c483a5177119f68c892168ce719cc33e56378c7258dc312455d8e1215728cbcf090e7e465aad9d6732b653c8e7918590936759b44d1834d13654eee31a93ba893f196c312849f0d255a7625490aaa54b4a9419f46818e1653ac3408624ad37127c4ee559dab3a355ab4cc029003e009c13b9156ad2f10d469356019bde580469956958876137a693c47d2589345631a86929a2334446938d151afd5a4e32c865b0b215a463778340ad1f12b42ec56878b5e0a6a25cc6130df612e20c9d13f032600ca929c6d924a61bdab42c2452ae159c635888daacd31084b4751d38dba474aaa3cb070aea1be24f5c6ef13d50e0eaa38382ab23)) (q (ReplayFast.packedGroup 6 0x35dc00e8e3b0b2a024200ec1d11aee0c7c65e801d1c66165c048ce4103c6366200ec31f197a024400e816902de382467a840d14ce348a206c1d11aee0c7c65e81df1c821b8c18f8cbd03a235dc0ef8e410122058c00e921c863f07446bb831f1a8610340e98d23019e386c71f81a5034e33d4641808729ee062c3cd8399259510360e88d991aed0f663d4879d2b3d0c7e0e88d7728921e143ce831f2b3e348a18fc3d903a235dc61b84950d9e0784720840d1c120c7c35786e38b2a38ea357c1050d5e39e2206c1d108191b3e24a83d903a205cc05b81eb0e6a149c61b831f0a3e4114360449587b207446bb94490f0a1e4467a8151288e0b8424a91d50e6912560e88d7703c239042cb85951c664ef471d444386220c521ecc1d11aee3b6c0e88d77011651241ec8ddf0886371c3c287bb047e07fc11786e3092a0c243d886cf05c246a485181af1c7d1b3e0b3809106c112563c187a70f0a1e440e88d77186a30cc67a815101f24ca4a23931302f205ec275838d10d20e94a0e444383a235dca2487830f4e1e143c8808b0422110c67a815101f24ca4a238179071a0b1c3678349074a0f4c9f482ea888707446bb844305ee3b6a221c3091f0e348c1888e0902ce54c21eccddf03a235dca2487850f761e7427f8dc7062a348c1ec801301f208b467a95b305ee3e1a1ecc1d11aee0f641d18d9887b307446bb94490f0a1e7418a8d230f061e9c3bc80cf1c4a3b6c0f08e4103a235dc04885950b2e386c71d8e330882010490280ed19050c560a591ca83a30c5472081c31a861d2c69180fd03a238ec9cd879b07b238cc0e68cbd0f3e1e1c04596110176130c76743d98e96348c18a8e410386350c07e81d11c764e6c3cf8809039a32f4045804701220f6420e8443087610d47148e2b00760f74a8e80170b7e580c0fe823887b30c54720858b01e21d2c69181c31a8603f40e88e3b27361e6c26f84651d9d074618a8e4103860734048816d1046074407892f90105074618a8e4103860734411809103a2014c9c441d1862a39040e68e332c221d2c69181c3197a38ac83481d10842462c90f43158e96348c04887a11c7605b418a8cbd009a038c00e9201010638cc715843d1c52049440687a307b10c5605b83150f4238ec24a8823888210f421b9068892b02449c483150e96348c6a180531c56125c24a879f07b321b41ec44958f0e20249a185c7064e320c71980931c510c567e481bf197a0c5471984952c221e8471d874b1a4602440a480f72b3638ac02984371046320c8189342862b070471287a11c7605b42b9874b1a46024407884412402579c0418ddf062a483c46e47a18f42350c0ce81f720991e863a58d2301fa4e6c3cd87790f4e496c64180890f4205e40e58cbd298a0e3c70d504d837e32f43a58d230a6e15cc0488cf501ee164c71980f1209a421404150218b2a390233ec2e10cf93b3e3bc87a724b6320c0898cbd03961e82048c0911d9e10362068d768f4338943a58d2301121e82767c0910e96348c71f81ab19ea299eade8e1a8f435b1470d440d83e20d1caf241d19c56542424881cd1c81024603e8079010238247af82651bbe390c9928d7703a210340488e330f4238ac53384651c7e120471483dd07e61fdc4019321091e4b7ca844a679c660994206825d1b8e01e4040807d1ebe377c71f823d034e350c5338151035e33d2533c0dd007201243b587610f5e1e042e38cbd0d6a06bc13f8cf525d6386a3d0ce09264a35dc0488e330b2e166472085111c7502460e880810122349c71f40919c1207440498081264a35dc0488a671c7d0246247825d04ca38a42068dc7007201e4040807d1ebe377c0248e43047a403432d92c90122408435a8d43197a47243c287f50ede4c840a581591c5654046914093a6a64b1c32d8092881b390c217842b1c6638a49a99341258d074670493251aee09746e3803900f2020403e8f5f1bbe01241328e431906074420687a11c8207840ed81e31a46350c65e93ed0862109476753ed81aa08f403c80810ec2138418987811c6611949a1848f09bd1e8670493251aee165489b8e3a881b35dc032814b02b2348c71d81e10c4e07747208d430a3232f471596032a82125c3bf840c83a338949928d771906035412e8dc7007201e4040807d1ebe377c0ff804904ca390c11e81d11a46052c18a822d0f6e1efc3b087a1086210ac9798e3b1c52487e46f8cf483a308f403c808100fa3d7c132825d1b8e377c0ff8039264a35dc6418e2527da32f40e88d43243e056471d95410ef61eec11785192c05550664190a325c9487e11e8079010201f47af826504ba371c6ef81ff00724c946bb8e2527da32f40e88d4303be390406a8e43243e1dec43585950b2e119471d8e3316462bb424791b11c55487e024876f243e10c471595018a3238ea9f6c0d51bbe0124721808701721e143dd822d045e0c54b018d230a3238ec0ac9500a64b1d2c691825d1b8e01e4040807d1ebe377c70d93cb19ea40bc851925b835a38fa8f7c74b1a4603f407b8fc91a85413667a841d088210ec21a8e3b1c52247c715815507ba125c20391ef10091d2e3a593ed1a851d2e0af95510e96071ca9d923b1c66496c9e58cf523f6470c7048153019632f48e487850f22413470d525b997a1254a8485251c811d2eaa88cbd279633d40278e252a82) (q (ReplayFast.packedGroup 6 0x299a33cc48b13b6060c33c94d31f65122e01e8a77071a2d044ed803d14ee060c7d9861d09163e8c5a78187161919e6483867895ff0e345a54679807a2bfc4ea85e1173e276c2bc867916261d4c2c08ed8962729dc1c6848a8cf300f42618bd114ee0e3433c4aff92ce2d4a53bc03d1565299e3ab83d6807b275413f839b072229dcaa1803d120e2c4c53386cb18e1241e62089da807b0e441cd89db120e275433c8b11007a16148644a7793b613c453b95170c5e0e441cd818324d22c5457f922b11162074a868b1a94ef439c4ed4a678c5e19542bc90af111a20444098f392afe126a4b3d54317751cc6aa18b52891719e42458a77163a2cdc5a9904f0caa15e426187311136227440987650936276c05b81830b3e07c42c096468cf3275431d8a6714ee2cac2b584550166178433c896694ef0e4453f46798cf2184a245c48b14cf24641c8890689172754384863b2d32122caf8858513b5259e78e848b8306276a01ec5e1091610ec8a3803c923f15dc416889b2b16151a47fc8910bf921e61e383c51b1e406c70b4859a26e3e4c9b3483d8556208e15d801c8ffb1bbcab08f248a571b241cc9108837306d40dc80e903f50b7e2c582df1fa645ac29582d121c11e86416889b10f11d2e382863722ad158628d85608d9f04348904689820a146c97b40198032331a306c2e106d5133684e801c8033006465784cd035a3362266c019195e23fc63187a1198a014c6698051196e013c653806d194a183465884cd0d1216bc7a48cdd0b8254c42eb89130736259a344cca5009e329c17092d90f2620f40288cb70c1a32c43d08cc505e2052400c8caf00a6334c037805722be16bc66e82450b821094a4385e5003a198c858460d851240ba266ccd1009e329c0a480f7003232bc0298cd300e205f427e916319ad05f6266811e8033014c6698051196e013c653802300de052c3678019196208a413f874b18c6581ca708ca50ffa33441ee860d048a05f466e84670d123352306c05319a6334420f804f194e01b4038860d09fa150466b47fd80a6334c0288cb700ae16bc66e8245084a3c8423293368e971b3c00c8cb100de008c114829509c30f3c00e40198d9e013c653814b00a6334c0288cb700da01bc01c823f003233443a594e1194a40bc270827f0f2619bc9088cd48e97014465b86cf009e329c6318289205e1d2a00cc051196e08fc01c804f194e052c0298cd300ae107c00c8c632c0e0a243b5902f0ef2329466c92e5034a32a200cc019194a1b3ca70401980a232dc11f8039009e329c0a5805319a601b4035806f00e240bc270827f0f26006490887fd19a91b3e0288cb7009e329c036806b00de01c44118ca50d9e581c06d95c5003a2164658902f04fe1ff400c4859803e37743fec47d19b11b3e170804f194e208c65292d90f261ff401b814b0f4233140298cd300a232dcb428cdd10b232c42d78cd10d9e0fd242cc2e1009e329c4118ca525b21e4c3d98051261232da411c2e1009e329c0a587a1198a014c6698051196e009403882f7196221644118c630512552453b87b1083e1dec668900101552166b038823835e33623cad2d90f2a21623d0c051009e329ca6b88230f423cec65247a18f4223fe0d58cd88f431e84657486987960072411c823194a0b94663482385c253823d0c3cd198d1d2ea708ca48d1308f4120801d01e61a2415f46e384860c4485b46cf89fa3e0c66b44e185d24b621c9c2f725750cb61cc839b130d0c7e1ee803b0096092c034880d0fd62fd4261934883a30124862412fa08a06c2049c38d001500760498cf5003a35dc8f7874b1a4621b40c5879b1c7e06843bc878f0f4e06b46a18e1b19060224a4796c50016382471283932936531465e4093803a4f2c6bb401d89c238cc2cb8e3f1c820c7c0498e3b1f06390c3678d23025e350c0d28cf503a2320c06a8035003a0cb4288886d1c561e7cab88f091b3113860498e3b03e24bc4af241d19c7e3f74097c173012638ec00e832d025e0c7c0b786cf1a4603f42a08f9325ba11047148e2b104604c471983dd23721e7c2478809269104be0498e3b003a30dc64186e302d21034691812f1c1215040498e3b083a11042228e332a8a390a097cc37003a024c71d86e3081a348c07e8c83065a1e8470d8081083a110422281d11c66390c09784e1049609141848dc72482377a3d0c093219e38ea371c173171d1b3e0498e3b02c6150428a844124411abe0b18f92892b007406a80cf19064ba465e447b83a24b4a206c169229204147c38f7b0a1e4d5a0e8c1d10f35024e23d849503e21664719840d012606c2206c47b1a86125467a80f9081a14dc714891f085214fa23dce6d063e12540f881bb0b3238cc8108553092a33d429b847b1a461dd448f84770965125624a86cf1a85125671f81f1035e1abcaf28c831b32007424a82f71a46428c07e92e52d021dea357c1af1906366400e832d03e257940b384951a4603f4357836d00161ea43d5879d0efa04bc97283092a62428a357ce1b003a3d244ed440d863e10346a186af1b3110362068cf50d9f069471f46af881a33d400e84951a4603f42068cf51c3638fc9cd81af0f36320c0e8c7790f4e074224ac1050211103629d9021003a30dc18f8d990eea348c47f88fa863f07c4af241d181aa4812048d2252391007618f8cbd03a2) (ReplayFast.packedGroup 6 0x1ae49f040b58d562d4c3a7857300da0144027806f074602d417a836b11da0b54b4848ed80e20094476895b12221b643978899103a407482d85db220a2af2476c8ed0db21cbc44c881d148a3c0a476c32f12510bd61d186370ae601b4011802500de01c4a178473059e0ffc2b682f506d25ab47b881a5275645342ed88ed2d76240217ac6d5074601ac0298fe30b22466431084e928ba05cc17a895b21e6254217ac8bd00da01ac03780712b5e231a05ac6ab16a61d3c5c78637285e009405a941300a200840278feb05ea5a441db40b5a85e01ac00f80250776073c0ed81b1282a02d25c7cb5300da01c42a0874f00a60144027806f06d60edcb4886ef27c12dcea6686d917312d9600f80252af21ff25a9c06d00d601bc03887552ba246940128071157b0ffc85a4a7b94f62af25a8c85b0cd52d162c588c6897318ac029804d1022213c235866b01460a9c25c4abd8d561d542c688c2953f16344624a7b92de29ec4b28657217d29ee3a789710dbe29ec4a588af12ae138c795895e94f71d3c4b886510dbe014c02690052a1624ec22d895f188a255a527c70f128529161aa834d1205285e36286c712b1243e036806b00de01c47e688c690ef014c02785370a591aae029804f0d3b01b403885410a59191e7e985908c7f014c028865726f917d684787148b7b18bc50b922a896b193c7c644af889e1a74354857521590ee62ba9060861f06dca7781ba85bf1b64938890e841b0834355816316c908368b5921909ea1ac48b58fd30dd6197ca2a8235041a12d48a8952d0c2e3f6c10185bc841b522c35d86b10ebe114431f8abc83af0aec9ed801c8133006c0598be30b1e006c752934b03ae072c80287070cc21144323863b2d321b9c79b88df0361006e54a858f0cc21c1c00d845125260b7c75284d10c724b3453d80c121521d3c7478099095e08341dc85f513aa21443f681cb168a0c3a428c34d06922a2a3f6ce4f1c92165c6bc43b980360b7c2c78ea501821c1c330929314f618e48548e8f095e40d49fb934b1ff60ee22fad3c305fd006e3f685f500362a54854874f15e6310408d88510fda42a43a78c4100362bcc08d866121f22e8a428d22314d11fb654a8e8f10ee1fb48df8391153d1fb654a8877074a17d45228a4f202e3d0444887ed07a60d344288a28949f41b45a84a4590ee17d454a8a2b24462be243bc877148a2a5474785f526960e8c55286c5069a224c1ce8b73215d224e1e988931dfd29167478ab090ef3a3c55945f5949e17d443b8e8f152a2d4c5268a451dfe2dce445881d2a1a291a5a9ca4f152a2d465a88a28949f17d443b8e8f152a293c83690171122466a527ca9515621b741a6947b111620747818aa88beb17d474789172d162be243bc5f51d1e46fc7478877073a0e445278a4490ef17d443b4a4f952a1b741e5839d072244d4445881d1e06291a43bca951d1e21dc5278a9f830e3b4243bc38f15651fc635a81cb03ae06c213ec025005600bc018827d0e9517d616f83438e9e42a216fc01b122e3a3c6c48af284171b94105401b952a19848548c4121f2006c54f95d68037198c57f87f10b1e1984383801b0d6a0b7c38b933f0686585a16fc4190cc64d549e9401b8b1e198c57f90a9161a4d2c3f888770e361c6400d81f90396071c5a98b72803742a43318aff10ee1c6416f94a50e36163c586866126961fc438385f526664c6c00d85ab03ae06c4b0f90b48beb198c2fa8b73a6c210649ea45f589e613d409c852103a61c5c0d8885f02550b7e3318aff10ee42a438c871b0cc243e43f8858f0e0e1afc16f85f527aa1cf22fad3332636006c2fa4b53a26e2f3a43bc66305764d2c3f8858f10ee2d4c0fb81f90396071c9e68b73263617249b04b738cc63ee49ea84b696a7198c71a913726664c6c84881b702d2075cb3c487795fe245c7e9916b10ee4294a0b8b80953f198c08d8a23283e2aa23f8c6e7152a2a7c330866315fe163c7f0931907462d4ca0f87f1073250bc53f47f1a83e0d3415583d30fe22074a868aa896a7163c3308fe1153e2a5450e8b51830e288a5a5d42f15152a7e51486610b1e198c57f8a9f285e2a2c48b83631d1e2a54155834916961ce415d8ab1074a37f25a5ca950692163c98c83a320be2ac254fc7450d5a41ca54ac58f122e2a5457f8a9f15e62d2c854811b16e52a7e2c78a9515fe2d2cb608917153d2d3e1f68640953f2a5c08d8a9e969715b46db4b378b2e35c254dca95234a2bfa54ac6e70b1e00a448b92bd15410656a10911e80531c3457f8e8f122e4d2c1d18a91153e0e4454b91690a76222c44288010f9e20747a0802914fa49141aa906f143647dc34c82110c760fb42ed85b88053245c46e86e72696163c36a802915325274a1a8f1903220654a7882d1234500a636a870d122e2bfc7478a91152e0e448b4888b103a200454f853b0d8a4d2c1d186fd091e13ac54d85010a0a13cc27a83ed023200a435186f30bb652fa014c6c50dfa459c5a88a95143600a4ae492609537245c54f8877294a2a6c161916695ff163c3308afe94ef114453b4a678b1e299a595cbed057d2c7636a93030d812c6e70b8e130b2a35aa323c64704e61892589c38d03152c3602680532c92548cb514aff8eae3fca53bc6470c49241e323862504ee5a3233cd1b5104500f601e8a7709162bfc4ed86790b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x584c6de427184e2007a15fcf03125909c6825942f08e619fcb5140b580a6013c81383a307522d94459407584e206040c186ab0ae605cc04680b500ea24bc3ef896080eb15cc03a89351f6a20a4494893126f22ab431f892080eb0e9c41d882f0b1601d205ac6ab04e2076c05a801f00da4bbc382801f00da01ac029804f00de01c49b0905b09ca137c5b2942f20e615bc1b0868b1c0509c6355857302e60234393805104e222f432388bf2016225c4148fc5118a152c82d844d220a22da138c57302e602340c688b5074e1f7c4628271202e227c8be88c284e3460488888b1295a229a05ac06d00d64d1203ad38100ea2532046c901011a02d400f82bf04e2014402786e7210a0bd439f83452bf10afe03692ee84e301b400f92ef00a6013c2c6852c816b1c1c046801f00da008c03786f304e230ec16780b50cfe1a2c33a868506d25ab489182bf229a09d49d581a329790afe036806b03f6007c0128071263a0ffc2379301036e0e047014271816a1d3c47e80b5003e1a2c383806b00a6013c03882711fda09d426f969b0d3909c6029804f04e215cc34e427184e207c4457804d009e06047cf4271803e130446c839b119a18c43ee40b580d6007c03884e50b122c32046c08d00d6007c03890a909be139405a856f0ad6130403680710a82014c02786e710c64954298857309d222f413889111286252c41b90a684e341847f4883504e102d685480b5003e01ac03884e521b6218c46240b5803e130403580712152510437384e51fee218c2b988bd016a20dc138c8bb214e230a05ac70f1175023604680b500da09c490c8ede84e3256c29d8970816b014c028936f1d9625a2046cf4912ea007c26080b512d202344b6862912b613dc4b8408d811a3d2400f897112c613044ad85710a761344944894e816b014c02880b50bd6175205ac01f00d601440388fd309c9023605a857d016a116c00f806d00d601bc03893b1011a139a05ac01f00da01ac037807109be023679688c6803f10144808271016a0dd4202801f0c9a01ac03782bf11de0074ae382c111ca0234264844d11d212e448f42c19fda238402190a111f909c605a8375080a007c035806f04e20afc472801d0bc2571a138c08d11d25924100c585115d0236160827f016a0dd4202801f0c56013400c806d00a6014403794ff0bc6100c22584c50ae6317c763808d285a176c2e088f30bae2374188836914f5023632686ff10ba216c1b28ef7011a08049dc927b201608cc1d387bb04e10b0605a8375080a007c035806f0582163a00fc84310ce25ac382896d0042007c0118025128e19542bc88c11e56257482d90731272254c7df8bab22ee1b8429b83a316ca2492433c96d00a6008400f8023004a0134421894729fe2304433858112b9219e0218fc712620e741cd818111a64eac48a4843ac92162c460440586ea02d44218867080a2522433c3d70b12163445c4843816a0134029890f29fd1bce37483af1489163eae3801c880b59242c788c086eb0dd4029804d11d2585c457437586ea101447e45e3809a0064029804f0de50dd61ba80b50bc51bce81b8d348dc724041d388e08bc722bc924804d0032014c1fa94ff0b0224044778043075223847f188dc87eb3abc2498ea686eb0dd42b986aa86eb02d42f183f506ea3d244a6437586ea0fd437180b5080a23144b7911d0de6249a371c40512e9100e026801900a601446f884931be50fd61ba840300da01ac0378071118e014c05a804d06ea178c201894f29fe006402781cf03b6438cae283f5092634dc6a9959f0f3e1e1c97f43f580da014c03883f51d8d100ea2080b52a3e34542f1806d00a60144026804f10c6406c45c90e32b8a22f445f88431d8e34dc6f9840303e6230c2d1844f11421b1436d80ff0dc6431c45d4843809a0064036805300e2124c1fac59907e91bce026801900da014c037830906d20d3453d45e386ea59242c4806d00d601bc0388b4486eb02d41ba83a3200a0134029914f0bb6542c22d8f490bc625bc4ab895f223624ea2f1d17d0db2285c44c8897103a3f1437985e30a7624dc7d589508bc724f44b08f3f12b10dd61ba8405816a3d221fac5411d910dd647480b506ea25bc2028a1707e91016028804f068e0d341aa892712320b34b484375816a495c1d18fe7112e1d8c1ba89650d8a0fd41a3834d28f60d5449188d12182244a1fac655009a0064036806b00a648d453d85db0d2a401c451903486eb23e41d18fe7112e1d8c44c881d1136211405a86c5128a0dd432a92350bb6293a1bac0b521760e8c2f186df009a00640278a4f0bb6219c1ba8843092610140ad8d37203a0c4454f8dd10b5e3afc52e87f707ea43741f94a5d8f321edc52e4a9fa612479427f4a4f80d601bc15c8694928b0e8c7f38899103a02d4026801900da014c03789450bb6228c1b58a4f14f739a42498e60949f014c02885db0de24be46514945816a1b1436f804d0032013c37a886706ea210c1a384930a6e34dc1888051009e0bd4b4888dc92232514527894c816b02d438689110ea1291616a907a92531f7c8058829125d2446355890f8b1a22ba05ac6ab14f602d454f8750816b1aac5a980b50e9e01b4038854112221c142b9806f20b62d9417a836922ea3ff44768f7103560694a6c890f1165244617a8385030222ba17ac053009e) (ReplayFast.packedGroup 6 0x15bc81e45638ac65afc2c68f2b15e62b642fc811b1192362239ec58d0dce447ca0a819526aa0fe429a94e50e7923668948bff1cd5158e2b189fb140a17ac2b694ad11b1237608d8f4891b3275c579853b15e626c4469c38d06aa2eca2b1caf313f63d242a1856291a33dfc09548c78cc6231a466c15f2475231e3338822918b0e8c8868a229187198cb5f48a78306229a460c74f21f522fe36a82cf080643ba27cc44d099213e245ec39704d642f245dca3f020629aa45cc6592d5522de8819464916b1d3c431469f858e0e9c1c6869f286d22ce1d69022841b106410648b181ce3bca41ec1630de50d2e72585951c9d0806331883c80eb080436e834b13c201d486a8f028033006458e48af8032241a183c019060d1d2e00c874a914f00646e548a180322ca223cc01908f1227e00c93a091130064aec46bd80321af222fc01908bd064e00c81929103006465548778032467a433c0192b51218600c8de090bf00648d1485d803244b2422c0191111045e00c81169087006474c48378032518241ac01929bd20a600c965e8fbf0064af747dd80325912395c0192a511c5600c95c08e1f0064b0446f7803244fa10cc0190431180e00c86028deb0064ab646f380324062371c019246d1b7e00c93d68d87006447846ab803255a234ec0192711191e00c8ea88c7f006488c45f780322f3a2f5c0191101178e00c94e88baf00649ff45d58032217a2e9c0192541170e00c948c8b770064a3a459b803250ea2c7c01916b5161600c8fce89cb0064a1144d380323f0a262c019255912e600c902c890b00647a3446f80323f02231c0191f01116e00c8f3688af00648a94453803245ea202c0192131100e00c909a87fb00647de43758032411a1b2c01910c10d8600c8f1c862300647ff42f980323f6a17ac01908ad0afe00c8eee84e300647ba4033803200ca041c0190105080636e834b226a222c40e8f03132904d63ba8b6680eb0e6c8c4404d809a01d4088c73f0e6e023600c915a80eb18e432c8707253a1b9c7f08075011a4f046b38ef31d4a43fc9bf929d0dce1b542dd40b5aaae38b2046c01900ea1b9c32c8fe1253a0b3c36a870721364b342dd8019059e1b5484d9123011a4dfc296807b00fe10d40fd906b1b55023600c82cf0daa426c0b488df28ba06940d192ef090901d637386590e9a205c7f0929d22920444084912280e3555c718406f87fa118c733406d80d63acc2cc8eac80d716542e940539d563adc6ce40519a7234642cc8d36809f34240c58d38809b0064167804f24921b9c36a804d22a5013e00c8659059e1b5431c87070d261b9c84d94a522a6189423795731f79013600c87070cb218e41c0862508a6027416791711f9e0064a0493f51ee20bfc0838221006500964e389bf0d8e00944e486610e0e198c2c4853b009a270c2ee86db2b022e4443d897b108a213c32285c30d8610044dd91732a46134c779404da1523ebc08d40258cc61c3490540239aea2cdc6b740218cb2189200fd6350b350066010808d11ba007c0818957011a008400c804d0ade15b446e801f0756040c560917712bd007e0468021003201342b7856d00d6007c03884df11ba01d4393806d00a6013c1d48023125a25442bb854112ae23b49b0915c804702340108019009a15bc2b688dd0752008c4959177125d008e00c801f009a15bcb518637004a01c41ff802100ea01ac011806f00a244ac16793ab2d5a3d6c8a64051811a0064026806d00e21504010856d11ba0ea43938053009e014447685730a590146545873312bd01367808018804301d400c805100da007c91d804d011a09c436f86510982008445e857710ee04d2010c07500320144036801f2476013404682710e0a13042b9900b113a1d94010856f0b3614dc45d88bd116e02d48bb40218032014403a806d003e48ec010820084e301b4010856d040309c409581b4809b007c028804d117d014600c801f00da01ac029807100a250bc2a0926509bd04d679e872a80a301b4037836b25f2014417a9048809b01ac029805100e24df431f804c8033006447e404d8cbe139200cc201011a01d4393806d00de1d441b582bf2ac60e8c1888391003222c417c88c2803323641c8804d00320234029804f072a1fbc44b813500863e444af431184020afcab188af075a238217cc6cd058e1b6487842bf811a0afc1d488dc857f01bc036820106d60234393875100a6014415f8a8b12061b643628851220e47446f28e610dea24542ed85c10baa244a15fc08d009a1c9c3a8801900de01b4100836b00ea013c366839b0e2622144488ef70ece23e409ac35522fa3514694813507a90806100808d05f20b34028804f12de55ecb488961068e1a5c4ac4201811a0be410082bf0db224cc021957b12bd0afe100808d057e010ca9042bf85f20b341b092f900a2013c1a083470622080415f808d06ca230ca54895e86cb0e4460d83d50d8a3ea48e885f70dee16548aa42bf811a24cc36291d1057d0d8637782f88623023439382010dc50be646e808d04021c9c1db94c300da0144027806f0ea20da4b00420180ea51743118361228201bc03594eb011a1c9c00f80710402137c791856b1fc60be4188420180a60134100933e86c323f403a914107460b3c866808d119a23bc1ce86311f121c52188c06d00de1d441b495e48583)) (q (ReplayFast.packedGroup 6 0x2cc3779333226e191438286911c0e066c1dd88d713d6105c3ad419b8bd60b7478282d905f213ba0b8c6ef0e0a06ec0d8856d0e32027487484052331011619781950ac619143828f490e9e1a143438045225248640b181690dde05bc0dc817117be3c040cd81b0837309cc16b9451053905c605680b30dde4ccc382840502e200bc0dc86b3230e0b649aa83e50532561a16cc5350b2218843a541b98e0a1b44360417193d600cc16e83ba808b158c7a4832f0f42011208ac4f3080a02b437140459e02158c0ca832f1e921d3c3428687008a04540b8837b03371a1c3a786450e0a15b438c81a721d252f414d86ed0776097c7b7833a82e33c143778171087214c435f945882e33c042b68f050c8a1c140cd85912d3205c4377968707761164b3a41719e0206bc0578f01108606b40b8419b8dde2cfc296852f220a444c1f384f508f252f40d782d8822b1a1c342874f17fe4b5496b86ab037204540da81b10ade1c640cd82d9a7061bbc16c85f326fd066e355859105b2066c149967f0c41066e32283f90539045608a94bd034e3c0208ac6450e0a02740dc82752822066c08a86d10ff90116a05804503731b448c340459f0e158c7a486870d0a1d3c19781950c8a09fc382837b0fbe133c8fd955102be07ec0dc80cb015e15bca5e86fb2d0e4e0c7b783cb0976011447a8cc32afe321a1e5c5910a4a542a022c4bb11ea325c022953d193610b41e58d471bd2323482a8e16879710b430183cb1c4e33cc27e8dbe8c07324c63d8c6509fa21f2267c1950e0a19147a48f8706f61f7c2b1832f036202bc26745f38c8a54b495986412b0e56943a544cf8276210a037c06f1afe35f42c98d8289332d5470085991ad10dee2b186870d0a1d3c19781950e0a0b547828bdf2d5e067c6d891bb0796399473585991b010cbe8d28499032a0cbc39383bd0ac6191438284cf0bd609d41bd8f9b1e0a1af495b90150d6606240d38bdf05460adc3438677056a1a04a009366899f0654197872725f60ef4267847f06c626cc72c44cf832a0cbc39384cf256a27f2267c56d032a0cbc39392fb13ee0cbc0ca9177139912660ca832f0e4e0ef4a81900f06c64bec4d98e5a865f06542b1832f294e17ac4e5432f832a158c9c591a50dfe28544e58f4f08024f6450086a7065d100616e827528360fe610f874a86f709d4a3b41958ac63cac20084cf116a191436891a51e023d2430186ff032a19cc1bd832f96fe0cbc6024195a23e50542cd88a3044e06549aa83f90d721a1c2f9829b290a02bc87f80410a610dee24c837a8dff1b44a3390a528d10dee1708b1f09d61c0437f832f08ea2e142d1837a8dff0b841b18b8917720edc9d1449985c24f640c09207093246cca348afb0d4f0cbc29d847516d220e45b84603916a2b7a267c8b515be180c46487050c8a22d47f184cf0dfe22cc9c186d1236e1c04050853b09d623141aa903b0fc2234c470838d058e1a9c57886db06f5238629d84eb0e022ab42d186db06f63bf437782c310ea1b0440d8405169e1402469c53b06aa40ec41584eb0e020e8ca938f3f13da168c36d837b1dfa0b0c43a881b0dde050c2808b4f2549231645a8a8f11674a343d0c2cd0b351cce1ae82231f291bfe45a8ae88d372d2459c8b2d17562d0a301c8b515be22d42678ae90a761bbc7f188b50c061a6c5d58ac48d3713ac38086450e0a2e8436894d528322fa459c85a30db60b1c1bd46038d8e14eca17856f0166180c5d088d31671180e94493dd20b9133e45a8afa88033cac2b18401099e0e9c37f88c90d361ccc37788c90c060e9c200853b03da1b1c8be860111320d1c40085ed150245dc543473391920e9c1b68401116a1ccc7b588c48e670e9c34d46ff8ac63cac2678603074e100445a87a111661bfc545838d235e2b94a14873316d922ce1d3836d03da3dac45988c597ca45dc54948b3a85e29f23d0c5631e56133c30183a708021bbc3d0853b03da1b1c8be86011132225c1a388011f8a17b49c2942915051e861d386ff15160e348d78ae528522b3a37fd42f0d372b048bb8ae48cab19548bb94291641195659893c5164917b638293570bda3812301c5770af22b242bb836d08021c14464860317ca07b42bb86ef28322a1a301c57715c9133e7958563099e15dc2bc86451556126456444cf8ac63cac2678aab0802408c45993ad07462c1c57286018db245f48d68f02899f158c79584010c8a13ac2679023245e22cc9d68499074645dc580857b16061a5a267c5631e56100455884eb0dfe1b6429d86c70af61a5c87b96bd003e56b41a38355103221cc1e382c32a5e14148bb8119099e3dc4482440195aa180c56d8401157248bc554440188024eb455444018db215dc45a864504fe1954409869b080213a435f86010d922c544598f9a8d3715dc35482c320ce20bc41d88c5155119563d08ac709322aa2200c577116a19145548a8511663e6c24c83550d922a5c35c8ac722761954200853721ca2f0a301cad50aee0e9c41d882f0c062ae4a7e8fb709d21a6c35088971e2a2b6c1d388b50c8a2384542838d28c60d5434f82690c0e48c477c48e19ed61c1454b88158dde4d5a301c8b5285e441446486b115b62a141d38ad50aee45f444b8f151ed620ec40a88e728c614dc5638a970c0e100446d4499830209d43014401880212648d28ab89193) (q (ReplayFast.packedGroup 6 0x14c035806f0cba3d941d083630bf20c1c13a82dd0bd601143318705015e15cc8cb8173031206840d38bdf05460a9c2e881712266500485a85db033620b405081948337198c42789df0cd906565de8ce482e319747b286e506fe4294b4740af8c8a014c035806f0cba1b941d082dd0bd6011433187050e9a02bc5ef8fbb015a069c852920727c502be32e86e5060e09d416e8b2b14c202bc077812b054606c48528fd306fd01be0378f0082831d7c6d5406f80a601ac1d083630bf20c1c13a80450cc61c140a0910d071206840d38bdf242a29846b1854100de198c9678f488283014c16e86b30d7e0b6c0a081890066014c38281a717be0684322871f00d60114331830707420d8c2fc921514c2358c898854107c23d9439d806e8283191403580450cc6014c18393d5074217e48cb85a080df26cc03740a18a92152c2268ab880a7011433180a100a63c042b68ad51e92046c57240538142014c02286630fe62bba08ac24b2add03263f492ed096902860508053008a198c0648aef0ade2b12064c543008a198c8d28ab91582046c59390a9156d028602980a1156a011405085430cc63d24554811b1561028602284c908ca198c322827f0e0a01ac0648adb150a0e341aa89950b1a1b9c08a8ac7122e02841b18e4f1c921d7c9778e4b1c9a116c2ca82731af212840d695c2822b123c2ba968281930114064899d022a2b3c32787e909f220b208acf490da22a2c1c68045099211943318645152a245c0508851074a0d8c7228e490e721d7c977845b006209cc320821f263a0a8a064c5430cc6237204ac64d089a13e448f405380a60112035c8c30089014e39388c2808b158c0ca832f008a014c32d86590cee1c8ca81856d11ea1644035946f03363f92035c65b0cb219dc391856d0b2245bc15a86b10d5a196c32b806b0a5e14d411c84370835014e32d86570cb2184c99a919300a61bbc0359113230e069c2c88f0507760d1419d86bf297101ae37786590d621accb48834529720eec2f5969280a7184c05680af0c3e3fbc99a865b0cb21914382813b03f6014c2b681a711ea1644782809500d644042028814812b196c32c867516465a5cb38916e80d70eec035913704ba1262035c13b06d632d2029c613015e04ec0fd8657266a464c32d865908fe444c35995f50dde0cf41dd85eb11ea164465a40459e02158c0ca832f008a01ac02981410c8a1c1404a80c92202045440a40c9a9ce1c6409d92ef28da15b446681410c8a1c147c38171015a59f420291f91b2e4fcc0dc829304ce03220dcc7050c4a1d2c84688da82e31914a5e827302e1032614d829d241a02bc056827308f2020c202945a812b06540358563065e0114029868b1e91014e09d81410c8a1c1400386910d1a0ad406487dd00a6149428f8f010ada1c642c893df10c1014e09d901b0e0a19140648141176a025423f8dab1f0e51bc18780b3037217ac1dd821919ca165c6c08053077e363210cc3bb0432549cb1d8dad098627d210ccead1d6e367a0dcc47f1b560c3c05994b3273e0e8c47a950f1b5614dc0dc8ce31ce233f20dcc8f515161a6c8be88971f8a19544d54095976a050437786450e0a15bc2b6871911ea06e496086c10a1e13cc22384790c4a228c04a809f296d06e616683211f0e381438c856d0ade1c140dc8a8b04320a6403783cd1b750a6629b85190a1e12dc8cc83310d3658ec66689a8843304ec6ae8e4f0a1e21e41988e828373381438c813b0e0a06e46ae8cfd0a1e3e4c9ef936683731c6409d8705043206e4037421982760b94171959319de143c9ef88588337057c80d406da38a48ea035cf49008a0cbc0ca85630e0a1d3c14c806b010201e415a8b4d09be01b41dd8bdf056a0b7410c93a880db3e9c129965280d7158c0ca832f008a066c16c806b00da1d3c88981af035a461c056829903360c24322870505f20bec37783cb0d225a847d342fb83361bbcb3e907085f3164447a8db31a2e33ac17d852d26aa3692036c0af05321d3c32286ad0d661b5438c83e500da0d1419f8f8b05f24c140da8b3f07ce157478d829118f90f9eaf694cb0b210f962f5939f07ca5aaa035c19b0e9e01ac2f5939f1e0a5aac0d3911307cb2cfc81384ad2ac901ae3a7806d00d60deeb1d89a080db1d3c1dd406b83e202b4057829903361d3c322870506f601b42b988f500d61bbc838852d04e61274312437ba30e15b4a5686ad0d663ac47c58f1b238901b60f880ad03361d3c322870500da3acc69885910dde123c1e586911d6203240d38ccb25fa3532036c1f1015a066c3a783090c8a1c140ac85990dde01b42c8848f07961a440648eb1034e0dec0678cc88797128cb4d853104e610121bdcd2f1a963c9c664406d80da3a0c34583cf1c450b6619786ef0ac60654022874f065e0b6417c8f010e3215b414c86450e0a16dc0d890e92d5645b41f48401013d0d065058ad50c02281a17cd19d2cc62d3216cc74f0532191416c83bb06764e0c7b78f6885b31d3c78087190c8a0b5478296ab1e1e1bbc16bc2d522da0d0410183fc85331d3ca17856f0166441418386ad0d660eec19f8bff00124c140dd419b833606e62a0843d2169066e377816f03360b5c1a082031f4d066e0b4816f00fe44a499991370e9e19140b880b30336137c8b581b905ba0be4b5541b98776235a0cdc0ad080a) (ReplayFast.packedGroup 6 0xce41998c130b4e16942d188150d823e1c2d68c1d18520b9c10b87ad1006102c62683c71eb203bc61242dd982a4ba460c42db80c63144211804b029a0ca461c80550b4e0b6c62585af1f2a30a47c38039183a1dac17395e885b7018c6288423009601542d285a3007658b20a6c329187205341268c2d00c6314428f813b18aa12142c98c4e8543313c07785991849018e03182a118560ca461c850f02990a860318c13048608fc1228c391852315c377850f064223aa031c3090b4e168c0318c2b04621f0440685a50a2a050c28c8c55189a04dc2078c4f091e125c8558c1880c70a846128335188e0ca461c8063183a00dc02a85a50b46050c28c8c4d00960b6c625841f0816200c3b080cb103d0b6e21e82b505b30f1461642b584aa0dd2151c519189a012c02a813d084a4d62150c335188e0ca41e38c38853b037406d8c4f185a0954379414d9826090c12882491856315c6148333067223aa09ec5a50b4614646268425081502461208245185a1b7c62b40639826050c206405580aa30940a58c1f02a230740ab8c3902b23144609868880ab018c02a8065183e05240ce8c1c80cb06f4367405580c6017403285a51842015461c815b02a605346288c1d183e14548a48c55038a146460c8c4d00b3125c0484055984204f460e8149183e055462880f900c6017402c80551826169c2d2829d0daa15840e481c518aa3064045875d002e1e0c3d58f5c853b0d8c031c06318a205540a3406380c6307c0a4814685370224149c1a9182904360ce8c2080c70c2402e80630b4e168c08681bd038a308460c808b052630ac11882998f1202e2149c3291872054c0a3cc1d027b06ac629410d8612016402a80630b4e16942d1813d1832051c07a810d020a308460e808b02a61d7461c87b9065208c461541478612019403181471826169c2d285a30a323dec2878c4d26ae102c40587bf04620a6209ec06500c6051c60985a50b46038c09e85191ef6143c62693570816202c3df8293053330ac1948c391f0e054c60e42938b4e168c11883090186009c8284281a58639ea13bc44b0c9e18ac4088813109e1844235849b050212d2133c35303e60f5211cc64b24bd064e3c9800f2acd063e0c78192833712d40cd885a844f259c398421f8ee621cc781420b8e023e720cdc701089e214a09ad5590ed50286050818115aa066c09a86d5059e4eac8a08389074609a42e1942f15721134511885515ad066e05081350336082c61d8bf8841704d436a926b15bd028609a86d5041649ac50081350daa2b54050882f10760e8c7be85bb284d028656a8135041615dc36a926b0e0a50bc55c80a129fa05cc274881522b9082e0cd89fa826b04d47f18994826b082c56a8a85008a2b7c5118a9715b615dca139379058a22643e787d9026a14aa105c19b008a2b643a794c9135a0ec45828363135615a44c0419b808a230c105819b0c7a1194373858e8417199c33182bb1186231c368910515721324105925906c62c146ff84dd00362652105c63d0da20aec39f873b256e4f24af993ef21fa0f7c941820b06c62c149e78dff00f256aa10cc3a321e506e63aa81d6833750bc55c4195a85e2b020b8c74f023502be2648c2280df046c56a40538d8a49e487a402980a62ad40148ab3156201bc50e80af155e08040b886d302362aa20b8cab12d3e00a45598053156a01bc50e80af155e29fc558839906aa1b24155862d0dce2e44556865d1eae176c34c887b10fe213c3b3872107a650f455340af80a62ad4373802915664af42c6898e80a72ac4b4f8ab100522acc02980af154e05c40ca86370db2522c556900b1132207477e847314fd06560578aa702e23c6c2bb8aaa82e302bc553805302e21944a458aac82e300a45598ab10db215bc2b68aa9154a311455540af95621b640578aab09c62aa2057caa91562562444c881d0db23c0ca868355152255ec53f405380a62abc558969f1e3d014e5588aaf015e16fc2ee8aa90d8e14ec5b982df0ae615dc1d194c31556263c029957b20fa52a2057caa715622abc556943f1f5e176c555857716e62aa2014cab100522abc3148aa9245647344458885103a3bdc0578ab50db25624a22902a815f2ac40148aaf15524734556870d2862263a014c0af00522aaa057c0af156a06540b88aa8832b2ac489a925d154905c632c8ab111162074a868a9124a2263a014cab102e2222c40e8195154a5a7c0578ab515621b144138aa722b200a44c74195815e2ad40b888851fd2222c40e8aa915621fa4a868aa71536263a0b8cab10d8a44d487a8aa5143a2aa426295a714fd02be55886d9015e2aac6608aa8815f2ac436c80af1132225c40e876315522ac4362870d205645a487a85db143a228c24540af89e22ac4ac48aa71fe2263a056c4c909ed014e0a18df5226e235a022c0530c8a0114331953900df1914022866300a601bc05686d51146089c9df8263053502b602982270c8a014c23981af060a0b3417e80450cc601bc86588a280df014ca1786e50cba01bc029864508e650bc02286630e0a02bc88080ad044e08dc14d8257290502b602280530e0a1b949ab942f0c8a198c0579101015a0a8413b8404815b014ca1787050dca4d5c32280450cc602bc88080ad080902be3728a6128324fd49c7406f8bb24d5488f406b86463e52029cf010c8a)))) (q (q (ReplayFast.packedGroup 6 0x19461080f90002312c01d85a70b4a1f0c16e8c510a3231340258c530eba02240d68c14807304cc60e8039184a000462585a50b4604e409b8c550b2e16546278c5118b21464626804b083e547440288030f860fcc23288a5243230b462b824f12e504de0998c1d0072000462580550a2a07542928c511842313427e80f902f904ce01c8c250002312c2d1813318aa14540ef81d50a4a314460c8c21189a10a4067808b2a3a1fd48f5413382ba04146128001189600ec02a8c130b46165c2ca8c4f18a2314c22085190a36143c626932d1f0e48640d7804b083e547461c8de3182a200c09e8dc501aa1d8201ccc2500c6452460e80011896168c01c8c51085216540a68c550fee200c292951d189900e609993bd189d00060008c4f00723094099c5990b2e314428a8c54807304ec61080630072452460e8137185a057c890822f18ae07740998c390f6616bc3c98216845f00e40319149183a00dc09b8c2d0002313c06f85a50b46093c21786650546179462888470b26200c62a840b0a4a3132099cc1d03ba30e412681330541085e9898c2883bb0d9c2d785088277018c01c8001189e0194986813b184900e609b8c2d007231540e481e1045e309201cc001189e00e42c98c50807300e40ee8c248413165c62a41dd8002313c09b8c2d0b2e0ab201cc001189e018c2d285a300ca07146108c192b461464626400180021abc6284001887604dc6168233184a085c01c8001041205840ee420980c64524041905301da06c201cc037006a307460a815d01da020a000c00118ae10c409b8c2d049e08cc61282b504a900061198c25026e30b40318c1304c600046158209189a00e415a824705410ad602580db00aa16942d1962c855b31540f0822e807300e4150c5af185108261ef84a50b520822000c2410001098e1198c250846095662685250b2a3152104d3650b9a08248468624842f04dc6168233184a085c12a8c5704ca077212ac23d08620004615825703bb0f4461c400181b601540008c1903ba08be1e48c46800301242d385a3045e1edc3dd87610f0a000405c4217847a01f403c8233184a10ec09b8c2d00c6169c2d29053028a4524610802701ea043c60e8217006e30e437a8f5f18ae30ac2188049018625cc60c823f81161d62119c43b026e30b403180550b4e16940af904300ca03c411e8c21046644848a4802701ea043c60e8037042e30e437a8f5f18ae30ac218804901863064068808b1e85085e60e823d0b46085c62b825f255630a461582e71811085e60e8027182616942d18431042e211c42488030f5e102c0998c4d185216cca39423380c60194610823d02be04dc61685a70b46071460c80d125fe1e143dd8807045e30ac12b8e571872085c62b4137826e314c62c84771ae504f60798163107a12146af813c8463098416d41378462309462781370277166462841378462309409d8c39189e058c21e823318ae098c72a8463183203ac60a85a50a2a146462a8c4d264e1e2c09b423382c6037412882331852096c04180eb182a00d4151423384a200e41514231827630e41188c51087a1b7c1ba82b5027b315c68e825b185630a401c85a3027a0a8c02f880a846303bc0af813b1872313c02a842d0462357c0418c2b047a098c12d804918ae30a410b803910661fe403488e301a6305490d8c18846310b42d285a3087e10cc62b8c4d042e5884423413b80c605849fa406380c6314409d8c2b05b205841198c4b046208f4122824118ae30b42318485054108c611f8c1d006e08cc62582d902c204ec615804900c6314418480550b4e16942d182310f821edc3df880d04aa09741568c2d05b6313c21691170eda305406580dd01a6573c6128c19189a07148dc848f08110b6e21d80f300810ab616c825504ba0c242d385a3027630ac11887b7047e307401b823318960c94623804900c6314402a9375189e10ec82183c91849095618485a70b4604ec61582310f721ebc1198c4b05b205840318c5118524d8c13f8255085a10c46278c57090a0994616866f050a305212ac3090b4e168c09d8c2b04621ee43d78c2926c60b64190823f060a1f0441987bf183a00dc1198c4b02c2012402a876d01961bd462b85e5055a51bc616423f85b204ec61583090b4e168c0828f871fd60b84614823f23cd08ce16c813b185608cc60e810504aa08fc7f58c288467018c6288429027630ac18485a70b4605343ff87bf04650b6609d8c2b00c6314418485a70b4630e412182310f721f0c16c8c1d05b6312c16ec42902990b6e61c813b1856090c18485a70b4608c43dc87af05b230740998c2900c631443e08833042e16bc62b41338b4e04ca16cc06318a230e418485a70b4604ec615824304621f04419821718ae09546258f870b5e3e5212ac3090b4e168c09d8c2b04621edc024806318a2015401d84290ec2314c0d581af184a035460a42178b461bc412884310bcd04ee19a8c47065230e4199806318a20c2402a85a30276315c37882510862179c42488330ff21f0c3ed835b078e0f141708c25185a3e1c0af80ef04aa307404182e71852225414a8c15029a312c219843b189a313c02588e2829b16949b8413b866a311c1948c3905b2050c09d8485189e05342908c4d05b6034c06c82dc829b018c628813b090a313c216814d04b20cd462383291872) (ReplayFast.packedGroup 6 0x4961e2801c81c3219c1b28ea3003a093cb07408f811e031e0d68e9e811f049435a80e1011e031c2548ea11b2604ccb1381378b2a3a6a099c01d1b2612a475084ab29ce165474d95a12125049635a8c5b0249048662d80dd01b6033c74a8e1b198e048435a812585220a5c25092de8243037474a847d1d3d043617a945e8217394c12885af1d4503d621d83fe81df33fc074c1ab1d3d02469a18cc680cf068474f402f8b5a0fb412d8c5b0dbe019c67f93f1005e394c0b58091244e34b433e836a81230cac2e540678b5a096c62d810b0b9d00be36f8e9b02b60d1c21480f5004e00bc1f68cff0e2a4fc495d829500ce3a54048846508b9024646783f680cf323c95d827f1b7d0186aba91f280bf0f7420f83f080ab198c3af403984b60dd200bc24f01b63db2000c001183e017c60e80f700c231449cd879b0072312c00b85a300aa123cad88c4d01224c5460a40558b4a169c0008c1f00be307407b8055008e1d7401c8c4b002e10ec9a98c15010e314c60c847725a1018602f801701d2019c0778c1900c200e4625960d2c9d03a603380391896005c420847718a5019e0748c4d0002307c02f8c1d0b4a168c2478067081d03be2d285a70002307c02f8c1d01ee01540238061182a021c1b840e98072312c00b92db18a502a66d092a68123000460f805f183a03dc02a8017008e123c2538c19019a021c048406180be30740008c1f00c2019e40687a310d9018601c8c4b002e4c54626931d0056018462b84250b4a168c2048063891e4d4a030c0170072312c6b0827f01da017c60e8001183e16bc61480610f661e4c96c82e7187205bc361406180be30742d39363245230ac7b18c3880bf017c0b492ef002d017e00b80391896000460f8c5118a64b6c626842300be06ac4068c250f46567c0314017802e015601b803500aa307200bcc4f01523094104801718a6069460e806118a2313c0008c1f0a22019a00bcc21002e022460a8001183e313c01c8c4b18a612040d79355183a019e0338c4c802f02a46128001183e03f402385a70b4a1d7400b879b0f560c540548c250002307c07e8c4f0c121a94305859702f205ec7cc87e70a8d02a601c8c4b00c2587462840678b4a168cb15406180ce30946278061183a000460f80a901fa0432054cc4f00ce30940308c1d0152067414d8c208153000460f80470b4e16949cd879b0eba00d414940918b4e169485c40618b2631540008c1f01ee00dc21680470b4e16942d1886d00c21e6c626875d18a606b460a8087011230648f68c2080cf1664627405f8b4a168c20540398b4a00e40338c5108520b741f98c1d00be019c628803918a60b7460e8001183e168c0d28c2101fa02a40488c4c81534e6c25e96248123024401c806718a20b7460e85a508520fcc2328c530002307c0d28c2101fa00ec02385a715da5a5c60c8c1501161d743c19552812300e40338c5105ba30742d2842907e6119462981ab184a000460f81a5184203f42d1848f2b62313457692fd1831019e0488c4f0882019c8b18c2480cf0244627844100ce433c61c40678122313c01c85a500ce11941f9842b18ae0f444228c2c80cf024462783d100ce30b2048c0390b4a109c1f98091183a314c2338c15035a30940008c1f0b4a168c0308c4d0b2e144462a4091807216940b4961f18ae10ac1f992ef00bd019e4528c5880c70694610405f989e119c02acc15035e314a01cc7ff0fee1fac3df87810f2e00e420e80670852109c2158c51189e315c02a8c1d00be039c0768c192aa6305202ac79900a9017e0008c1f0b4e168c0b486ab2aba30e4a838c2a80ab000460f92f325b20c241708349272e30e201cc039184a1fdc3cc8001183e018c62880e9183a05a402a80db01ba0a740488c2d189e30ac6108877088630e202ac0e9183a00ec3f5806318a2000460f804700aa01a411e805f185a09341238c3918520bdc7c7405f8002307c02380550fd600ec034823d00c631440748c1d02d200e461287f70f32200c3e185a50b461bcc627805f18320394aca9201088a313462b81250812553c1258c55091e30ac61490b3214a3084184831480bf018c62880e9183a05a43fd877b0fee200c01d80a9189a017c0759583182902a62d285a3015103a63fb8799000221b460f40a989261022031c039184a1fac3cb8001183e018c60e80f709fa4e62048c0d503463052031c7f7007230940318c21034a314a031c7990002567c60f40398fee00ec090803918a213f40318c1c80731ffc3df81330ff61dec3f587f70076000460f804700aa169c2d2961b189e00e406580ef01c603a40348c2d18323054048824d048e02a40438c2b187230a413f8759072603dc60e4039ac36313c0b687ff0f7e04cc3fb88030076017c626812518aa00e440f405f8fd61ffc0008c1f008e01542d18437240208f403480d301be30646168e551abe12e412d8c57185630e402f8c288267000460f85a30852109c215841f18a2313c62b8c4d02da03c49558867267a30ac61c8f67185104863f587970002307c0998121183904ce3fb803b00c7000460f80470b4e16940d4819d182a308404480fd0eb100e60008c1f008e169c2d281c3039a308460c80fd047d000601c814700c600e40328c2101f2000462580550b4604cc4029625189a146462884fd119e0b72099c0630072)) (q (ReplayFast.packedGroup 6 0xdc02380890ee2030c1ed853c8057038c0328e9b002a34b402b8cff018a46e40158085191e041404880c300c708f4031816b0105030e01b936b264502460719284811f039c254806500ae33fc00a8d2d1d3e1dd49f884772d2901a6032805719fe005469684b100d2425c073843509be3a7c23b93f10ee901a625881cd2329018603280151a5a015c67f81491d164fc4233806080cf005469680570eea33fa032c065002a34b402b8cff00ce01fc0408437088a3a3474f886d1d463a5400a8d2d00ae33fc0a480370f361e7c3c780692552394c30692d880d3037406c810b1b25019e8b180668023108400840679b26015c67f80651d2a005469680f7029200dc098818b0f3e0b842cb8ea10a223a3490883512925019600a8d2d00ae11040328d4900ce01a40f881b11a4e11f4247808f25fa331a034c44122c6364a033c06500ae586c0da406580ce364c032809100d2323a048c465002a34b402b8cff01ee0524098879f10121e6c3bc80d50226029c66380851d3e11dc745932f091e129c1938e8c80cb0054696805719fe03dc0a481310f3e20243c38f49088201940348c8f2aa6331c9af8aed2c9e4954746848f064e3a7c74585712bb606340c186ef25f60ed47434069834e3a7a032c4412b7e1374b138c8f091e024202fc47701c2137a02bc0e91d3e364c00a8d2d034a35240a5959f0f3606bc3bc8c8f011221ac8eb84650a8612ca00ac0571d4200546c9813702c600546c980571d42165c9778e94805f03540908c8e802b005474d802f1d2a015c2c98ea0805f005474d805701e2017c6a48e9f119a07140d58cff0072055407c811f0f22042c02b8ea1038a00bc663405f837a233202cc2af055604d201cd3f11aaa10ec23b95ab09be4d54b26402f81161e143d48f2f268500560178015027e48f200ac02f0882410c06380651a92146c28c815f00ae3a840a281c5038e331c743805f01de331c04580f108823a3408c8039003a034405c80150f0a10943c88ea310ce097c72993131b9900e674682610dbe578c6af80392572394c7518ded20f20c345844015806e331c045823d009602ec02c8785002a1dbc0a98e5304ca095c75191b11bd900be06380651a92146474680571d423a54210802f038a331c06985c72b6e01643c18e8b07b61de474f81ad191e480ca12402f80ae3a8428c8e8d1d2a124421080c700ca012c0af8c5b20a215848a48027021e1b5467f80370186553400e80df1f263a2c193880d17fe394c017815300d1030e7508e8d1d2a12447438749070a042425b80e30185042e0d68c8e821352ac4fa83ab139d030e06184b6818f050cb0a8143018e019c6a48c8f0112146474680571d4212440848e8b064e1dfc9a7410982be3e4a063d23d1d29017e02b8ea1092e146474640578a2a015a017ce5304860934128824900c637b470d8ea31b9a00bc745405780be072402b80c7191e03644668e9480af015c64780c7818e017a02bc0570a4a3a3202bc10b1a9200d402b8e531d36056c02f81c90a3e316c025842302124d447c2876d0ef61e4c3fc92e304fe04540928cff27e24c4ca238dcd05c216bc95d853b1d4637b42e085e6824b04cc8a4411580ae394c74d815b084600d402581091f0a1e4c0858d4900be47cc07741098216352404480571ca6017c0af81c9049a094409280631c363a8c08284851d29015e02f81c90212015c6f641098652095c93f90d080af0424663810b1a92022c02f81c90276015c62d88fb0daa057c09780b90f0a0454184851522920d9c74d8cff1d4605542189208822b0424663805f0392316c47d8115018e323a09dc0d1233a386a097c05f0392316c47d86d502be091499d8ea2822b1b54abf955304fe1e143dd84ff1b9a50342d681fd1d460914116410b80ce017a084d55100bd041674593f11dd103d613f820080c7394c124810a80bf364c09e85150a4a3a34082810901ea018c02f8c8e8217042c6e6405f9d36108c0258d9302b2425c74f95e52d3a0454663846508ee044c74593f10ef61fec02f41159ca633fc01b8e9b08ba03cc75194af04a21db441287f927e256ac33185e880c70424729810519fe00dc28a8e9b0a4a3a34211804b1b2604f484b90951d3e331c23e81a71a9203e41e88e1b08ba3a8ca5791f50a7e1e149f88063239103d607a810998b604ec47d86d5025e05840828cff0a2a3a6c2928e8d0846012c6c9813d212e03b474f86c308fa069c7518d4901f2045400e83c9049e3a1c5eb810926724fc208ac16101da1b0c7518cff0462543c9f881151b9904ee09785150286162c74f90971ace349a097c10519fe145474d85251d1a364c0ac812f03aa07846a48e8701f20f2484b8e1b04623a2c9f8817c825f323c28a8c5b11f6425c0978161020a33fc01b85151d36149474684231b26056409e862721a64d7c7438329198e37b404380b907921e1470d81d1090a3a8a082c5270a3e316c082932d027504f606e80d5019e3a546479095198d04ee0ae81050a3e316c07a8145026720547c3412582ba041462d824304a209246f68ea31b9a16b491940f583c2501a070c0f109ce023c6478035094e3a34255804718b603f4098879f01c2394c07a8e37003a035c95488b10cf63a8a07ac48f094e3a3407e81310f3e20241938e8b03963a1c092845d1d46109420383db01e9) (q (ReplayFast.packedGroup 6 0x3df41c4803101024a3407387331fc6531c41480c52476135c03e40e7806201e49d78f7c810300c431d82cf00f20e2403b870b0d1627749d49101297a088c1fe80ed0346020c40a8d671ee100c6167807907123df403b82370daa1c2c01884d709b6020433f89dd0ea21c942ac929109de027c29684f303a60cc48294081846e01e401880f109ae136c94682cf07123df40c6807da52215c4b2d4031806201f404080c5a51a0b3c03c838900ee08dc36a870b102a531c03580e704360312073c829010648ec2b884d5109901ae3858815059e0e247be806b0197083c062c1890809020603c947680fb01e487740318e1601e4167838900ee19d433f809d13ba1a1436a87510e4a59ec01884d5010608c4065872b04361d2a018c55909be027ca008081034a00c48a6830480f301f403c86d50b760ef48a0827b04f210143118077059e0614019945b01ce03c4062808281cf09ec13c9141030a00cc0c6807700f21b542dd9053059e10143118619046e039c268942f11ea16443a88d991b79039ea2d86d501ce164426b8083027a4c1c17f40e78a5a105447a96b709bd03160ce80c51ea5032e0838509018b09747b8407980f251aa03ec2cf01e60434a75407980fa018c03e912304f609e42028623024e00cca2d823700ee0b3c17f8275045e031408c83a327fa1b5420186d70b7652d430c84c10cc61a143a88dd70e4a02840d7813d00f2032c07384d7229a0fb41ef8cb318da00d40b28573242e34440b58afb0e5e226444e88010eca140c2cf8539238236420b5c53b249505965698cb4827b089404140c58c3e18640e381cf01e214b499e868f0ea206ac239407d8daa16ec03b8619260e0da203bc2cf0daa01f403b8243027a188c13d82790b76100c2028249027205941c096ad29d654d42d7823f02ce05ac062845907d64cbc29181e682cb04e416786d5080609ec13c84050b7609d43118077031e093489182ff02ca08bc0f4424d8272188c03b807d0daa05ac8e3903503d354d42d7845907d6148c0f44249859e1b5409e840304f609e420285bb04ea188c121807700fa09248a0823f02d6471c81a95350b5e03bc0c2803308b20fac29188f50581092609e86d50b760ef209ec24300ee01f403f82cf0daa1c2c7be83890492093409e83bd042e1bbc03582d723264a9ca5d413d859e1b547f1813d2765093687782cf00fe01dc124823328ed092616783891efa189c0ae9122848701dc03f8237059e1b5438586750d0a19fc11f8167042e05841828249049a3df44ee90a5077a45141c18242849b01f413a8279229a47143a884770e490926167823f02ce0c140b0816b00ee01fc10b83470cfe1a14345807d046e1b5438584d10ea21c9407796af2cae06c40b9818128ee09e4201914d0dae4d5429685730ea2028412483410a9256bc275882b0abe2852124d38713421a5c4ce4243a11a14b211fc129224508de167955b25e23dc2119c2172d2108c612b825305fd04361308bd480c70b3c17f83ad07623e6c03181cb2bca096c8d0406383024634877827904f6188c30f8619059e0ec41d68f9b24720bfc36a870b04620aecb5091e1045e06dc34685af021a018c0f385810ae1018e01992c100c508c691c90ef04f609e40198181231a188c8918129059e1b541d6870b046207840e392b12582115c202851b07d6596c68184770ae108c616782ff027a448caf281ab0f7908be0799266842f0d741af8082806f011c01b909e841334041748dce840345dca8241fd84220c120eec3631ce9074636c84eb0faa53f20afc6631c41056e1aa8b38829b42a459941478aa65a4cb1b413d875a429209dc1670bbd04de31c843d088a120a09ac639090d0086383802082670f3400a413187ea333a097c7dd29cd04968ba929e82430eac16486e11b29045e3778456822b0aec266410f93aa0052085c54f057d042645d8a46820b2f6447a40efaaf6527a012ca95004903a635d88ae81c3036c24a40df8cc6299a06cc16f1f25034e2c28306818f45ac7e982590832083429683350cbe12fc11b86eb1ff201dc98540c58702045a061c1672305024638095ac811f3ddc2d540698dba0e7a033c1b11eaa06ea031c40507d5018668582e51ce9017e68d828918d1015e4d289db073201144be403996ba2e2a017c57722fd00ae3a886e7292900560158015005e364a00ac02b0196019400a8d2d00ae33fc0a487751d3e4fc40d081ad1a92323c06c80cd1d2a331c21d805e8057019474d80151a5a015c67f80f70056331c01c8e95212e3a7c0d081ad1a92323c9cd879b0f3e1de43c3944f09864d0a01cc02b00ca3a6c00a8d2d00ae33fc01c806100ce019402b93f108764d4c74f847709be03c47a48f55036101860158cc7002a34b402b8cff091e0184031918b1d19018e01580651d360054696805719fe128c01ccea10b2a364c74f80f100721dd2030c0651d36015c67f801500c234b2015c0651d3600ac75085931d2a039c2ca8d93002a34b402b8cff01ee052401b804727361e6c3cf878f00d23e1403193f1023d018e21d806280d3019474d80151a5a015c67f80f7029214e408f402b80ca3a6c02b8cff002a34b401580618a721dd2015c06500d23a340478e95212e3a7c0e681a101c63524015848f035a323c048806100ca3a6c02b8cff002a34b403180f70292) (ReplayFast.packedGroup 6 0x1b54022904b08e653ec6178fcb0c6e1cfc1d781e90576287caf08b191c69086622b845302e6086215fc0571581066e5ca8bc104d6066a15ac01b13390abe4d5801b165d0ab6a898ae485470e3c13582ab1f321da43f18211109e3e9c2ed93b48543015c31e951317622c5c895817115a90a7678b9478823f03e483a811e84030d1c7814077907e0f2403b41999ad2066410083c707a2382a14dc66114ed0a5e0a881551b350816368863d04090a56544805723690a4e02b8af2821b043452984c714ad0a46170800684cb015c4c2924513b1001e4ce80071315097e75a8ebb0b2a368a013c02708f104fe1b18e750bde3b92095c3a317ce050c095946b22e904ae09f8139025509261d18db921120f1c9fa8e74848718fca58818d0aa211ba11cc7270cc61d5407a421f8c96420c5a8420b8b46194c1054205ad724f44a3441eda52e0aec8da8e3c80af015c003820503da443c0b880a083db07b4014420580ae001c1218057000e0b840f6820506aa220c022801b0b1a56641eb825506c62e6c2ba8e76840b015c45a800683db001c02b81ed040a1974460821f055652641d1880e843f0db47d18d88840b0d540f68057000e09fc00d82c70e061b24373858d257a3cac10f82ab0c5a08145658ad7164e2b8210fcaeb15b22b8c2d186db09d6087a0f6c057000e08e40c38a9503da01147958a21164e28920f6c00700ae01140f64239808a288a0f6c58d252e289a02bc6c904721b641aa8057058e0e341d3869f24c60844439901d0bb63e9a02bc23906aa011402b81ed0492292434b8a4684930d54022823900ae289434b80a083db08e41aa86d900ae001c170839904920d8c01481ed0142005434b8f031c9a1d5454c88730ade1c6c38c91b31dee51a4b1c4249800e3f8c01442398da20d54022800705c208e456f853b1e061a6436b86db0bb63e9c85a821125760fb412496bf1fc6418c23a42498a76015c364824917622ab482e932b1741092602b86c920de1f44574882104c508e611c8adf10ea1f3412f83ed10361b2412482638a76122212fc6d106aa011400386c905c22e04af9821103da41bc52882ea8493015c574423986aa015c35182c704923c0c02b82c7047209260508ba8847321d440d82c70d521b4402280070d920b8429d850107da57cc01481ed8302481a02bcf2b000f07b41aa80571e0215b42b78239132a05c473791292666361485481f5164639a42cb89df1cee18dc32c92490d26001c28a85112066587c6948e61198a59a467c42398a762652102c6db0471015e0f682e106c64b5c96a804504c6015ca64874f206a51b412482052142137a102c26525ae40d431b92d50e0a127c806827d040a0ffc5c0405784c60b840f6804506aa015c804947f17fe4b5c96a80150e7e0a44149853b04be0f247404293a72a27ea148ce131ad616642c4937680af0114170836303da0e341cc8057130217ac08d93a484c70b84a3f81ed06c61ba45ff92d7008a4af4b3990351c6a00742b6925902362c6c1c689d084bf35e4a3f8d8a83db26841aa89950d2e07b44cb85eb0051096e1d88181278e0e1430f86b91fc1096615d96730039040e0818a4884ab0aec55f801c8473177411c42538bd60282126c3a7005100b665c83c31975009e016802723d20afa124d6191bf218dc010403f889a13ac365803f0e2205cc446888b1022200423588710a09090e2c381830e3908fe6828ebf09fa3b4a11bc3a9069a494a04dc09b03cd08c61c886c50e0617ec7a293168447393c39f8e44843b3b441c8839d148d083e1689261043a0bfc12b96ac84030d1c1e68d6883d306740b541999ad235ec1e183c91bf5063e020834482d70b3c180416595e629a4525818714850526216936a81531344054414786d23f443a8413d81fa536a038c0711ae9049e29d86c70db215dc04884eb0d2e0b0c87b83471ee22064a1c410d8992298a081c1031481041e5d885751741039e5f08bee81a31b642bb84eb09c614ec34b86c721ee5af400f83c70401032e9d68306818b1d5400a408185fe0994b56407381020b3c01880731bf20e24946870b23b6340c1c181471ea9020e04186ab2d4900de0a48036810301cc16780310d2a587c7c18f7080e70204167810d00e605a406281a507124cc4a7540c580e600c416786d50e163ddc9ae40738062476c040928d00e601342b881a5011f0b3c0cc86d50e160e141c492070bae188c08587410d8101ce04082cf021a1b5403991d32d5a069408b407381020b3c8a18031251a0b3c17f94032d4216bc03980ef0ae102061678f71021a020443783691e9e5022040c2cf060a0204b5081b081030b3c7b8810d0daa02048818f7d281216ec1b44081a51a00c438583810102023c8ed855325224b347aa408f8062340c040d4710e161b54167810d1ee202042788031263e023c7bb862705c20c247f188f5013f5ac469e4081863a0cda03ec0d12b9501de1e08d8a806308dc16786d5006249ac0268659245a5294a9586e709e615c42018457272201dc03c807d224645240408021013e12742c4852c81030b3c36a8031294a013437384570cb254ac201939100ee01e4935857100fa448c0ce822f0cfe579203ed3c104ba359c8938271212101e616786d505fe51f40654077859e1b54b5583fd043a52449304031846e0b3c36a807700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x29948da80c880f3001c7a48023aa2605c200fc00700020114a8996c2800f001c1b68081004600040228705074e20ec417801f00f250bc55c810929fa13a440a40798002007c03c804514d501e602280571469007e0408023000e0e9c41d882f0aee000402284eb22ee3edc2a388970c1e3c54a318079151628c4321856f003d001e0408023000201140038a4d00ae28bc0938a46800f008c040825309d6001c37782d50da20862012c04500ae25e2003c0230102094c0038095000201148d28090800f13ac2bb917720ce0e8c417889d2016001c012409580020114a17812714b202548bb408180460004022951314e6015c51b8ad51306020452488bf1fc61bac0568a4081030114a898a7300ae28dc56a942f14aa0db40408102812328f4b188a30804b00040229178804700040228a2c800300040118adf2a2600040508adb0052015c012874f01210096057838f008a009415582bb017e50bc54240bf957213742648e10804b544c56a802517b650bc2ba8ab909ba130c749858d13f502be0228343003627ec022801b06861624247826b2a262b5438080a10c5a0aac1579667285e08d455c89f9089a087a048c8631329008e0008023150a015c56d402585262cf2011c0012a262b54050942f157200a4135838f074e473c7db86a9053900068d28000803f1b1c29d84eb0d2e15ec36c857701222fcc87b801f02ae206443984c101ba098c283850520560fb421380fb023a09448018793121a3e12000c00100460094a898f49017e1d5459d82ad0a761b1c05782a1155a19444e9823716b2045c12696b4815f3d2405f875516760ab4a898705030e02bc5e68bc916c62f1c4658fd5102a2264274855e815f3d2405f875516760ab40a680af2a264b9c3288b78829b09ac7a480bf0eaa2cec156863d0daa544c05792e72b762de459a872d1faa2064439889706363c543549478817f18f4a8987052d8e05c45e58bad15e618cc135838f05560a8c5bd881509e6504c108828b0f9221943358a070c923e8a057d51315d20206363853b0dde1b649e283a701022264400881d040217b2040d5131faa1cbc2b98ae1046a2b22012c001055a008c0129513010222fc7f186eb15d22a64056d50d235a58e2040d513132d009602295132d8e05c412a40238046544c5434023aa26015c57240018102009400080ad075e066c3778fe3004626da056c6ef05aa1b4422940018102009400084eb22ee15dca7e83a3105e227480580079fc6266432380068103000405680af0102066c54740af8002009405682cd010200a4135838f015e27b457d84eb089a151c4158801105a1f1c319853b0d8e308c131905908ce04640fe828e815f0e3c00a844d09d61d5405785471056207405f8117068e2bec08dc6db1e0502fe2758a150db6157a057c38f002a1b547fe871b0eaa16fc2b98705102a13d427982cd2a262b4c4d0865b0286178ca0982210e2e464c05f8411046502b612691768103000401280af029a046c31980ad0101046e29d80570235053622684eb040a4a5c2b985471062405c0a640af804a000422684eb13da151c4189017015e08140a6c6e9008a1d3c42596c72b320e8c1328a8a815f27b402b853b015e020408dc74f2d8e566485480c1975626a2040c53b2a2605c45d59599215227ba012c001004a0204b6380c1040a544c0b8863d2255030601280810dce008a040c001004a053404086b90dae0304a7d807115f618f436a84eb008a14ec363855f1056419c9fc857302e64fac8a08aa32a1a283c43a83ed1036141408c8f710fe2079c95991c281830004012814d013b5aa457d4081800200940a6808100460654014863d22561d5431980450e0a09ac10589cb1c72162c13e865b2826046c112809d01821c5cb2384110d3906568f88c0a8237006427a85d481030004012814d03a20204b639513040a065408d90fb0769081657984c9008a0aac4ce858d00360aec26e8e111c620e3c2ba8b9c810313aca89820517722e2483687e5105e419c2b980e724ea45ac7e986bf214a0202102c53b175638e48b593931e9107463758022832b544c0b8901e829b45dca618095874651ac093899c804b00042758045004a15dca7e882f113a053402b963120160254579820517050536012800103a22a2a012c0250002544c0ca8673151614ec0b88bab271605320cac19503360e643a780148337015c57d419580ae2bcc012c0011186009405aca8b0992544c61181712485009615584c90cc60114a89805707320d8c05a8195133a00942c684dd2a8e59720cac0451bf6404472440b587320aac3318045069250aa011c63d0b1d000601182bf016a00040938ac080031b54022819517a62e54935838f15e60004aea862d056a066a0cac6d52a2606545cb817124d642a45c98b27171906561c780152a2605c45624117859a1bbc82482ff29aa464a05ad513151624244858b110a76279c4d380b5165a03460b89598816b13ac2bb83a70db2034434b801f2d7a56bc3e2835706b2132c1894023857e008c5458909121602d4596823901a102d6a7189a680470b040118ac500f3049c0ca4071859e1b540d581a1022e05aa011c2cf0daa0114373926b294a023422b84030576287c1d781e90312069403c84052246086c19b83690ebe007439f802300e2165405a42c1859e) (ReplayFast.packedGroup 6 0xefc1c38d85034239d20ebc0b107362a2c36290af110a3bdc07fcfb7136d02c61cd8a8b0d8a42bc442888d102211b42268ef7111620743ec82310dfa06047f19023219a0d8c1d182c31f6e24749ec8b0f1cea310c6a286dd271a456418c8317069e1dcc2ed85371ef203fc0c582450a8a3d2c67c830b039e078c0d781f518dd01ae1cd82b2804708c41cd839d004601aca71897880d708c461d806b00461b9c077839d130a260c36288a080d7008c118803307360e745188c3b12fd008e11880230bf20e6c01989a7073608c41d089a307362a2c36290af11162074a8c402384620e8437382cf102e083c0118404806708c415b8f4f04620adc019804d187609ec12c403384fa0adc0778231073a00cc0358fe328d643bc03193c100e219e412a80b103ad01c6018827280d709f4118806b00e201ca035c0ef073a260c035839d131202c62bb812710ae29a2035c39d130900ce11882b7006609f436a81811fc651ac8778063016218646b39035003a0f3c6dc93070d3900ce13e8231056e0b3c36a870b03d21bbc40a85bb00d6115c27984f50312088401941e9a2ba07a40398db904663bac27042b7873608c418382b3873a2862142ca1b075228b211cc2b72081041e13a8387034e49ca077c231031a08e486682d501de041c1cd8673046208e4129d4f90c7e06342eb85510e863e9211cc0ef020e08c41cd839d1476443c4bc40ef8462023e31f818d011e03ba083c2310e4e03bc1cd839d020e25e40838727046206347824107846218fc0c685d70aa23f7a017c02f020d08ceaff8db880d34d2c0344231872200a20dac1b108fa06d210ec285018102ee043914b01760e6489c40278c761c1c0138020811b0d34046420ba4ee42ba080cf13151502360808f0c80d349f4034823904a608cc10e89c5041501a6171927d05ce01a411889c7137a26e44e086c5011908c63318231069a0b7a118c2b905be14ec4e881018dba1b141c883a5059230f43e582310fae1fbc94c831707aa0f4c080939b03ea090415942b985720b7e4ec89f1140e43644fe42b98dba3c344e990c713a1034e7e287630bf9023622790ad09d626fa034c2df05ea1cdc04689b324fa01a44ca853b01a62a2c417888f2b4d034e29d89f10fd2281a034d27d06c6034c03482b9187d034e069810f1c9a396446c93e680d326744c5898d132a01a44bb42b986c644dc89493330572066217ac02b05bd0b9e16f857300550b8e13d82df8dce1d1a168c2d115a90af6a6e825884e737e415e9402827f09ec09f41d38d962ae20c8c6e70b0e1c1c16e801b1cc63fd478c934b04e606440e9885e858b0b14a2b42918146514a124c27d002904fe1488822825734ec08fc1431dbe09240e481bd038e07143a48d591d723364045812b1a16055408f853b05be051c170813e85bf0db41d39190823f071c0e4874902862ddc08f4249828604e4b2d81e104923ae20a3c0f920ea511a000c001028d00ae000802a80cf000403342278002089a16ec00115fd037e00080de807b000401e42db800257ea16cc00106590b5e0008b6e85a300045be42c180024e9a15fc00114190ad6000968a855f00044ed42ad80022752155c0012ad50a8e0008f5485430004adc429d80023f4214ac00129290a4e0008b868523000484e428b80024202144c00120fd0a0e000908684fb00043a8427b80021d5a13cc0010ea509960008ae684c700045464253800227ca11cc001139108de0008a7884670004509422580022eda10fc001180508760008a08843700045d7421980022ff2105c00113fd08160008adc8403000455041fd80022be20f7c001182107b60008ad083a3000457e419b800230320cbc00115e906560008bf0830f00046074171800223520b2c001180d055e0008c00829b00044da411780022d1a08ac0011471043e0008570821b0004561410b800228aa084c00114e9040e000898681f700045fb40dd80022d02068c00114d903260008ba68183035c82b40bfa5be06c205ac1cf1ea102be00087090c4a00f40cb883704f607bc13c810b1e16137a056c0010b0e3f42050c001142102565458a850052061c53e40918002267a040c0012bf901e64288fa08073000401c406f8002087202bc001021d01160008a091416274c09089c0804b00940228c81050631da022c289050e370a012cdc91c160a1464540238312433200fc3350289001e0008753022900068d2801f000e00040228023004a296452b80570e9e4a345184023803e001ca8990a906862bcc0b88022804b001c00080450046009403796c7130a0114a8980570a76030451b406f803e0004022951314e22bcc086963f18450096011801f000e1b9c00080452a26163412d92bd15e603440b24023803e001c000804514d629a402b96c71469007e0008045004a015c535802500ae007c2b7899d00020114a898a73000e006c2c681ed0aea299200fc01f0522009200fc02500ae008c33180070002011400d858d07ae007c0378a65052a18ac06440258046001c00080452a2628dc51a8025016a28c2012c0450002008c51a9513146e001c5a58b271466006c01240238cc600040228f4900de01e44c086631e9201bc03c800700020114011898480df001c00080452a2601bc5394079808a00045118007008a006c7a4942f0cc6000400f862b00f2)) (q (ReplayFast.packedGroup 6 0xf0c1e48c7f0012066400691d502c24cec70c8dd9048a0c241b5825d211607fc00992d721ae06c2009c3c90786376406a802d010e0a64116400d801200141e183c918fe34840a580d5006a0f0c00a83c90332003470993731f1e0d8c0158e1904ba095c18485112116376449f8e0e801b0f0c00a83c90a6e166458d8e111c2a004c6a080171c3210c400640178d0a09ea009c3c907864d7c0d2802d19e2588c27e8e0d08ee0a8a006c14b008e035401a83c907860224006877d261e3e1402d8dc1048a09fc95d8dd8801b1e7c3d58315074a5452004c0050786005413d827d0cb21b541e48c3118fe06640f9800900ee2c6c2cc87371c223854342867f00623864218800d02ce0bdc17981a521161b046a0824b0a9e043c23288290626095c0248dd8801b00141e183c91c2a1b541708c31036233c42a990e903aa062c690400983e600141e1801504f609f432c83c918fe03540cc800d1f06384470c86910b2e10bc31c92810a2203647078e0d063e370417b8066800b025c0cc800500260f3c00a802100123e3c740827f004a322c01a827b25aa4b5c0618663008233ec69580171d0a1a14b438e7f1cf60a046df401782b2036c1278431002e14ec8e040258092011c6f391d51a55008604b8013079e0054002819904f60d8c96a92d704fa1ba432c8021004a3e8c4bb4021a5760974103818e8027007413d8097000a382c0cc801d13ca00840098e1d0cea0d8c7d1827c806f11dc087402180460abc0a6810705b1004e705801d0982004c13d8023268e598415692b7070e50340c080250205004e9b98020800b025c0cc8005003a004c13d86851c3a3e0c010c5991c3d004e0028e0b003a004c13d96612cca007413d802304fa008431c809113ca58f40874013800a382c00e802304f619d413e880f012100369788198800b0b8404b8199079e036c6458015000a34ac0068013004a372401b82f319f61e540c992d8806f312436a8037021239fc21684211d02145c73e4037860a059c20e86d5010613ec13d401385c20bdc67d92d90f1a1e64a7b8cfa801b052c02383cf002a322c06d82e100260bdc0068cfb049e0aa496c8e850f261df413d80ab0d0a16bc79a4013991600946e482470181001604b83cf002a322c62480db0daa06640858037004a012c0028cfb05e60344740815900260302068c2f30daa39e2002c0db05c2054400280c08097058402582cd05a60bcc91f814503623a140bf842508561c3c73e83df1cf5012e20e816118921b54182804b1cfe04240418e851cf20342025c42d08423a0428c8e7c806f066404b83cf002a042c36a82f1006e012c006410b82c2093c1208e851bce0ca491f404b84ba1074020804b021309ec34293331d0a03462188e80809739fc21784271d0a16bc73d400d879e003201bcc490027012c9608e7c801b036c17082f719f600dc695815104ba322c01a86d5024625cca43876f0f6e1e4c3bd811d001a004c053846501a23a0414085af26aa3a1473e91df1bce0ca410192bf0b6216d2068c46502c2312497783371e6a0f8c8fc40c1806a0b84060876d23fa003c3da8cfb04260bdc6e440979b0e35b463982870046066404b836301a20ab408a8fe305b1034604b802324e600a41c68262812f1b54170810b19d235b46d1827b18e6035c143850d184e06640d881bb01a218ec004910302120da40a080371a2647e42ab80972afe32b20a0c30905c209046b283291e76344a084c2e11ada31cc06b850d06be058414f8d131aca090401b40d1836231cc06b8287004608dc0a0810902de366c29d80d0821305c411b81731b4609ec32c818506d2491c776855b0ae604245df80d0830b0b84674850d047a00dc8fe8d13052e1454015410b9ada31cc14380230332030c085414184fa368a090c39706f103fe0118014818f082400a401fa4ea10647e9820d018e13d4296801f05b61144890814081df18a47d893fa81630b1c1aa90c307aa4ca41764045808a265c07f88851fd23bdc2bb80ef016250144ce4105932a265c3f48992808b011407f88851dee063478c89932b12267207fc02322d246244fe40458046011444b8763031245a44e8804315aa55ec09089be808b008c0dc818501fe1c9c97d8fb7008903fe393810501fd06e6b1d80231faa53d40dc9169110a3d044c984f10afa3c6493a8173155a44948c089c32af626ba0dcc9f91f5e27a20c4c0230ec645a44e889ab074e0e520c2c18500462b548c78a031fae45a20c2c0230aee034c02188972a4903fe393837b132e03be01180d32c5d02c6302872900e33bec4ca406ba60211dc22f810e80c720c447f403382e61592011c39b0066018c5408231073a0e6c07780330046018c7a78a3114aa296452d81271571018e011827d006603bc118806b01fe01c4058810f228208cc73a8063235621a2038c39d01de03fc118806b059e008c1a3807122823df4a3592b702e606240c2861f03725acc0eb41b9841e15cc47a8577113e00c40dc420fa05220bc44790af03d31b145144071868e0e8c0eb827d222a26247f190ef03724f0403841d795d229cc36286d92b1a3f648e88a5f1e0e29ba07fc2311e9e01aa058d123021e0674119406b804609f4035839b01de2a1c1cd8a8b0d8a42bc4428ef7046202c40eb939f074603fa0ebc23104ea0d8c0eb83a30786) (q (ReplayFast.packedGroup 6 0x10a068d64b0085032e2cd804281932fac02140c7910e010a061c663204903062f8804281771a1402140b98cb6010a05ac659008502be31d8042815718e402140a78c6a010a050c4db0085026626a8042812f1344021408f89b2010a041c68d008501f634a804280cb51ec080404ba9c6012400f402d80f2077200fc01f1fc648b4100802d04c60d8c00b834904fa39d2016c08f003e48b47f1820103fa0d340e882650d2e081200fc01f204604fc7f1801f204600340218023009628b4142802d1435012e021827b01e900b60f4935a803f0604021801f0c9a00341d683a304f2005407f8201000e4a6c06590cd1136227408686bf109e1d94264866b079e00b49368f3303d900b613285770b3d007e00681d104f203fa006c00d057617e400682a7010e010c00f92af012200b40418992803f012c04383af001a0a9c0218091132200b42648fad003e5812006c09700ca094cb39800c80cb021c0878087012e010c03e80911322265c03284c9111a2044148927280fb025c03e8042812f021c0218e8f221e17e426e92af012e02647178ed7157e574c39d8ed48133443c043810e812f0ec4171408784f60af418393ad00f5020e3278fac80fb00b4ae68e148097012c016818104f6461203dc02d002901de011889280df110409b400582ce0012033c70705350196011958480b7026416e404b84f60052021c04315b1012601182488087266c02d8ae3009601240cb804315ed012e0cb802322d222147f482dd0096016e0cb804900b602b454e808d15e5016e0248af7032e1b2c0118713110a3bdc1d394f51faa2bac7d78acc8093065c011899b0092031488780288093031402481970d961c4c4428fe905ba012e57184eb07722b32024c0c5032e2814b37888504f613ac7f483b92152264a015c02b0029007e2c4801e806f091c10e403582aa13f40be402b805600b60118090805700ac0d28eb8805700940168da3079a396c130802b05c2340475c81a71922035401a807b006e34cc96c87930efa010466781d904be21dcb214041810e54fc05240379b46075475d85971d5e110412f4035804a00b46d183cd1cb6098401a8d3303aa010475d80f32c8100d60168da31d72069c64880d51a0205441e68e5b00560b8401280f725b21e4c3be8035199e021c05d8113014a130c13f93b7045e3aba015c037033a00aa01bcda3079a396c09d802a806b076407284b904bd00ae0158037004600f41c6821b02e60324ad78035012100de0158173007a008c08b80dd2b5e053401acbe7044d00b60d08eb8805734040128023256e00ac0168e5b079a0b946d1819f006a4e7c1494035804a008c9bd93b7022900b6012802b256e008c130802d0452031c08a93b701d640d2016c347273e22da015c2a72246440c951953300e50096016801d0056324406b8035004a36646d180011d6a3d44b3180e31d5e333c03e877b0eee1e0401b9343026201240a485251a65012662e8247049e09046e78ebd1bde16b42e6823b0a3900de75780251b32368c0008eb50b263aea016c01d0056324414380251b32368c0008eb5005a07140df8d331a9e053c47b903f2abd00b6abf8cce805736646d181ad1d7100964348e5a802f005c916827c8043008c8c4401783020db40108017039e072c0d681c7035605ac2eb836300f235146628c891a520df406680fd02f21eac3be91d9021d005e039807900e60d8c6c281811a8a00841b68017005a39da00bc01700e60d8c6c281810e1615cc01285951cd239bcaad8441005611f496295e50d7a196c3419654805b078c0f08cc51a52022c07e83d902f100ae1b1836d1a8a36146448cf90112035407c81790f561df40538465021e00ac2c08e770b2a39bc99982be805739a42c080248043060401086b90709008600b946b204606041c5802103f20e1c37b83850492186430f862304e61acc35f945b015e00ac1ef93ba805700dc1f540259cee165c6c24021a8d600940159333004100ae0c09023004a09cc1c340258302174c087846528d60d8c38584db08fa1344238802503d602a439a4025a8d60d8c0c08573004a00ac1498b070df2008c7e3402b9a8a361464480d5011221ac3bd87770f3a1e04acf80b91a524db46624025a8d60d8c00b870b15d22bec9ec87351e2219c40e88adf08ea431a010c36300f2563a00bc6e707624192009c65b09aa546c6814001ac3605b400b901b00262c2c34a80010042019401180a080430074a8883c100c9005ea3f81f9002600045f38b0b0daa005c34a84b9087a52fa00bc249000251ac0fc83470a6e07c401082172af60b34299843d0456009401182490056087c0f78017044900ae36a802b043205943638b270b8a06548b5819a805719340158ad504361b1c1d3925280571a5c209806e804b0924579802301f6061c0938156802f0e9c00b4013800205b413d827d2666196440781fa8003004c010800102da07ec1d98248800305b40129333103e0a8489b8000804b05b400980b528fe526c010835d042e17dc900844129fe008c0f64021a26e449a00bc5772c65004e0fc9128801b09ec00e400982c2095c152400584ba3542001c00903320d8c0cc800d061200141e483c30012058499d8e1923aa376463f80d5006a000c1b5825d211607fc00993e500ee05642ca9311250214947074013800a) (ReplayFast.packedGroup 6 0x1c4562400d9572008c365871311162074006950d15810036006802315721b2c00a8713110a3fa405a8031152a3e8c5b087e916c5003601880df156e003401480230c9e01d42a1804515721b2c76e9039111622143e78f41015a2a4c897963d020a2a0203ac1d31f2e22147f48ab90fd22aea038c10d0e4e0122036d4e3006101ae1608b6b0aea0652034d175076e097a033c1af226e21741248f19250e00f419b888080cb09f40414045a4ba005402292af0029018e01880278b1a02041eb4015802a161c018401b856a07f200ac031016a494412d801500ca018c00d9443007a01e41a58d788037019405a925128860d8a00ac0651e5201942eb8067002a1afc0d5801b00d200f200dc6b70356019c032845f0aaa1ac401386bf003601a60358300803702d43a2806700ca018c2b581ad00d2006600d8030802b019c032845f00c602d438385830ace118422a81ad035600543a28019007a01a6034806b876600c2034c36300f2393c7258cf71de201ac07882ab017601b47238e892a7637ec0e584fd1a4a39446308f6c802b1ae4374873906020052033c0b524f9018e01880b500c603242bf927d0dce44dc999829d0762493c0c88053114e0cdc59194a12c5200f403c94c11c9e32fc72387ed1c9246f40d68c8480cb060c01840638afe13c4311939d006101660258030802b00f400a40538306043a026cd191a7a165469c404581be00c201bc27d2cb500ce02580288063013404880230062092401982d528960112018c037008a02bc019827504fe1c2c0188091004659b41b1899d01fe02d40798449060e090c00a80fb1de601d465f89c113760084317888d112220443b380690746088c1ea85750b2e452c2354045933a25dc01b8045009a021c4d085bf012200c403288851dee222c40e95370bb653b4ac48992808b0134031899312ee1b9c01b80b5010e016414a857324fa0d54048803100ca222c40e88010c6222ac01b8023132a14ec8fb80452afa014c1f682110bb602ac2dc4053812200c403288851fd222ac02990ed0d420ee44f1406392ee00dc026808726960166048803100ca222c01983a3075e0ddc4c6404d8062262a022c3550f9e207417586a31df9010e0118f31227900de019800d286601ea018c0330122008c018800d018900c601b80910046005401880ff1d22010c6c681111d3a164c8948e96808700dc0188091004603fc74886e7102e07c4afb850b1b6100de04880230066092416786d5006e54ac0874033806600a201bc043009900ce07f80370066265a01bc091006e15cc02280591326113c4c586cd215a13ac4ca40598b1200da022c07b020203d44bb82cd0102032a01bc07b02021ba407a89770122008c0228037059a491c27480591326493431480ca80b313a4048802300c6405c330931907463bd44428fe920ce151c4c8844901d100de03d80f512ee0404022898b00b2264c040809113161b3445680b51dda26741d1803680b3024401180f512ee04040228063202e44f44428fe90dd24c641d194630c1e01c2022c0910dd2008c37e89ed0aea264c98c83a3008a262c36682c7227a1594445854522ce2672022d2470aea264c330870709e613d423c84e4806f0244011844f095e3d340698063215a05dc0ba87ef0fa6405c27584ed06e609b4454898b0eb21e3405840338122011408086e9020e02440199213110a3d0444587cf05de22443b3888d109e204431482c70d9a0b8438480f512ee008c456803721d6518c0b982690c0e183c133805913221784059856b00ce442c0af80c30d6223440d940598c521324335820b08d211ac1588058806f0244909888b0f9e223442786290d9a008c1d19497132612d439083c50bb65344108925d132203bc1f6944c8067041c07a8977020602d401983a324f900ce019809100460e543f78267227a2234445888510221f3c7a082ef28c609a42ff826f01aa264c4568995132216f41f78f39133a0d54837803700ed00ce05a80af058e024436684550ad600cc1b04103820e0b1c04886cd06da0dec1ca8897134253d40818992820f0404abd898a820b008c7a08f9904da09bc61e87ef074a0d2416291a707a603e4123817b0f521ec410a405988560162081c0331e3104061b695f881eb03d407fc091008b01144d040f5932a024436587cb131a0404048802322d2222c40e8801111a1f1c36580ff05c209ac31886e9133a14ec2808505023203d405a81030d460b2c8158f0304a210ac1a38359060604741088793117a0a3c45694868207008c8b4888f0eca22343e386cb04d618c4090901307461d342b985f50b3a0f24aa5828d0f261df48ff40f5810203d2080c09101fe0db427486a9248e59ac80940ff931609fc1b6809100ae3c4c4428fe91e8249141d195df010202d4776934b0afe0412043c99d010e0d5404889771e26222c40e87cf10021b3401189f91e0614ec8fb86a30d320fb417585db0422029c2dc4087812225dc78983551116207408d8994801b198c00640438cc6021a003c663000d004e0098042802f005c0214027804e010a039c073008503ee11c804281e722e402140a98152010a018c031008503ae09a804280df01bc02140c58cc60312072c12f00850136026804281c7222402140dd9bd6010a06dc6630b910366b3b804281af210c02140d59fea)))) (q (q (ReplayFast.packedGroup 6 0xe006803104fa001c0058003000a00440d281af0052092400e8c75182e32749378c6b007e023c2388477014203f464a803b085200acb0380a901c100ae0a58047061608f41e6827119110076006800500220924003827d006206bc0148003001606bc0d2800700560054ace803f011e02841e683cf1a8a20d400e402b9b6a34fc0a7803f0112557c23280390f36368c3bc81e329e64d3200ac0fd08f500460068011000a000c005803104fa00542c0810f049200b42cc802b08fa1204246823f0ee900ae0d881db078600aa016c4651a12062c43682e105ca1e6c737877906c63f8c02b827f0166458464e4015801a00440028003001600c413e8ced0b021dd4436810f12361e6c232847709021de49378daf0226513c65781d91a7d00460068003001609f40088ced01ee062c43682e10f3651fc3c78d8525ea0922008c00d0a16144c13e80150266004200acf8302de0052008c00d000a00c42c0810f08ca000c13e8511001633e4730886d0f361de4016807f002239a46938c8900aa044c6a281d919890046436879f002233140f18e5b07864592016c86d0f361f0c7c985411cba10741ee83f2800b00340168005000609f4685818b05c251fc0308248805b00340028003001600c413e91db1a161dd40c5886d29020b843cd9353005a1de40d98fe303b2015ca798cd904fe555464f404384fa36e2002c00d001609f46dc800d000a092413e95fe80830c4401e4005800a587c2858513001a05a413e8015a5de001c022807d2ca24d5c9fa4005801a010412480150006002c13e91db26a603b41198167000a1b0c02180cf25be3362021c14b008e010c6ab8ec11ba63b8c07e803b049610ac18540438296011c6ac8ec31baa3b9cacf84290a9a1e7a020c041002b0034018827d03b659641244003801a00c413e80150006075466f81a51a75000e006801504fa000c66f8043035e34ea021c00d002a09f40018cdf0016346401880071a7609240148051007e023c05083cf0266007441a8d288053556c46f961f0b02043c012c0d901d5000e0148025001a09f4018800b049206c40ae81e102860f0c001813327ea396a014c00d004a001c13e8031001607846d180410492050c00b80288083002c0db4025801a09f4018800b03be0784020802519da06bc02140258062002c0ef81e100820094021c00d04fa047a012c00d04fa00c40f081af0086340200ac02500be003413e803103be002c65781e1002a050c09c83c9078e00749fa8cc480bf003413e8031004a329c0f18d330016010c68c4055811203e43bc878f0f4e4b94aa5817904fe0b841b68056804b0034005803104fa00940ed81d51a3234cc021c3c30491009600680250491010628a81e4807f16040874025801a0464005803104fa06c401281e11a32343cb05808b079a34a41e7801d007e511c0a3879306da0e3c3d996a1076e346c19192eb1a3d00fe17496a11a3500960068119001606c405b803104fa07940128d3f0786353a012c00d0232002c13e80411b460f3472d803f004901061b78033006100fe0b093f5200e0c84b50830480170034018827d03f2073c0e681c3039201540d581ad049200fc6998ca719be343c634808b06de03e406695b5001600743d487ab0f221df4a4780a5008234a412e805e807f003402a8249035a06ac01881c3039a073c13e803f194a34046708c6706de03f4066800b0f561e1c4a0403f801a015412481ad006207240e181cd039e09f40318015195200fc0214063806216040068055049206b401881f704fa062c43682e105ca0ba43cd8779021e1194089805b98f257d46444055801a00c40e681cf04fa336475c800d04fa072469d800d04fa070c6ac824901165b143d487ab0f3a1e1caaf805d25fd010e6548ca719ae0df4b6280010f5233143ce813c807f0df401cd6c5029e1ea43ce955e8053008c01c401b9e5206ac269957b0601006600692191646019200ac00d04fa333a006c007016a018c0068007016a00c487c801a801b00c400c8077000e005401180552152016c5e288910ece222c40e87cf111a2044006862f021e01b448b8a9500f64d2c1d1805911560254428836304ce010c8d381f10b2e16540fa8029252a00fc8ac80bb12aa2d7c739407b804601542c48007002a00c402d810f1d3901b6003801515aa008c8b4888b103a015454a950d15c9006600c805580da015400380b500623e8cb5340639f4600c202ac031000e005405a8fa300aa2f9456a4055800e02d440783a31f46163437380550d8a113c2ba8063004222147f490611df613a472f8b5680c7001c02a808d00c501de262873c80c7001c05a8fa300aa1b142ba844f215a13ac54b4055800e005405a805500623e8c572844f0aea018c5ba86cb09d642b2031c007002a2b9486c8ada80ab001c00a8bad174a15d483b882f111e008c8b4404b809600c2022c6150c36020a013c097021d001e0188027000e018c0e8400780c6009c003803300c603141c68045004e1314131404580ee018ca19800d021e132476b805525de011203bc1831e32009c0f68033074e1c0c03194330af23f9c44d85791e5a131c0068f6118be09da025c04b0499009e0138023018901d66838d5680e307c40da8f72808b0034264812b1dae04b47b093610b16036cb2d4029821e3992006c10d001a) (ReplayFast.packedGroup 5 0x50c00b8068802b003413e8021034a092400a8d5a8043343486f8774803b003413e9163219e3f9200cc00d000609f40028ee48023477466d400f801a0492005c3630051001600680050062002c14180e715d215d40ca8bdd00422fec29d84eb1116200440e85052a1a04645b889ed0b7e046c8b3834702b60b0ca449048801700340028003006209f4003924f001252a400b809c8013060c7d9861d0c2e4324384933301ba00640fb800a800b0034001803104fa001c002933300121c248648183249e3ecc06e82bf0c2e187406c80190dbe002e09c809a801300345694005801a00c40248579000e0a2492794a9002e0b5a000c00500120004006804280030034000800904fa003c64f800d000609f40cf81a90492010402c8ee500160e34017400f801a0b84000800904fa327c0d4800b802234ea000c009000600c400581c7038a06f400782e10002003401881c728d606f412494a300390006006827d1942356c75d8cdb0352022c686824906de051c0a981551cee0004770400f801a0024001827d1dca002c004800d006206f413e81430bde0772005c00d0012000c13e935d277a596a004c00d000a000c018827d000e00240d681a7035e36f469f8ced049203e40058d19001e01cc00e80671a0636d4b4b93531b5200d46d3401d801a00c40a1802300d5003e006800304fa06b40d38031001e36149438078801f339c018400b800600c409680bf03cd0026006827d18ea07dc0d081ab049231ac633800918d2062c17082e505d2016a004c1c719220dbc0194005801a000c13e81f1001600740028009194231a41fd859702c64bbc64c4009801a000c13e802d0b2e002423e802b1a6d002600685970492069c0f88003006209f400380091a0634dc03381430046005c0354009801a165412481a703e2000c018827d1a4e5a5c07694cf0882013403a8d09021e150c42e803d05c2134c440954b0a520c140048d670f1a02140078ddd1bb637dc651830923c500b600681a7000600c413e8d3d1a1a356c07c802b005a349cb4b935308823b3476280351dc100b6006827d034e07c46818067021d00ae00681a704fa001c03880b302c615049b480d0805301e473b401d801a00c400181f104fa596c9ae844129ca34ea005c00d04fa002c00e81a50346327a00ec00d04fa000c00582490062060c0c0801d034e32846338b13005d007600681f1000609f49ae965b0376110496280b300ae0b84008c18b1a15002e09681f1000600c40f3800d03e2000c13e800b017e00149ae964f2cb5002e0f88003017e00340f8827d000e0014b2d806f25c100160f881af19420fec2cb955b1931)) (q (ReplayFast.packedGroup 4 0x15c006857704c9003600380c700060a2c05c8ee10026027c0b4800d01ae0392009c003281e07f2005c015001e0074001800b0aee007c168400f800200c4010801d0b16003c003858b0026007401281290a82340c013965a804b050c184858b05c20074001809f0aee087c56a853b009e433c702400f800e01cc00182d10aee003a010c0310002007400b8003091e008401280299d7207040e381cb1ab234ec66c866900ba4a2a012c00307460e9ca35821a804315dc77281cd038607240e78cd91ab234ec75c808b074e545494780bc803b000462080308037012c001400d800e029c05c80990182003200cc58b0061005e0878007002e025c0004017800e07e40fb8005000202e407140158b160002006c00d00c900460068036801300341244005801a09f2001c00d03a10006006827d00060014772800d0002000c018827d000e043c0048005000600c40008053021e003413e80072952002c00b801b00d100060028001000600c400c8011001a09f423280a3000e005400e81f702de3f9200ed2191f26009200ac00d04fa3b647708d03035606841248d0d1ab60554a2780f90ef61ddc3c887a50126511a008c00d003211940028001000600c413e8007011e11dc00e80150356008469e81c500210056006827d1b7a11dc00380151a7a) (q (ReplayFast.packedGroup 1 0x2c29b801d0006005c08780971a05000e005801b0002123c29b800300223b942bb8028801700c4007801d0006006c000801500160c247f18143046a) (ReplayFast.packedGroup 0 0x50002008c00440018002006401880070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34407 : (runProg 6 (evenMask 217) (s34407,get4 s34407 0) p34407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  intro h15 h23 h32 h46 h48 h64 h78 h87 h94 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5020 u15 15) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7638,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1079,(R (R Z5196 u23 23) u87 87),Z1079,Z1079⟩,⟨Z1968,Z6820,Z1968,Z1968⟩,⟨Z2900,(R Z7736 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4252 u23 23) u87 87),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1337 u94 94),Z5315,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2157 u46 46),(R Z7144 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4911 u15 15) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1487,Z5499,Z1487,Z1487⟩,⟨(R u107 Z2440 107),(R Z7440 u46 46),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z899 114),(R (R Z5062 u23 23) u87 87),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1825 4),(R Z6253 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R Z7656 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R Z3898 u15 15),Z225,Z225⟩,⟨(R Z1126 u94 94),(R (R Z5220 u23 23) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2007,(R Z6882 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2921 57),(R (R Z7767 u64 64) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,Z4316,Z464,Z464⟩,⟨Z1370,Z5352,Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R Z7228 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1525 u14 14),Z5541,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7459,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z5094,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z6517 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7686 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z322,(R Z4108 u15 15),Z322,Z322⟩,⟨(R Z1234 u96 96),(R (R (R Z5255 u23 23) u87 87) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,(R Z6988 u46 46),Z2030,Z2030⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7811 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4512,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,(R Z5380 u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7333 u94 94),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3256⟩,⟨⟨Z734,(R Z4958 u15 15),Z734,Z734⟩,⟨(R u32 Z1608 32),(R Z5660 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2623,(R Z7502 u94 94),Z2623,Z2623⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z5143,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6720,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z7717 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4200 u23 23) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R (R Z5287 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2079,(R Z7067 u64 64),Z2079,Z2079⟩,⟨(R u57 Z3012 57),(R Z7847 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4644,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5443,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2344,Z7402,Z2344,Z2344⟩,Z3323⟩,⟨⟨Z750,(R (R Z4992 u15 15) u106 106),Z750,Z750⟩,⟨(R u65 Z1692 65),(R Z5729 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,(R Z7578 u94 94),Z2673,Z2673⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z5034 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5864,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z7642 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,(R (R Z5204 u23 23) u87 87),Z1093,Z1093⟩,⟨Z1974,(R Z6838 u64 64),Z1974,Z1974⟩,⟨Z2904,(R Z7746 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),Z4265,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨(R Z2162 u46 46),(R Z7166 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z633 78),(R Z4920 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),(R Z5507 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2444 107),(R Z7447 u94 94),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z911,(R (R (R Z5070 u23 23) u87 87) u124 124),Z911,Z911⟩,⟨(R u4 Z1833 4),(R Z6361 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),(R Z7666 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,(R (R (R Z4053 u15 15) u23 23) u87 87),Z251,Z251⟩,⟨(R u32 Z1193 32),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2012,(R Z6931 u64 64),Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z7782,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4368,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,(R Z5360 u124 124),Z1375,Z1375⟩,⟨(R u107 Z2235 107),(R Z7247 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3231⟩,⟨⟨(R u78 Z689 78),(R Z4941 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1560 32),(R Z5550 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u114 Z2598 114),(R Z7473 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z5107,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z6536 u94 94),Z1871,Z1871⟩,⟨Z2806,(R Z7691 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z332 u87 87),(R Z4120 u15 15),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u57 Z1248 57),(R (R Z5260 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2044 48),Z7003,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2950 57),(R Z7826 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4540,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),Z5396,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2318 u46 46),(R (R Z7361 u64 64) u94 94),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3260⟩,⟨⟨Z738,(R Z4964 u15 15),Z738,Z738⟩,⟨(R u32 Z1614 32),Z5683,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z7522 u94 94),Z2645,Z2645⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R Z5153 u106 106),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z6763 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7722 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4212 u23 23) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5291 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2083,Z7073,Z2083,Z2083⟩,⟨(R u121 Z3038 121),(R Z7852 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4708,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5453,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2382,Z7423,Z2382,Z2382⟩,Z3341⟩,⟨⟨Z754,(R (R Z5002 u15 15) u106 106),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u50 50),(R Z7594 u94 94),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5052 u15 15),Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z5872 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u53 Z2736 53),(R Z7646 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z5208 u23 23) u87 87),Z1105,Z1105⟩,⟨Z1982,(R Z6855 u64 64),Z1982,Z1982⟩,⟨Z2908,(R (R Z7755 u46 46) u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4276 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨(R u107 Z2220 107),Z7191,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3180 u64 64)⟩,⟨⟨Z638,(R (R (R Z4925 u15 15) u23 23) u87 87),Z638,Z638⟩,⟨(R u32 Z1504 32),Z5527,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2451 u112 112),(R Z7451 u94 94),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,Z5076,Z941,Z941⟩,⟨(R u4 Z1838 4),(R Z6456 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z7675,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4060 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1202 32),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2021,(R Z6958 u64 64),Z2021,Z2021⟩,⟨(R u121 Z2933 121),(R Z7787 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4408,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1379,Z5365,Z1379,Z1379⟩,⟨(R u107 Z2239 107),Z7260,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4948 u15 15),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1595,Z5565,Z1595,Z1595⟩,⟨(R u114 Z2605 114),(R Z7479 u46 46),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z5114,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z6549 u94 94),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),(R Z7695 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4172,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5266 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R Z7015 u64 64),Z2059,Z2059⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7833 u46 46),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4560 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R Z5416 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2323,Z7385,Z2323,Z2323⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z742,(R (R Z4969 u15 15) u106 106),Z742,Z742⟩,⟨(R u32 Z1623 32),Z5703,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2660 u113 113),(R Z7556 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1044 u23 23),Z5168,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1952,(R Z6783 u94 94),Z1952,Z1952⟩,⟨Z2891,(R Z7727 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4234 u23 23) u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5306 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7108 u94 94),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3072⟩,⟨⟨Z595,(R Z4728 u124 124),Z595,Z595⟩,⟨Z1464,Z5463,Z1464,Z1464⟩,⟨(R (R Z2395 u106 106) u112 112),Z7429,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3355⟩,⟨⟨Z758,(R (R Z5009 u15 15) u124 124),Z758,Z758⟩,⟨Z1734,Z5752,Z1734,Z1734⟩,⟨(R u114 Z2704 114),(R Z7617 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z891,(R (R Z5057 u23 23) u87 87),Z891,Z891⟩,⟨(R u107 Z1808 107),(R Z6061 u94 94),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2741 117),(R Z7650 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R (R Z5214 u23 23) u87 87),Z1121,Z1121⟩,⟨Z1998,(R Z6873 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2914 57),(R Z7760 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,Z4308,Z440,Z440⟩,⟨Z1364,Z5336,Z1364,Z1364⟩,⟨(R u107 Z2224 107),(R Z7201 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3196⟩,⟨⟨Z645,(R (R (R Z4932 u15 15) u23 23) u87 87),Z645,Z645⟩,⟨(R u32 Z1511 32),Z5534,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2472 48),Z7455,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),Z5086,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1854 68),(R Z6493 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),Z7680,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4080 u15 15),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z5248 u23 23) u87 87) u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2026,(R Z6972 u94 94),Z2026,Z2026⟩,⟨(R u121 Z2938 121),(R (R Z7793 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4500,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1387,Z5372,Z1387,Z1387⟩,⟨(R u48 Z2253 48),(R Z7286 u64 64),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3244⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4952 u15 15),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1602 u96 96),(R Z5585 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7485 u46 46) u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3823,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R Z5135 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R (R Z6565 u64 64) u94 94),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),(R Z7701 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4192 u23 23) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,(R (R Z7033 u46 46) u64 64),Z2068,Z2068⟩,⟨(R u57 Z3000 57),(R Z7841 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4584 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),Z5423,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2330,(R (R Z7394 u46 46) u64 64),Z2330,Z2330⟩,Z3317⟩,⟨⟨Z746,(R (R Z4976 u15 15) u124 124),Z746,Z746⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5712 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2665 u113 113),(R Z7568 u94 94),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z5190 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R Z6805 u64 64),Z1962,Z1962⟩,⟨Z2895,(R Z7732 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4244 u23 23) u87 87) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1329,Z1329⟩,⟨(R u121 Z2128 121),(R Z7127 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4905 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1472,Z5483,Z1472,Z1472⟩,⟨(R u48 Z2409 48),(R Z7434 u94 94),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3373⟩,⟨⟨(R u78 Z786 78),(R (R Z5016 u15 15) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u114 Z1741 114),(R Z5785 u106 106),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u53 Z2722 53),(R (R Z7629 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5031 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5835 u124 124),Z1771,Z1771⟩,⟨(R u53 Z2727 53),(R Z7639 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,(R (R Z5197 u23 23) u87 87),Z1087,Z1087⟩,⟨Z1971,(R Z6828 u64 64),Z1971,Z1971⟩,⟨Z2901,(R Z7738 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z405 1),Z4256,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1338,Z5316,Z1338,Z1338⟩,⟨(R Z2158 u46 46),Z7160,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z629 78),(R Z4913 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1495 u94 94),(R Z5500 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2441,Z7441,Z2441,Z2441⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R (R Z5063 u23 23) u87 87) u106 106),Z901,Z901⟩,⟨(R u4 Z1827 4),Z6305,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z7657,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R Z3935 u106 106),Z228,Z228⟩,⟨(R Z1127 u94 94),(R (R Z5221 u23 23) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2008,(R Z6883 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2922 57),(R (R Z7768 u64 64) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4352,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1372,(R Z5353 u106 106),Z1372,Z1372⟩,⟨(R u107 Z2232 107),(R Z7237 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u78 Z683 78),(R Z4937 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R Z5547 u106 106),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7460 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z5098,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z6529 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z7687 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4112 u15 15) u124 124),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1235,(R (R Z5256 u23 23) u87 87),Z1235,Z1235⟩,⟨(R u48 Z2032 48),Z6989,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R (R Z7814 u46 46) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z538 107),(R Z4516 u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1392,(R Z5381 u106 106),Z1392,Z1392⟩,⟨Z2295,(R Z7342 u64 64),Z2295,Z2295⟩,Z3257⟩,⟨⟨Z735,(R Z4961 u15 15),Z735,Z735⟩,⟨(R u32 Z1609 32),Z5662,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2634,Z7503,Z2634,Z2634⟩,Z3521⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3830,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),Z5144,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1919,(R Z6730 u64 64),Z1919,Z1919⟩,⟨Z2859,Z7718,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4206 u23 23) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5288 u23 23) u87 87),Z1299,Z1299⟩,⟨(R Z2080 u112 112),Z7068,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3014 57),(R Z7848 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4648,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5446,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2345,(R Z7410 u64 64),Z2345,Z2345⟩,Z3331⟩,⟨⟨Z751,(R Z4994 u15 15),Z751,Z751⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z7586,Z2674,Z2674⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5035 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R Z5867 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2732 53),(R Z7643 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1098,Z1098⟩,⟨Z1975,(R Z6839 u94 94),Z1975,Z1975⟩,⟨Z2905,(R (R Z7747 u64 64) u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z422 65),Z4267,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,Z5323,Z1344,Z1344⟩,⟨(R u107 Z2216 107),(R (R Z7169 u46 46) u64 64),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨(R u107 Z2445 107),(R Z7448 u94 94),(R u107 Z2445 107),(R u107 Z2445 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5071 u23 23) u87 87),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z6409 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),(R Z7672 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4054 u15 15) u23 23) u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z5227 u23 23) u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,Z6935,Z2013,Z2013⟩,⟨(R u57 Z2929 57),(R Z7783 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4376,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1376,Z5361,Z1376,Z1376⟩,⟨(R u107 Z2236 107),(R Z7248 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z691 78),(R (R Z4942 u15 15) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1566,Z5562,Z1566,Z1566⟩,⟨(R u114 Z2600 114),(R Z7475 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3795,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z5111,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z6537 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z7692 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R (R Z4122 u23 23) u87 87),Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z5263 u23 23) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2047 48),Z7004,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2952 57),(R (R Z7829 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4544 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,Z5413,Z1398,Z1398⟩,⟨(R Z2319 u46 46),Z7364,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3261⟩,⟨⟨Z739,(R Z4965 u15 15),Z739,Z739⟩,⟨(R u32 Z1617 32),(R Z5684 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2648,(R Z7528 u94 94),Z2648,Z2648⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z5154 u106 106) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z6778 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7723 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5303 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u57 Z2089 57),Z7079,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u68 Z589 68),Z4716,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5456,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u78 Z2383 78),(R Z7424 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3351⟩,⟨⟨Z755,(R Z5004 u15 15),Z755,Z755⟩,⟨(R Z1706 u113 113),Z5748,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2693 114),(R Z7595 u94 94),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R (R Z5054 u15 15) u124 124),Z885,Z885⟩,⟨(R u107 Z1799 107),(R Z5914 u94 94),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2737 117),(R Z7647 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z5210 u23 23) u87 87),Z1108,Z1108⟩,⟨Z1984,Z6860,Z1984,Z1984⟩,⟨Z2909,(R Z7756 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),Z4296,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1351,Z5329,Z1351,Z1351⟩,⟨(R u107 Z2221 107),Z7193,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z639,(R (R (R Z4926 u15 15) u23 23) u87 87),Z639,Z639⟩,⟨Z1505,Z5528,Z1505,Z1505⟩,⟨(R u48 Z2459 48),(R (R Z7452 u64 64) u94 94),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u23 23),Z5077,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1848 68),(R Z6489 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z7677 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4064 u15 15),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1205 u23 23),(R (R Z5233 u23 23) u87 87),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2022,Z6964,Z2022,Z2022⟩,⟨(R u121 Z2934 121),Z7788,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z520,(R Z4412 u124 124),Z520,Z520⟩,⟨Z1381,Z5369,Z1381,Z1381⟩,⟨(R u107 Z2240 107),(R Z7264 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237⟩,⟨⟨(R u78 Z700 78),(R (R Z4949 u15 15) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1598,Z5577,Z1598,Z1598⟩,⟨(R u114 Z2606 114),Z7480,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z5127,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R (R Z6553 u46 46) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R (R Z7696 u64 64) u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4176,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5267 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R Z7021 u64 64),Z2060,Z2060⟩,⟨(R u121 Z2979 121),(R Z7836 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4576 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z5417,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2325,(R Z7387 u64 64),Z2325,Z2325⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z743,(R Z4971 u15 15),Z743,Z743⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5706 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2661 u113 113),(R Z7560 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3858,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5169 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z6784,Z1954,Z1954⟩,⟨Z2892,(R Z7728 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4236 u23 23) u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R (R (R Z5307 u23 23) u87 87) u124 124),Z1317,Z1317⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7115,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨Z599,Z4730,Z599,Z599⟩,⟨Z1469,(R Z5469 u106 106),Z1469,Z1469⟩,⟨Z2401,(R Z7430 u46 46),Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5010 u15 15),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1735 u50 50),(R Z5763 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2705 114),(R Z7622 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R (R Z5058 u23 23) u87 87),Z892,Z892⟩,⟨Z1814,(R Z6100 u64 64),Z1814,Z1814⟩,⟨(R u117 Z2743 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),(R (R Z5217 u23 23) u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2001,Z6875,Z2001,Z2001⟩,⟨(R u57 Z2917 57),(R (R Z7762 u64 64) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z456,Z4310,Z456,Z456⟩,⟨Z1367,(R Z5337 u124 124),Z1367,Z1367⟩,⟨(R u107 Z2225 107),(R Z7214 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3198⟩,⟨⟨Z651,(R (R (R Z4933 u15 15) u23 23) u87 87),Z651,Z651⟩,⟨(R u32 Z1513 32),Z5538,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7456,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z5087,Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z6495 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2783 117),(R Z7681 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4084 u15 15) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5250 u23 23) u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2027,Z6973,Z2027,Z2027⟩,⟨(R u121 Z2940 121),(R Z7795 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4504 u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1388,(R Z5374 u106 106),Z1388,Z1388⟩,⟨(R u48 Z2254 48),(R (R Z7289 u46 46) u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3245⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4954 u15 15),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5586,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7486,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3826,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),Z5137,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),(R (R Z6568 u64 64) u94 94),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),(R Z7704 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4194 u23 23) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,(R Z7035 u64 64),Z2072,Z2072⟩,⟨(R u57 Z3001 57),(R Z7842 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4588 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,Z5427,Z1418,Z1418⟩,⟨Z2334,(R Z7396 u64 64),Z2334,Z2334⟩,Z3318⟩,⟨⟨Z747,(R Z4977 u15 15),Z747,Z747⟩,⟨Z1659,(R Z5713 u106 106),Z1659,Z1659⟩,⟨Z2666,Z7573,Z2666,Z2666⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3862,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5192,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6815,Z1963,Z1963⟩,⟨Z2897,(R Z7733 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4246 u23 23) u87 87),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1330,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1330,Z1330⟩,⟨Z2140,(R Z7128 u94 94),Z2140,Z2140⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4906 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1473,(R Z5485 u124 124),Z1473,Z1473⟩,⟨Z2415,Z7435,Z2415,Z2415⟩,Z3375⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5017 u15 15) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u114 Z1744 114),(R (R Z5787 u106 106) u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2723 53),(R Z7633 u94 94),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R Z5032 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R Z5836 u124 124),Z1777,Z1777⟩,⟨(R u53 Z2728 53),Z7640,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1088,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1088,Z1088⟩,⟨Z1972,(R Z6829 u94 94),Z1972,Z1972⟩,⟨Z2902,(R Z7739 u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z415 65),Z4259,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5317 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2159 u46 46),(R Z7162 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z631 78),(R (R Z4918 u15 15) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),Z5502,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2442,(R Z7443 u64 64),Z2442,Z2442⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z905 114),(R (R Z5065 u23 23) u87 87),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1828 4),(R Z6309 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7659 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z3963 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1128 u94 94),(R (R Z5223 u23 23) u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2009,(R Z6900 u64 64),Z2009,Z2009⟩,⟨(R u57 Z2926 57),Z7779,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4356,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1373,Z5355,Z1373,Z1373⟩,⟨(R u107 Z2233 107),(R Z7238 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z685 78),(R Z4938 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),(R (R Z5548 u106 106) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7465,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),Z5103,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z6531 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R Z7688 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z329,(R Z4116 u15 15),Z329,Z329⟩,⟨(R u57 Z1239 57),(R (R Z5257 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R Z6991 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2947 57),(R Z7816 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,Z4524,Z540,Z540⟩,⟨Z1393,(R Z5394 u124 124),Z1393,Z1393⟩,⟨Z2308,(R Z7352 u64 64),Z2308,Z2308⟩,Z3258⟩,⟨⟨Z736,(R Z4962 u15 15),Z736,Z736⟩,⟨(R u32 Z1611 32),(R (R Z5669 u106 106) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z7510,Z2635,Z2635⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3832,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z5145 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨Z2878,(R Z7719 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4208 u23 23) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1300,Z1300⟩,⟨(R Z2081 u112 112),Z7071,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z3036 121),(R (R Z7850 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4700 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5450,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2346,Z7414,Z2346,Z2346⟩,Z3337⟩,⟨⟨Z752,(R Z4998 u15 15),Z752,Z752⟩,⟨(R u65 Z1698 65),(R Z5744 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u50 50),(R Z7587 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5048 u15 15) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),Z5868,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u53 Z2734 53),(R Z7644 u94 94),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3877,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1100,(R (R Z5206 u23 23) u87 87),Z1100,Z1100⟩,⟨Z1976,(R Z6845 u94 94),Z1976,Z1976⟩,⟨Z2906,(R (R Z7753 u64 64) u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z424 65),Z4271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5325,Z1346,Z1346⟩,⟨(R u107 Z2217 107),(R Z7171 u64 64),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3158⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1501 32),Z5521,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u107 Z2446 107),(R (R Z7449 u46 46) u94 94),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u23 23),(R (R Z5072 u23 23) u87 87),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1836 4),(R Z6453 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z7673,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4055 u15 15) u23 23) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1198,(R (R Z5230 u23 23) u87 87),Z1198,Z1198⟩,⟨Z2014,Z6937,Z2014,Z2014⟩,⟨(R u121 Z2930 121),Z7784,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R Z4384 u106 106),Z493,Z493⟩,⟨Z1377,Z5362,Z1377,Z1377⟩,⟨(R u107 Z2237 107),(R (R Z7256 u64 64) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z693 78),(R Z4944 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1591,(R Z5563 u124 124),Z1591,Z1591⟩,⟨(R u114 Z2601 114),Z7476,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z5112 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z6541 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R (R Z7693 u46 46) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4124 u23 23) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R (R Z5264 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2050 48),Z7006,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2953 57),(R Z7831 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4548,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),Z5414,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2320 u46 46),Z7365,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3263⟩,⟨⟨Z740,(R Z4967 u15 15),Z740,Z740⟩,⟨(R u32 Z1618 32),Z5686,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2649,(R (R Z7530 u64 64) u94 94),Z2649,Z2649⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z5155 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),Z6781,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2884 u64 64),Z7724,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4216 u23 23) u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1311,Z1311⟩,⟨(R u57 Z2100 57),(R Z7081 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z590 68),Z4720,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,(R Z5461 u124 124),Z1447,Z1447⟩,⟨(R u78 Z2384 78),Z7425,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3352⟩,⟨⟨Z756,(R Z5007 u15 15),Z756,Z756⟩,⟨Z1712,(R Z5750 u124 124),Z1712,Z1712⟩,⟨(R u114 Z2695 114),(R (R Z7596 u64 64) u94 94),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3686,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u50 50),(R (R Z5055 u15 15) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1802 107),(R Z5989 u94 94),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u117 Z2739 117),(R (R Z7648 u46 46) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,(R (R Z5211 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1986,(R Z6862 u64 64),Z1986,Z1986⟩,⟨Z2910,(R (R Z7758 u64 64) u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4300,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5330 u106 106),Z1358,Z1358⟩,⟨(R u107 Z2222 107),Z7197,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z640,(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),Z640,Z640⟩,⟨Z1507,(R Z5529 u124 124),Z1507,Z1507⟩,⟨(R u48 Z2461 48),Z7453,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z5078 u106 106),Z958,Z958⟩,⟨(R u68 Z1851 68),(R Z6491 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7678 u46 46),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z277,(R Z4068 u15 15),Z277,Z277⟩,⟨Z1221,(R (R Z5234 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2024,Z6968,Z2024,Z2024⟩,⟨(R u121 Z2935 121),(R Z7790 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z522,Z4416,Z522,Z522⟩,⟨Z1384,(R Z5370 u124 124),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z7277 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3242⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4950 u15 15),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5580,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7482 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z5130,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6557 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z7699,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4183,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2062,(R Z7026 u64 64),Z2062,Z2062⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7837 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4579 u106 106) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),Z5419,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2326,Z7389,Z2326,Z2326⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z744,(R Z4974 u15 15),Z744,Z744⟩,⟨(R (R u32 Z1629 32) u64 64),Z5707,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2662 u113 113),(R (R Z7563 u46 46) u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3859,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z5170,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z6792 u64 64),Z1957,Z1957⟩,⟨Z2893,(R (R Z7729 u46 46) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z387,(R (R Z4238 u23 23) u87 87),Z387,Z387⟩,⟨Z1322,(R (R Z5308 u23 23) u87 87),Z1322,Z1322⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7117 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3074 u64 64)⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨Z1470,(R (R Z5470 u106 106) u124 124),Z1470,Z1470⟩,⟨(R u48 Z2403 48),Z7431,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5011 u15 15),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1736 u50 50),(R Z5764 u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2717 u124 124),Z7625,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R Z5059 u23 23) u87 87),Z895,Z895⟩,⟨Z1818,(R Z6129 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),(R (R Z5218 u23 23) u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2004,(R Z6877 u64 64),Z2004,Z2004⟩,⟨(R u57 Z2918 57),(R (R Z7763 u46 46) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4311,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1368,Z5338,Z1368,Z1368⟩,⟨(R u107 Z2226 107),(R Z7217 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3205⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1515 32),(R Z5539 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7457 u46 46),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z5090,Z970,Z970⟩,⟨(R u68 Z1859 68),Z6497,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7682 u46 46),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4092 u15 15),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5253 u23 23) u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2028,(R Z6981 u64 64),Z2028,Z2028⟩,⟨(R u121 Z2941 121),(R Z7796 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z531,Z4508,Z531,Z531⟩,⟨Z1389,(R Z5378 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2255 48),(R Z7291 u64 64),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3246⟩,⟨⟨Z732,(R Z4955 u15 15),Z732,Z732⟩,⟨(R (R Z1604 u87 87) u96 96),Z5655,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7487 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z5138 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z6600 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),(R Z7711 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4196 u23 23) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u112 112),(R Z7036 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3003 57),(R Z7843 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4636,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1422,Z5429,Z1422,Z1422⟩,⟨Z2336,Z7400,Z2336,Z2336⟩,Z3319⟩,⟨⟨Z748,(R Z4978 u15 15),Z748,Z748⟩,⟨(R u1 Z1663 1),(R Z5716 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z7576,Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3863,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),(R (R Z5193 u23 23) u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1965,Z6818,Z1965,Z1965⟩,⟨Z2898,(R Z7734 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4248 u23 23) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1335 u94 94),(R (R Z5312 u23 23) u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2151,(R Z7134 u94 94),Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z626 78),(R Z4907 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1484,Z5486,Z1484,Z1484⟩,⟨(R u107 Z2438 107),Z7438,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3376⟩,⟨⟨Z811,(R (R (R Z5018 u15 15) u106 106) u124 124),Z811,Z811⟩,⟨(R u114 Z1750 114),(R Z5788 u106 106),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2724 53),Z7634,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R Z5033 u15 15) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5837,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2729 53),Z7641,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z5200 u23 23) u87 87),Z1090,Z1090⟩,⟨Z1973,Z6836,Z1973,Z1973⟩,⟨Z2903,(R (R Z7740 u64 64) u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z418 65),Z4260,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),Z5319,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2161 u46 46),Z7164,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z632 78),(R Z4919 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),(R Z5506 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2443,(R Z7444 u94 94),Z2443,Z2443⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z908 114),(R (R Z5069 u23 23) u87 87),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1831 4),Z6316,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,Z7664,Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),(R Z4052 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z5224 u23 23) u87 87),Z1182,Z1182⟩,⟨Z2010,(R Z6916 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z7781 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4364,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1374,Z5359,Z1374,Z1374⟩,⟨(R u107 Z2234 107),Z7243,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩,⟨⟨(R u78 Z687 78),(R Z4940 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),(R Z5549 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7467 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R Z5105 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,(R Z6533 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2789 117),(R Z7689 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4118 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u57 Z1242 57),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2038 48),(R (R Z7000 u64 64) u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2949 57),(R Z7822 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨Z1394,Z5395,Z1394,Z1394⟩,⟨(R Z2316 u46 46),(R Z7359 u94 94),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3259⟩,⟨⟨Z737,(R (R Z4963 u15 15) u124 124),Z737,Z737⟩,⟨(R u32 Z1612 32),Z5682,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R Z7511 u64 64),Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1937,(R Z6747 u64 64),Z1937,Z1937⟩,⟨(R Z2880 u64 64),Z7720,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4210 u23 23) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5290 u23 23) u87 87),Z1302,Z1302⟩,⟨(R Z2082 u112 112),(R Z7072 u94 94),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R (R Z7851 u46 46) u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1444 u124 124),(R Z5451 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2347,(R Z7422 u64 64),Z2347,Z2347⟩,Z3339⟩,⟨⟨Z753,(R (R Z4999 u15 15) u124 124),Z753,Z753⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u50 50),(R Z7588 u94 94),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z859 u113 113),(R Z5049 u15 15),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1791 u43 43),Z5871,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u53 Z2735 53),(R Z7645 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,(R (R Z5207 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1977,(R (R Z6847 u64 64) u94 94),Z1977,Z1977⟩,⟨Z2907,(R Z7754 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),(R Z4275 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5326,Z1347,Z1347⟩,⟨(R u107 Z2219 107),(R Z7187 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z637,(R (R (R Z4923 u15 15) u23 23) u87 87),Z637,Z637⟩,⟨(R u32 Z1502 32),Z5524,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2447,(R Z7450 u94 94),Z2447,Z2447⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u23 23),Z5074,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1837 4),(R Z6455 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R Z7674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4056 u15 15) u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1200 32),(R (R Z5231 u23 23) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2016,(R Z6945 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2931 121),(R Z7786 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4392,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1378,(R Z5363 u106 106),Z1378,Z1378⟩,⟨(R u107 Z2238 107),Z7259,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z696 78),(R Z4947 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,Z5564,Z1592,Z1592⟩,⟨(R u114 Z2602 114),(R Z7478 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z5113,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z6545 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z7694 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4147,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5265 u23 23) u87 87) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z7008 u64 64),Z2053,Z2053⟩,⟨(R u57 Z2956 57),(R Z7832 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4552,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R Z5415 u124 124),Z1404,Z1404⟩,⟨Z2322,(R Z7369 u64 64),Z2322,Z2322⟩,Z3292⟩,⟨⟨Z741,(R Z4968 u15 15),Z741,Z741⟩,⟨(R u32 Z1620 32),Z5701,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,(R Z7538 u64 64),Z2659,Z2659⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),Z5167,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,Z6782,Z1951,Z1951⟩,⟨(R Z2885 u64 64),(R Z7726 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4224 u23 23) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,(R (R Z5305 u23 23) u87 87),Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z7092,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4724 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,Z5462,Z1450,Z1450⟩,⟨(R u78 Z2394 78),Z7428,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3353⟩,⟨⟨Z757,(R Z5008 u15 15),Z757,Z757⟩,⟨Z1723,(R Z5751 u124 124),Z1723,Z1723⟩,⟨Z2699,(R Z7604 u64 64),Z2699,Z2699⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u50 50),(R Z5056 u15 15),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u107 Z1805 107),(R Z6028 u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2740 117),(R Z7649 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,(R (R (R Z5212 u23 23) u87 87) u106 106),Z1118,Z1118⟩,⟨Z1995,Z6871,Z1995,Z1995⟩,⟨Z2911,(R (R Z7759 u46 46) u94 94),Z2911,Z2911⟩⟩,⟨⟨Z436,(R Z4303 u124 124),Z436,Z436⟩,⟨Z1363,Z5332,Z1363,Z1363⟩,⟨(R u107 Z2223 107),Z7199,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R Z3183 u46 46)⟩,⟨⟨Z641,(R (R (R Z4929 u15 15) u23 23) u87 87),Z641,Z641⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨(R u48 Z2463 48),Z7454,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),Z5080,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1853 68),(R Z6492 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),Z7679,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,(R Z4076 u15 15),Z281,Z281⟩,⟨Z1224,(R (R Z5247 u23 23) u87 87),Z1224,Z1224⟩,⟨Z2025,(R Z6970 u64 64),Z2025,Z2025⟩,⟨(R u121 Z2937 121),(R Z7791 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4476 u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1386,Z5371,Z1386,Z1386⟩,⟨Z2242,(R Z7282 u64 64),Z2242,Z2242⟩,Z3243⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4951 u15 15),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5584 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7483 u46 46),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),Z5134,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6561 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z7700,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4190 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2066,(R Z7030 u64 64),Z2066,Z2066⟩,⟨Z2999,(R (R Z7839 u46 46) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4580 u106 106) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),(R Z5421 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2328,(R Z7391 u64 64),Z2328,Z2328⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z745,(R Z4975 u15 15),Z745,Z745⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5709 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2663 u113 113),Z7567,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z5171,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,Z6797,Z1961,Z1961⟩,⟨Z2894,(R Z7731 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4242 u23 23) u87 87) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5309 u23 23) u87 87),Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z7118 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3075 u64 64)⟩,⟨⟨Z619,(R (R (R Z4904 u15 15) u23 23) u87 87),Z619,Z619⟩,⟨Z1471,(R Z5472 u106 106),Z1471,Z1471⟩,⟨(R u48 Z2404 48),(R Z7433 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3372⟩,⟨⟨(R u78 Z785 78),(R (R Z5013 u15 15) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1738 u50 50),(R Z5784 u106 106),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u53 Z2721 53),(R Z7626 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),(R (R Z5061 u23 23) u87 87),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1822 4),(R Z6193 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7655,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,(R (R (R Z5219 u23 23) u87 87) u124 124),Z1125,Z1125⟩,⟨Z2005,(R (R Z6880 u46 46) u64 64),Z2005,Z2005⟩,⟨(R u57 Z2920 57),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4312,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R Z7226 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1518,Z5540,Z1518,Z1518⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7458,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z5092 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6513,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7684 u46 46) u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z316,(R Z4104 u15 15),Z316,Z316⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5254 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2029,(R Z6982 u94 94),Z2029,Z2029⟩,⟨(R u121 Z2944 121),(R Z7807 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4510,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1390,(R (R Z5379 u106 106) u124 124),Z1390,Z1390⟩,⟨(R Z2266 u43 43),(R Z7306 u64 64),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3247⟩,⟨⟨Z733,(R (R Z4956 u15 15) u106 106),Z733,Z733⟩,⟨(R u32 Z1607 32),Z5659,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2613,(R Z7488 u64 64),Z2613,Z2613⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z5140,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R Z6669 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2844 117),(R Z7714 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4198 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1282,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1282,Z1282⟩,⟨(R Z2078 u112 112),(R Z7052 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3010 57),(R (R Z7845 u46 46) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4640 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,Z5430,Z1423,Z1423⟩,⟨Z2342,(R Z7401 u94 94),Z2342,Z2342⟩,Z3321⟩,⟨⟨Z749,(R Z4991 u15 15),Z749,Z749⟩,⟨(R u65 Z1689 65),Z5728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R Z7577 u64 64),Z2672,Z2672⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3864,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,(R (R Z5194 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1966,(R Z6819 u94 94),Z1966,Z1966⟩,⟨Z2899,(R Z7735 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4250 u23 23) u87 87),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1336 u94 94),Z5313,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2152,(R (R Z7136 u64 64) u94 94),Z2152,Z2152⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z627 78),(R Z4909 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1485,Z5487,Z1485,Z1485⟩,⟨(R u107 Z2439 107),Z7439,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3380⟩,⟨⟨(R u1 Z814 1),(R (R Z5019 u15 15) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z5829 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2725 53),Z7637,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34407 ok34407)
